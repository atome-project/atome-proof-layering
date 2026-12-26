// SPDX-License-Identifier: MIT
// Symbolic ExprDag recording scalar (`opgraph::Real64`) for local CUDA
// C++20 kernels (`cram16_batched.cu`, `cmfd_resident.cu`).
//
// Representation & interning:
//   - Every DAG `Node` and structural `Key` is packed to 16 bytes (align 4):
//     three `uint32_t` operand slots plus a 1-byte `Op` tag (3 B padding).
//   - Leaf payloads live in dense side tables rather than inside `Node`:
//     `Op::Input` stores an index into `input_labels_` (transparent
//     `std::string_view` lookup into stable `input_ids_` keys), and
//     `Op::Const` stores an index into `const_bits_` (deduplicated in
//     `const_ids_` by raw IEEE-754 bits so `-0.0` and `+0.0` stay distinct).
//   - Operation nodes are hash-consed in `memo_` strictly on `(op, a, b, c)`
//     with zero commutativity or associativity folding.
//   - Literal constants stay lazily uninterned (`kUninternedConst`) so static
//     `__constant__` arrays survive `arena().reset()` across subcommands.
//
// Deterministic canonicalization:
//   - `sexpr_into` walks the reachable subgraph in DFS post-order, assigning
//     fresh local IDs `#0, #1, ...` via a reusable dense `scratch_remap_`
//     array and formatting directly into the caller's output string in
//     O(|DAG|) time with zero per-node temporary `std::string` allocations.
//     The emitted canonical form matches `atome_opgraph::DagArena::sexpr`
//     character-for-character and is independent of global arena allocation
//     order.
//
// Branching caveat:
//   - Comparison operators evaluate the concrete `.val` field and append
//     `<op_tag><T|F>` tokens to `branch_trace_`, so DAG + trace equality
//     certifies the exact branch paths exercised by the concrete test inputs
//     rather than quantifying universally over all possible inputs.

#ifndef ATOME_OPGRAPH_EXPR_DAG_H
#define ATOME_OPGRAPH_EXPR_DAG_H

#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>


namespace opgraph {


// - enumerations section                                                  - //

// Operation tags for hash-consed symbolic expression DAG nodes.
// All 12 opcodes mirror `atome_opgraph::Op` in `opgraph/src/lib.rs` 1-to-1.
enum class Op : std::uint8_t {
    Input = 0,   // Symbolic named input leaf.
    Const = 1,   // Literal IEEE-754 binary64 constant (keyed by raw bits).
    Add   = 2,   // Binary addition `a + b` (non-commutative).
    Sub   = 3,   // Binary subtraction `a - b`.
    Mul   = 4,   // Binary multiplication `a * b` (non-commutative).
    Div   = 5,   // Binary division `a / b`.
    Neg   = 6,   // Unary negation `-a`.
    Fma   = 7,   // Ternary fused multiply-add `fma(a, b, c)`.
    Abs   = 8,   // Unary absolute value `fabs(a)`.
    Sqrt  = 9,   // Unary square root `sqrt(a)`.
    Max   = 10,  // Binary maximum `fmax(a, b)`.
    Min   = 11,  // Binary minimum `fmin(a, b)`.
};


// - structures section                                                    - //

// Single immutable node inside `DagArena` (16 bytes, align 4).
// Keeping leaf strings and 64-bit IEEE-754 payloads in the `input_labels_`
// and `const_bits_` side tables avoids bloating every interior arithmetic
// node with string/double fields and keeps `nodes_` cache-dense.
struct Node {
    std::uint32_t a{0};  // Operand 0 id, `input_labels_` index, or
                         // `const_bits_` index.
    std::uint32_t b{0};  // Operand 1 id (0 if unused).
    std::uint32_t c{0};  // Operand 2 id (`Op::Fma` only).
    Op            op{};  // Node opcode tag (1 B + 3 B trailing padding).
};

// Structural hash-consing key matching exact operand order (16 bytes, align
// 4). No commutativity or associativity normalization is applied; literal
// constants and named inputs use dedicated side tables (`const_ids_` and
// `input_ids_`) instead of `memo_`.
struct Key {
    std::uint32_t a{0};   // First operand node id.
    std::uint32_t b{0};   // Second operand node id.
    std::uint32_t c{0};   // Third operand node id.
    std::uint8_t  op{0};  // Encoded `Op` discriminant.

    bool operator==(const Key& o) const noexcept
    {
        return op == o.op && a == o.a && b == o.b && c == o.c;
    }
};

// 64-bit FNV-1a hasher over all fields of `Key`.
struct KeyHash {
    std::size_t operator()(const Key& k) const noexcept
    {
        std::uint64_t h   = 14695981039346656037ULL;
        auto          mix = [&](std::uint64_t v) {
            h ^= v;
            h *= 1099511628211ULL;
        };
        mix(k.op);
        mix(k.a);
        mix(k.b);
        mix(k.c);
        return static_cast<std::size_t>(h);
    }
};

// Transparent string hasher/equal enabling zero-alloc `std::string_view`
// lookups in `DagArena::input_ids_`.
struct StringViewHash {
    using is_transparent = void;

    std::size_t operator()(const std::string_view sv) const noexcept
    {
        std::uint64_t h = 14695981039346656037ULL;
        for (const unsigned char ch : sv) {
            h ^= ch;
            h *= 1099511628211ULL;
        }
        return static_cast<std::size_t>(h);
    }
};

struct StringViewEq {
    using is_transparent = void;

    bool operator()(const std::string_view a,
                    const std::string_view b) const noexcept
    {
        return a == b;
    }
};

// Thread-safe global arena storing hash-consed symbolic expression DAGs.
// Guarded by an internal mutex so multi-threaded CTA simulations record into
// one globally consistent node-id space matching Rust `atome_opgraph`.
class DagArena {
  public:
    static constexpr std::uint32_t kUnmapped = 0xffffffffU;

    // Returns the process-global singleton arena instance.
    static DagArena& instance()
    {
        static DagArena g_arena;
        return g_arena;
    }

    // Clears all recorded nodes, memoization entries, input bindings, and the
    // branch-decision trace while retaining allocated capacities.
    void reset()
    {
        std::lock_guard<std::mutex> lk(mu_);
        nodes_.clear();
        memo_.clear();
        const_bits_.clear();
        const_ids_.clear();
        input_ids_.clear();
        input_labels_.clear();
        branch_trace_.clear();
        scratch_remap_.clear();
    }

    // Clears all arena state and releases heap buffers between unrelated
    // scenarios so peak memory does not stack across kernels.
    void release()
    {
        std::lock_guard<std::mutex> lk(mu_);
        nodes_.clear();
        nodes_.shrink_to_fit();
        decltype(memo_)().swap(memo_);
        const_bits_.clear();
        const_bits_.shrink_to_fit();
        decltype(const_ids_)().swap(const_ids_);
        decltype(input_ids_)().swap(input_ids_);
        input_labels_.clear();
        input_labels_.shrink_to_fit();
        branch_trace_.clear();
        branch_trace_.shrink_to_fit();
        scratch_remap_.clear();
        scratch_remap_.shrink_to_fit();
    }

    // Pre-allocates exact expected capacities to avoid geometric over-growth.
    void reserve(const std::size_t max_nodes,
                 const std::size_t max_inputs = 0,
                 const std::size_t max_consts = 0,
                 const std::size_t max_trace  = 0)
    {
        std::lock_guard<std::mutex> lk(mu_);
        if (max_nodes > 0) {
            nodes_.reserve(max_nodes);
            memo_.reserve(max_nodes > max_inputs + max_consts
                              ? max_nodes - max_inputs - max_consts
                              : max_nodes);
            scratch_remap_.reserve(max_nodes);
        }
        if (max_inputs > 0) {
            input_ids_.reserve(max_inputs);
            input_labels_.reserve(max_inputs);
        }
        if (max_consts > 0) {
            const_bits_.reserve(max_consts);
            const_ids_.reserve(max_consts);
        }
        if (max_trace > 0) {
            branch_trace_.reserve(max_trace);
        }
    }

    // Records a single concrete comparison outcome (`op_tag` + 'T'/'F').
    void record_branch(const char op_tag, const bool taken)
    {
        std::lock_guard<std::mutex> lk(mu_);
        branch_trace_.push_back(op_tag);
        branch_trace_.push_back(taken ? 'T' : 'F');
    }

    // Returns the concatenated branch-decision trace since the last `reset()`.
    std::string branch_trace() const
    {
        std::lock_guard<std::mutex> lk(mu_);
        return branch_trace_;
    }

    // Interns or fetches the symbolic input leaf node named `label`.
    std::uint32_t make_input(const std::string_view label)
    {
        std::lock_guard<std::mutex> lk(mu_);
        if (auto it = input_ids_.find(label); it != input_ids_.end()) {
            return it->second;
        }
        const auto id       = static_cast<std::uint32_t>(nodes_.size());
        const auto lbl_idx  = static_cast<std::uint32_t>(input_labels_.size());
        auto [it, inserted] = input_ids_.emplace(std::string(label), id);
        (void)inserted;
        // `std::unordered_map` guarantees pointer stability for keys across
        // rehashes until `reset()`/`release()` clears both tables.
        input_labels_.emplace_back(it->first);
        nodes_.push_back(Node{lbl_idx, 0, 0, Op::Input});
        return id;
    }

    // Interns a literal `double` constant keyed strictly on its raw IEEE-754
    // bit pattern (preserving `-0.0` vs `+0.0`).
    std::uint32_t make_const(const double v)
    {
        const std::uint64_t         bits = f64_bits(v);
        std::lock_guard<std::mutex> lk(mu_);
        if (auto it = const_ids_.find(bits); it != const_ids_.end()) {
            return it->second;
        }
        const auto id      = static_cast<std::uint32_t>(nodes_.size());
        const auto bit_idx = static_cast<std::uint32_t>(const_bits_.size());
        const_bits_.push_back(bits);
        nodes_.push_back(Node{bit_idx, 0, 0, Op::Const});
        const_ids_.emplace(bits, id);
        return id;
    }

    // Interns an operation node strictly keyed on `(op, a, b, c)` without
    // algebraic simplification or operand reordering.
    std::uint32_t make_op(const Op            op,
                          const std::uint32_t a,
                          const std::uint32_t b = 0,
                          const std::uint32_t c = 0)
    {
        std::lock_guard<std::mutex> lk(mu_);
        Key key{a, b, c, static_cast<std::uint8_t>(op)};
        if (auto it = memo_.find(key); it != memo_.end()) {
            return it->second;
        }
        const auto id = static_cast<std::uint32_t>(nodes_.size());
        nodes_.push_back(Node{a, b, c, op});
        memo_.emplace(key, id);
        return id;
    }

    // Deterministically canonicalizes the DAG rooted at `id` into `out`
    // (reusing its heap capacity) in O(|DAG|) time. A post-order DFS maps
    // each reachable global node id to a dense local `#0..#(k-1)` via
    // `scratch_remap_` so the output depends only on graph structure and
    // operand order — never on global arena insertion order or unrelated
    // nodes.
    void sexpr_into(const std::uint32_t id, std::string& out) const
    {
        std::lock_guard<std::mutex> lk(mu_);
        scratch_remap_.assign(nodes_.size(), kUnmapped);
        out.clear();
        const std::size_t target_cap = nodes_.size() * 8U + 64U;
        if (out.capacity() < target_cap) {
            out.reserve(target_cap);
        }
        std::uint32_t next_lid = 0;

        auto emit = [&](auto&&              self,
                        const std::uint32_t cur) -> std::uint32_t {
            if (cur >= nodes_.size()) {
                const std::uint32_t local_id = next_lid++;
                out.push_back('#');
                append_u32(out, local_id);
                out.append("=(invalid);");
                return local_id;
            }
            if (scratch_remap_[cur] != kUnmapped) {
                return scratch_remap_[cur];
            }
            const Node&   n  = nodes_[cur];
            std::uint32_t la = 0, lb = 0, lc = 0;
            switch (n.op) {
            case Op::Input:
            case Op::Const: break;
            case Op::Neg:
            case Op::Abs:
            case Op::Sqrt: la = self(self, n.a); break;
            case Op::Add:
            case Op::Sub:
            case Op::Mul:
            case Op::Div:
            case Op::Max:
            case Op::Min:
                la = self(self, n.a);
                lb = self(self, n.b);
                break;
            case Op::Fma:
                la = self(self, n.a);
                lb = self(self, n.b);
                lc = self(self, n.c);
                break;
            }
            const std::uint32_t local_id = next_lid++;
            scratch_remap_[cur]          = local_id;
            out.push_back('#');
            append_u32(out, local_id);
            out.push_back('=');
            switch (n.op) {
            case Op::Input: out.append(input_labels_[n.a]); break;
            case Op::Const:
                out.append("(c ");
                append_hex16(out, const_bits_[n.a]);
                out.push_back(')');
                break;
            case Op::Neg: append_unary(out, "(neg #", la); break;
            case Op::Abs: append_unary(out, "(abs #", la); break;
            case Op::Sqrt: append_unary(out, "(sqrt #", la); break;
            case Op::Add: append_binary(out, "(+ #", la, lb); break;
            case Op::Sub: append_binary(out, "(- #", la, lb); break;
            case Op::Mul: append_binary(out, "(* #", la, lb); break;
            case Op::Div: append_binary(out, "(/ #", la, lb); break;
            case Op::Max: append_binary(out, "(max #", la, lb); break;
            case Op::Min: append_binary(out, "(min #", la, lb); break;
            case Op::Fma:
                out.append("(fma #");
                append_u32(out, la);
                out.append(" #");
                append_u32(out, lb);
                out.append(" #");
                append_u32(out, lc);
                out.push_back(')');
                break;
            }
            out.push_back(';');
            return local_id;
        };
        const auto root = emit(emit, id);
        out.append("root=#");
        append_u32(out, root);
    }

    // Serializes node `id` as a canonical topological DAG dump in O(|DAG|)
    // time.
    std::string sexpr(const std::uint32_t id) const
    {
        std::string out;
        sexpr_into(id, out);
        return out;
    }

  private:
    // Reinterprets `v` as raw IEEE-754 bits, preserving `-0.0` vs `+0.0`.
    static std::uint64_t f64_bits(const double v) noexcept
    {
        std::uint64_t b = 0;
        std::memcpy(&b, &v, sizeof(b));
        return b;
    }

    // Appends unsigned decimal `v` directly into `out` without heap alloc.
    static void append_u32(std::string& out, std::uint32_t v)
    {
        char        buf[16];
        std::size_t pos = sizeof(buf);
        do {
            buf[--pos] = static_cast<char>('0' + (v % 10U));
            v /= 10U;
        } while (v != 0U);
        out.append(buf + pos, sizeof(buf) - pos);
    }

    // Appends fixed-width lowercase `0x` + 16 hex digits directly into `out`.
    static void append_hex16(std::string& out, const std::uint64_t b)
    {
        static constexpr char kHex[] = "0123456789abcdef";
        char                  buf[18];
        buf[0]          = '0';
        buf[1]          = 'x';
        std::uint64_t x = b;
        for (int i = 17; i >= 2; --i) {
            buf[i] = kHex[x & 0xfU];
            x >>= 4U;
        }
        out.append(buf, sizeof(buf));
    }

    static void
    append_unary(std::string& out, const char* prefix, const std::uint32_t la)
    {
        out.append(prefix);
        append_u32(out, la);
        out.push_back(')');
    }

    static void append_binary(std::string&        out,
                              const char*         prefix,
                              const std::uint32_t la,
                              const std::uint32_t lb)
    {
        out.append(prefix);
        append_u32(out, la);
        out.append(" #");
        append_u32(out, lb);
        out.push_back(')');
    }

    mutable std::mutex                               mu_{};
    std::vector<Node>                                nodes_{};
    std::unordered_map<Key, std::uint32_t, KeyHash>  memo_{};
    std::vector<std::uint64_t>                       const_bits_{};
    std::unordered_map<std::uint64_t, std::uint32_t> const_ids_{};
    std::
        unordered_map<std::string, std::uint32_t, StringViewHash, StringViewEq>
                                       input_ids_{};
    std::vector<std::string_view>      input_labels_{};
    std::string                        branch_trace_{};
    mutable std::vector<std::uint32_t> scratch_remap_{};
};

// Drop-in replacement for `atome::f64` that records every arithmetic
// operation into `DagArena::instance()` alongside its concrete value.
// Constants stay lazily uninterned (`kUninternedConst`) so static
// `__constant__` tables survive arena resets across subcommands.
struct Real64 {
    static constexpr std::uint32_t kUninternedConst = 0xffffffffU;

    double        val{0.0};
    std::uint32_t id{kUninternedConst};

    constexpr Real64() noexcept = default;
    constexpr Real64(const double v) noexcept : val(v), id(kUninternedConst) {}
    constexpr Real64(const int v) noexcept
        : val(static_cast<double>(v)), id(kUninternedConst)
    {
    }
    constexpr Real64(const long long v) noexcept
        : val(static_cast<double>(v)), id(kUninternedConst)
    {
    }
    constexpr Real64(const double v, const std::uint32_t node_id) noexcept
        : val(v), id(node_id)
    {
    }

    // Creates a named symbolic input leaf carrying concrete value `v`.
    static Real64 input(const std::string_view label, const double v)
    {
        return Real64(v, DagArena::instance().make_input(label));
    }

    // Returns the node id, lazily interning literal constants on first use.
    std::uint32_t node_id() const
    {
        return (id == kUninternedConst) ? DagArena::instance().make_const(val)
                                        : id;
    }

    // Returns the canonical topological DAG dump rooted at this value.
    std::string sexpr() const
    {
        return DagArena::instance().sexpr(node_id());
    }

    // Writes the canonical topological DAG dump rooted at this value into
    // `out`, reusing its capacity.
    void sexpr_into(std::string& out) const
    {
        DagArena::instance().sexpr_into(node_id(), out);
    }

    explicit operator double() const noexcept
    {
        return val;
    }

    // Unary negation recording `Op::Neg`.
    Real64 operator-() const
    {
        return Real64(-val, DagArena::instance().make_op(Op::Neg, node_id()));
    }

    // Compound assignments capturing left-hand node id before updating `val`.
    Real64& operator+=(const Real64& r)
    {
        const std::uint32_t lid = node_id();
        const std::uint32_t rid = r.node_id();
        val += r.val;
        id = DagArena::instance().make_op(Op::Add, lid, rid);
        return *this;
    }

    Real64& operator-=(const Real64& r)
    {
        const std::uint32_t lid = node_id();
        const std::uint32_t rid = r.node_id();
        val -= r.val;
        id = DagArena::instance().make_op(Op::Sub, lid, rid);
        return *this;
    }

    Real64& operator*=(const Real64& r)
    {
        const std::uint32_t lid = node_id();
        const std::uint32_t rid = r.node_id();
        val *= r.val;
        id = DagArena::instance().make_op(Op::Mul, lid, rid);
        return *this;
    }

    Real64& operator/=(const Real64& r)
    {
        const std::uint32_t lid = node_id();
        const std::uint32_t rid = r.node_id();
        val /= r.val;
        id = DagArena::instance().make_op(Op::Div, lid, rid);
        return *this;
    }
};


// - functions section                                                     - //

// Convenience accessor returning the global recording arena.
inline DagArena& arena()
{
    return DagArena::instance();
}

// Binary arithmetic operators preserving exact operand order.
inline Real64 operator+(const Real64& a, const Real64& b)
{
    return Real64(a.val + b.val,
                  arena().make_op(Op::Add, a.node_id(), b.node_id()));
}
inline Real64 operator-(const Real64& a, const Real64& b)
{
    return Real64(a.val - b.val,
                  arena().make_op(Op::Sub, a.node_id(), b.node_id()));
}
inline Real64 operator*(const Real64& a, const Real64& b)
{
    return Real64(a.val * b.val,
                  arena().make_op(Op::Mul, a.node_id(), b.node_id()));
}
inline Real64 operator/(const Real64& a, const Real64& b)
{
    return Real64(a.val / b.val,
                  arena().make_op(Op::Div, a.node_id(), b.node_id()));
}

// Mixed `double` / `Real64` overloads lazily wrapping the literal side.
inline Real64 operator+(const double a, const Real64& b)
{
    return Real64(a) + b;
}
inline Real64 operator-(const double a, const Real64& b)
{
    return Real64(a) - b;
}
inline Real64 operator*(const double a, const Real64& b)
{
    return Real64(a) * b;
}
inline Real64 operator/(const double a, const Real64& b)
{
    return Real64(a) / b;
}
inline Real64 operator+(const Real64& a, const double b)
{
    return a + Real64(b);
}
inline Real64 operator-(const Real64& a, const double b)
{
    return a - Real64(b);
}
inline Real64 operator*(const Real64& a, const double b)
{
    return a * Real64(b);
}
inline Real64 operator/(const Real64& a, const double b)
{
    return a / Real64(b);
}

// Value comparisons driving control-flow branches on concrete `.val`,
// recording every branch outcome into `DagArena::instance()` for C++ <-> Rust
// trace parity verification.
inline bool operator==(const Real64& a, const Real64& b)
{
    const bool r = (a.val == b.val);
    arena().record_branch('=', r);
    return r;
}
inline bool operator!=(const Real64& a, const Real64& b)
{
    const bool r = (a.val != b.val);
    arena().record_branch('!', r);
    return r;
}
inline bool operator<(const Real64& a, const Real64& b)
{
    const bool r = (a.val < b.val);
    arena().record_branch('<', r);
    return r;
}
inline bool operator<=(const Real64& a, const Real64& b)
{
    const bool r = (a.val <= b.val);
    arena().record_branch('L', r);
    return r;
}
inline bool operator>(const Real64& a, const Real64& b)
{
    const bool r = (a.val > b.val);
    arena().record_branch('>', r);
    return r;
}
inline bool operator>=(const Real64& a, const Real64& b)
{
    const bool r = (a.val >= b.val);
    arena().record_branch('G', r);
    return r;
}

inline bool operator==(const Real64& a, const double b)
{
    const bool r = (a.val == b);
    arena().record_branch('=', r);
    return r;
}
inline bool operator!=(const Real64& a, const double b)
{
    const bool r = (a.val != b);
    arena().record_branch('!', r);
    return r;
}
inline bool operator<(const Real64& a, const double b)
{
    const bool r = (a.val < b);
    arena().record_branch('<', r);
    return r;
}
inline bool operator<=(const Real64& a, const double b)
{
    const bool r = (a.val <= b);
    arena().record_branch('L', r);
    return r;
}
inline bool operator>(const Real64& a, const double b)
{
    const bool r = (a.val > b);
    arena().record_branch('>', r);
    return r;
}
inline bool operator>=(const Real64& a, const double b)
{
    const bool r = (a.val >= b);
    arena().record_branch('G', r);
    return r;
}

// Recording wrappers for IEEE-754 math intrinsics used inside `.cu` kernels.
inline Real64 fabs(const Real64& a)
{
    return Real64(std::fabs(a.val), arena().make_op(Op::Abs, a.node_id()));
}
inline Real64 sqrt(const Real64& a)
{
    return Real64(std::sqrt(a.val), arena().make_op(Op::Sqrt, a.node_id()));
}
inline Real64 fmax(const Real64& a, const Real64& b)
{
    return Real64(std::fmax(a.val, b.val),
                  arena().make_op(Op::Max, a.node_id(), b.node_id()));
}
inline Real64 fmin(const Real64& a, const Real64& b)
{
    return Real64(std::fmin(a.val, b.val),
                  arena().make_op(Op::Min, a.node_id(), b.node_id()));
}
inline Real64 fma(const Real64& a, const Real64& b, const Real64& c)
{
    return Real64(
        std::fma(a.val, b.val, c.val),
        arena().make_op(Op::Fma, a.node_id(), b.node_id(), c.node_id()));
}
inline bool isfinite(const Real64& a) noexcept
{
    return std::isfinite(a.val);
}

}  // namespace opgraph

// Global unqualified wrappers matching NVRTC device math calls inside `.cu`
// files.
using opgraph::fabs;
using opgraph::fma;
using opgraph::fmax;
using opgraph::fmin;
using opgraph::isfinite;
using opgraph::sqrt;

#endif  // ATOME_OPGRAPH_EXPR_DAG_H
