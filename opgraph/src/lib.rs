// SPDX-License-Identifier: MIT
//! Pure Rust symbolic `ExprDag` recorder mirroring `opgraph/cpp/expr_dag.h`
//! character-for-character so unmodified `.cu` kernels can be compared
//! structurally against Rust mirrors across shared threads and permuted CTA schedules.
//!
//! # Representation & Canonicalization
//! - **16-byte packed nodes and keys:** internal `Node` and `Key` structs pack three
//!   `u32` operand slots plus a 1-byte `#[repr(u8)]` [`Op`] discriminant (`16 B`, align
//!   `4`). Leaf payloads live in dense side tables (`input_labels: Vec<Arc<str>>` for
//!   `Op::Input`, `const_bits: Vec<u64>` for `Op::Const`) rather than inside every
//!   interior node.
//! - **Strict non-reassociating interning:** operation nodes are hash-consed in `memo`
//!   (backed by a non-cryptographic 64-bit FNV-1a `FnvMap`) strictly on `(op, a, b, c)`
//!   with zero commutativity or associativity folding; constants are deduplicated by raw
//!   IEEE-754 `u64` bits so `-0.0` and `+0.0` stay distinct.
//! - **Deterministic `O(|DAG|)` canonicalization:** [`DagArena::sexpr`] performs a DFS
//!   post-order traversal using a reusable dense `scratch_remap` vector, assigning fresh
//!   local IDs `#0..#(k-1)` so serialized graphs are independent of global arena
//!   insertion order and match C++ `opgraph::DagArena::sexpr_into` byte-for-byte.
//!
//! # Branching Limitation
//! Like the C++20 `opgraph::Real64` shim, comparisons (`PartialEq`, `PartialOrd`)
//! evaluate the concrete `.val` field and record `<op_tag><T|F>` tokens into
//! [`branch_trace`]. Therefore DAG + trace equivalence holds for the exact branch paths
//! exercised by the given concrete inputs — not universally quantified over all inputs.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt::{self, Write as _};
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

// - constants section                                                                - //

/// Constant asymptotic term `alpha_0` of the 16-pole CRAM IPF expansion
/// (exact IEEE-754 bit match with `cram16_batched.cu`).
const K_ALPHA0: f64 = 2.124_853_710_495_224e-16;

/// Real parts of the 8 upper-half-plane CRAM-16 poles `theta_k`.
const K_THETA_RE: [f64; 8] = [
    3.509_103_608_414_918e0,
    5.948_152_268_951_177e0,
    -5.264_971_343_442_647e0,
    1.419_375_897_185_666e0,
    6.416_177_699_099_435e0,
    4.993_174_737_717_997e0,
    -1.413_928_462_488_886e0,
    -1.084_391_707_869_699e1,
];

/// Imaginary parts of the 8 upper-half-plane CRAM-16 poles `theta_k`.
const K_THETA_IM: [f64; 8] = [
    8.436_198_985_884_374e0,
    3.587_457_362_018_322e0,
    1.622_022_147_316_793e1,
    1.092_536_348_449_672e1,
    1.194_122_393_370_139e0,
    5.996_881_713_603_942e0,
    1.349_772_569_889_275e1,
    1.927_744_616_718_165e1,
];

/// Real parts of the 8 CRAM-16 IPF residues `alpha_k`.
const K_ALPHA_IPF_RE: [f64; 8] = [
    5.464_930_576_870_21e3,
    9.045_112_476_907_548e1,
    2.344_818_070_467_641e2,
    9.453_304_067_358_312e1,
    7.283_792_954_673_409e2,
    3.648_229_059_594_851e1,
    2.547_321_630_156_819e1,
    2.394_538_338_734_709e1,
];

/// Imaginary parts of the 8 CRAM-16 IPF residues `alpha_k`.
const K_ALPHA_IPF_IM: [f64; 8] = [
    -3.797_983_575_308_356e4,
    -1.115_537_522_430_261e3,
    -4.228_020_157_070_496e2,
    -2.951_294_291_446_048e2,
    -1.205_646_080_220_011e5,
    -1.155_509_621_409_682e2,
    -2.639_500_283_021_502e1,
    -5.650_522_971_778_156e0,
];

// - enumerations section                                                             - //

/// Node operation tags (strict non-reassociating; all 12 ops match `opgraph::Op` in C++).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Op {
    /// Named symbolic input leaf.
    Input,
    /// Literal IEEE-754 `f64` constant (keyed strictly by raw bit pattern).
    Const,
    /// Binary addition `a + b` (non-commutative).
    Add,
    /// Binary subtraction `a - b`.
    Sub,
    /// Binary multiplication `a * b` (non-commutative).
    Mul,
    /// Binary division `a / b`.
    Div,
    /// Unary negation `-a`.
    Neg,
    /// Ternary fused multiply-add `a.mul_add(b, c)`.
    Fma,
    /// Unary absolute value `a.abs()`.
    Abs,
    /// Unary square root `a.sqrt()`.
    Sqrt,
    /// Binary maximum `a.max(b)`.
    Max,
    /// Binary minimum `a.min(b)`.
    Min,
}

/// Errors returned while emitting a symbolic `ExprDag` as a Rocq/Flocq AST.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpgraphError {
    /// Root or visited DAG node id is out of bounds for the arena.
    InvalidNodeId(u32),
    /// Child operand node id referenced by an interior node is out of bounds.
    InvalidChildNodeId(u32),
    /// Referenced node was not rendered before its parent or root output.
    MissingRenderedNode(u32),
    /// Constant node references an out-of-bounds index in `const_bits`.
    MissingConstantBits(u32),
    /// Reachable `Op::Const` node holds a non-finite IEEE-754 value (`NaN` or `±inf`).
    NonFiniteConstant(u64),
}

// - structures section                                                               - //

/// Fast 64-bit FNV-1a hasher mirroring `opgraph::KeyHash` in `expr_dag.h`.
///
/// Avoids SipHash overhead on small internal hash-consing keys inside the local
/// symbolic equivalence checker (never exposed to untrusted HashDoS input).
struct FnvHasher(u64);

impl Default for FnvHasher {
    #[inline]
    fn default() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for FnvHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        self.0 = h;
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x0100_0000_01b3);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.write_u64(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0 ^ i).wrapping_mul(0x0100_0000_01b3);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
}

/// Fast non-cryptographic `HashMap` specialization for internal DAG tables.
type FnvMap<K, V> = HashMap<K, V, BuildHasherDefault<FnvHasher>>;

/// Single immutable node stored inside [`DagArena`] (16 bytes, align 4).
///
/// Matches C++ `opgraph::Node` layout 1-to-1: leaf strings and IEEE-754 `u64` bit
/// patterns live in the `input_labels` and `const_bits` side tables indexed by `a`,
/// keeping the `nodes` vector compact and cache-dense.
#[derive(Clone, Copy, Debug)]
struct Node {
    /// First operand node id, `input_labels` index (`Op::Input`), or `const_bits` index.
    a: u32,
    /// Second operand node id (`0` if unused).
    b: u32,
    /// Third operand node id (`Op::Fma` only).
    c: u32,
    /// Operation tag identifying node arity and serialization format.
    op: Op,
}

/// Structural hash-consing key matching exact operand order (16 bytes, align 4).
///
/// Mirrors C++ `opgraph::Key`: no commutativity or associativity normalization is
/// applied, and leaf constants/inputs use dedicated side tables (`const_ids`, `inputs`)
/// instead of `memo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Key {
    /// First operand node id.
    a: u32,
    /// Second operand node id.
    b: u32,
    /// Third operand node id.
    c: u32,
    /// Operation tag.
    op: Op,
}

/// Arena storing hash-consed symbolic expression DAGs.
#[derive(Default)]
pub struct DagArena {
    /// Append-only table of interned DAG nodes.
    nodes: Vec<Node>,
    /// Structural deduplication map from [`Key`] to node id.
    memo: FnvMap<Key, u32>,
    /// Raw IEEE-754 bit patterns indexed by `Node::a` for `Op::Const` nodes.
    const_bits: Vec<u64>,
    /// Deduplication map from raw IEEE-754 bits to `Op::Const` node id.
    const_ids: FnvMap<u64, u32>,
    /// Interning map from symbolic input label to node id.
    inputs: FnvMap<Arc<str>, u32>,
    /// Shared symbolic input labels indexed by `Node::a` for `Op::Input` nodes.
    input_labels: Vec<Arc<str>>,
    /// Concatenated concrete branch-decision trace (`<op_tag><T|F>` pairs).
    branch_trace: String,
    /// Reusable dense node-id remapping scratch used by [`Self::sexpr`].
    scratch_remap: Vec<u32>,
}

/// Symbolic `f64` carrying both concrete IEEE-754 value and canonical DAG node id.
///
/// # Examples
///
/// ```
/// use atome_opgraph::{Real64, with_fresh_arena};
///
/// let (mul_ab, mul_ba) = with_fresh_arena(|| {
///     let a = Real64::input("a", 2.0);
///     let b = Real64::input("b", 3.0);
///     ((a * b).sexpr(), (b * a).sexpr())
/// });
/// assert_ne!(mul_ab, mul_ba, "strict non-reassociation distinguishes operand order");
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Real64 {
    /// Concrete IEEE-754 value used to evaluate control-flow branches.
    pub val: f64,
    /// Canonical node id inside the process-global [`DagArena`].
    pub id: u32,
}

// - implementations section                                                          - //

impl fmt::Display for OpgraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidNodeId(id) => write!(f, "invalid DAG node id {id}"),
            Self::InvalidChildNodeId(id) => write!(f, "invalid child node id {id}"),
            Self::MissingRenderedNode(id) => write!(f, "missing rendered node {id}"),
            Self::MissingConstantBits(idx) => {
                write!(f, "missing constant bits at index {idx}")
            }
            Self::NonFiniteConstant(bits) => {
                write!(f, "non-finite f64 constant bits {bits:#018x}")
            }
        }
    }
}

impl std::error::Error for OpgraphError {}

impl DagArena {
    /// Clears all recorded nodes, memoization entries, input bindings, and the
    /// branch-decision trace while retaining allocated buffer capacities.
    pub fn reset(&mut self) {
        self.nodes.clear();
        self.memo.clear();
        self.const_bits.clear();
        self.const_ids.clear();
        self.inputs.clear();
        self.input_labels.clear();
        self.branch_trace.clear();
        self.scratch_remap.clear();
    }

    /// Clears all arena state and shrinks backing allocations to release memory
    /// cleanly between unrelated recording scenarios.
    pub fn release(&mut self) {
        self.reset();
        self.nodes.shrink_to_fit();
        self.memo.shrink_to_fit();
        self.const_bits.shrink_to_fit();
        self.const_ids.shrink_to_fit();
        self.inputs.shrink_to_fit();
        self.input_labels.shrink_to_fit();
        self.branch_trace.shrink_to_fit();
        self.scratch_remap.shrink_to_fit();
    }

    /// Records a single concrete comparison outcome (`op_tag` + `'T'`/`'F'`).
    #[inline]
    fn record_branch(&mut self, op_tag: char, taken: bool) {
        self.branch_trace.push(op_tag);
        self.branch_trace.push(if taken { 'T' } else { 'F' });
    }

    /// Returns the concatenated branch-decision trace recorded since the last reset.
    pub fn branch_trace(&self) -> String {
        self.branch_trace.clone()
    }

    /// Interns or fetches the symbolic input leaf node named `label`.
    fn make_input(&mut self, label: &str) -> u32 {
        if let Some(&id) = self.inputs.get(label) {
            return id;
        }
        let id = self.nodes.len() as u32;
        let lbl_idx = self.input_labels.len() as u32;
        let shared: Arc<str> = Arc::from(label);
        self.input_labels.push(Arc::clone(&shared));
        self.nodes.push(Node {
            a: lbl_idx,
            b: 0,
            c: 0,
            op: Op::Input,
        });
        self.inputs.insert(shared, id);
        id
    }

    /// Interns a literal `f64` constant keyed strictly on its raw IEEE-754 bit pattern
    /// so `-0.0` and `+0.0` remain distinct nodes.
    #[inline]
    fn make_const(&mut self, v: f64) -> u32 {
        let bits = v.to_bits();
        if let Some(&id) = self.const_ids.get(&bits) {
            return id;
        }
        let id = self.nodes.len() as u32;
        let bit_idx = self.const_bits.len() as u32;
        self.const_bits.push(bits);
        self.nodes.push(Node {
            a: bit_idx,
            b: 0,
            c: 0,
            op: Op::Const,
        });
        self.const_ids.insert(bits, id);
        id
    }

    /// Interns an operation node strictly keyed on `(op, a, b, c)` without algebraic
    /// simplification or operand reordering.
    #[inline]
    fn make_op(&mut self, op: Op, a: u32, b: u32, c: u32) -> u32 {
        let key = Key { a, b, c, op };
        if let Some(&id) = self.memo.get(&key) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(Node { a, b, c, op });
        self.memo.insert(key, id);
        id
    }

    /// Deterministically canonicalizes the DAG rooted at `id` into the exact topological
    /// S-expression emitted by C++ `opgraph::DagArena::sexpr_into` in `O(|DAG|)` time.
    ///
    /// A DFS post-order walk remaps each reachable global node id to a dense local
    /// `#0..#(k-1)` via the reusable `scratch_remap` buffer (zero per-node `String`
    /// allocations), ensuring canonical strings depend only on expression structure and
    /// operand order — never on global arena insertion order or unrelated nodes.
    pub fn sexpr(&mut self, id: u32) -> String {
        const UNMAPPED: u32 = u32::MAX;
        self.scratch_remap.clear();
        self.scratch_remap.resize(self.nodes.len(), UNMAPPED);
        let mut out = String::with_capacity(self.nodes.len().saturating_mul(8).max(64));
        let mut next_lid: u32 = 0;

        fn emit(
            nodes: &[Node],
            const_bits: &[u64],
            input_labels: &[Arc<str>],
            remap: &mut [u32],
            next_lid: &mut u32,
            out: &mut String,
            cur: u32,
        ) -> u32 {
            let cur_idx = cur as usize;
            if let Some(&lid) = remap.get(cur_idx)
                && lid != UNMAPPED
            {
                return lid;
            }
            let Some(n) = nodes.get(cur_idx) else {
                let lid = *next_lid;
                *next_lid += 1;
                let _ = write!(out, "#{lid}=(invalid);");
                return lid;
            };
            let (la, lb, lc) = match n.op {
                Op::Input | Op::Const => (0, 0, 0),
                Op::Neg | Op::Abs | Op::Sqrt => (
                    emit(nodes, const_bits, input_labels, remap, next_lid, out, n.a),
                    0,
                    0,
                ),
                Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Max | Op::Min => {
                    let la =
                        emit(nodes, const_bits, input_labels, remap, next_lid, out, n.a);
                    let lb =
                        emit(nodes, const_bits, input_labels, remap, next_lid, out, n.b);
                    (la, lb, 0)
                }
                Op::Fma => {
                    let la =
                        emit(nodes, const_bits, input_labels, remap, next_lid, out, n.a);
                    let lb =
                        emit(nodes, const_bits, input_labels, remap, next_lid, out, n.b);
                    let lc =
                        emit(nodes, const_bits, input_labels, remap, next_lid, out, n.c);
                    (la, lb, lc)
                }
            };
            let lid = *next_lid;
            *next_lid += 1;
            if let Some(slot) = remap.get_mut(cur_idx) {
                *slot = lid;
            }
            let _ = match n.op {
                Op::Input => {
                    let label = input_labels.get(n.a as usize).map_or("", AsRef::as_ref);
                    write!(out, "#{lid}={label};")
                }
                Op::Const => {
                    let bits = const_bits.get(n.a as usize).copied().unwrap_or(0);
                    write!(out, "#{lid}=(c {bits:#018x});")
                }
                Op::Neg => write!(out, "#{lid}=(neg #{la});"),
                Op::Abs => write!(out, "#{lid}=(abs #{la});"),
                Op::Sqrt => write!(out, "#{lid}=(sqrt #{la});"),
                Op::Add => write!(out, "#{lid}=(+ #{la} #{lb});"),
                Op::Sub => write!(out, "#{lid}=(- #{la} #{lb});"),
                Op::Mul => write!(out, "#{lid}=(* #{la} #{lb});"),
                Op::Div => write!(out, "#{lid}=(/ #{la} #{lb});"),
                Op::Max => write!(out, "#{lid}=(max #{la} #{lb});"),
                Op::Min => write!(out, "#{lid}=(min #{la} #{lb});"),
                Op::Fma => write!(out, "#{lid}=(fma #{la} #{lb} #{lc});"),
            };
            lid
        }

        let root = emit(
            &self.nodes,
            &self.const_bits,
            &self.input_labels,
            &mut self.scratch_remap,
            &mut next_lid,
            &mut out,
            id,
        );
        let _ = write!(out, "root=#{root}");
        out
    }

    /// Emits node `id` as a valid Rocq `op_expr` term using `let n0 := ... in ...`
    /// bindings for DAG nodes referenced more than once, encoding every constant as
    /// an exact IEEE-754 dyadic pair `(m, e)` satisfying `v = m * 2^e`.
    ///
    /// Returns `Err` if `id` is out of bounds or any reachable constant is non-finite.
    pub fn emit_flocq_rocq(&self, id: u32) -> Result<String, OpgraphError> {
        let n_nodes = self.nodes.len();
        let root_idx =
            usize::try_from(id).map_err(|_| OpgraphError::InvalidNodeId(id))?;
        if root_idx >= n_nodes {
            return Err(OpgraphError::InvalidNodeId(id));
        }

        // Iterative postorder traversal (children before parents) so every binding
        // precedes its uses and deep DAGs cannot overflow the stack.
        let mut visited = vec![false; n_nodes];
        let mut postorder = Vec::new();
        let mut stack: Vec<(usize, bool)> = vec![(root_idx, false)];
        while let Some((idx, expanded)) = stack.pop() {
            if expanded {
                postorder.push(idx);
                continue;
            }
            if visited.get(idx).copied().unwrap_or(true) {
                continue;
            }
            if let Some(slot) = visited.get_mut(idx) {
                *slot = true;
            }
            stack.push((idx, true));
            let Some(node) = self.nodes.get(idx) else {
                let bad_id = u32::try_from(idx).unwrap_or(id);
                return Err(OpgraphError::InvalidNodeId(bad_id));
            };
            for child_id in node_children(node) {
                let cidx = usize::try_from(child_id)
                    .map_err(|_| OpgraphError::InvalidChildNodeId(child_id))?;
                if cidx >= n_nodes {
                    return Err(OpgraphError::InvalidChildNodeId(child_id));
                }
                if !visited.get(cidx).copied().unwrap_or(true) {
                    stack.push((cidx, false));
                }
            }
        }

        // Count direct parent references among reachable nodes.
        let mut ref_count = vec![0_usize; n_nodes];
        for &idx in &postorder {
            if let Some(node) = self.nodes.get(idx) {
                for child_id in node_children(node) {
                    if let Ok(cidx) = usize::try_from(child_id)
                        && let Some(slot) = ref_count.get_mut(cidx)
                    {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
        }

        let mut bound_name: Vec<Option<String>> = vec![None; n_nodes];
        let mut next_let = 0_usize;
        let mut bindings: Vec<String> = Vec::new();
        let mut rendered: Vec<Option<String>> = vec![None; n_nodes];

        for &idx in &postorder {
            let Some(node) = self.nodes.get(idx) else {
                let bad_id = u32::try_from(idx).unwrap_or(id);
                return Err(OpgraphError::InvalidNodeId(bad_id));
            };
            let arg = |cid: u32| -> Result<String, OpgraphError> {
                let cidx = usize::try_from(cid)
                    .map_err(|_| OpgraphError::InvalidChildNodeId(cid))?;
                if let Some(Some(name)) = bound_name.get(cidx) {
                    return Ok(name.clone());
                }
                let expr = rendered
                    .get(cidx)
                    .and_then(Option::as_ref)
                    .ok_or(OpgraphError::MissingRenderedNode(cid))?;
                Ok(format!("({expr})"))
            };
            let expr = match node.op {
                Op::Input => {
                    let lidx = usize::try_from(node.a).unwrap_or(usize::MAX);
                    let lbl = self.input_labels.get(lidx).map_or("", AsRef::as_ref);
                    let escaped = lbl.replace('\\', "\\\\").replace('"', "\\\"");
                    format!("EVar \"{escaped}\"%string")
                }
                Op::Const => {
                    let bits = self
                        .const_bits
                        .get(node.a as usize)
                        .copied()
                        .ok_or(OpgraphError::MissingConstantBits(node.a))?;
                    let val = f64::from_bits(bits);
                    let (m, e) = f64_to_exact_dyadic(val)
                        .ok_or(OpgraphError::NonFiniteConstant(bits))?;
                    format!(
                        "EConst {} {}",
                        fmt_rocq_z(i128::from(m)),
                        fmt_rocq_z(i128::from(e))
                    )
                }
                Op::Add => format!("EAdd {} {}", arg(node.a)?, arg(node.b)?),
                Op::Sub => format!("ESub {} {}", arg(node.a)?, arg(node.b)?),
                Op::Mul => format!("EMul {} {}", arg(node.a)?, arg(node.b)?),
                Op::Div => format!("EDiv {} {}", arg(node.a)?, arg(node.b)?),
                Op::Neg => format!("ENeg {}", arg(node.a)?),
                Op::Fma => {
                    format!("EFma {} {} {}", arg(node.a)?, arg(node.b)?, arg(node.c)?)
                }
                Op::Abs => format!("EAbs {}", arg(node.a)?),
                Op::Sqrt => format!("ESqrt {}", arg(node.a)?),
                Op::Max => format!("EMax {} {}", arg(node.a)?, arg(node.b)?),
                Op::Min => format!("EMin {} {}", arg(node.a)?, arg(node.b)?),
            };
            if idx != root_idx && ref_count.get(idx).copied().unwrap_or(0) > 1 {
                let name = format!("n{next_let}");
                next_let = next_let.saturating_add(1);
                bindings.push(format!("let {name} := {expr} in"));
                if let Some(slot) = bound_name.get_mut(idx) {
                    *slot = Some(name);
                }
            } else if let Some(slot) = rendered.get_mut(idx) {
                *slot = Some(expr);
            }
        }

        let root_expr = rendered
            .get(root_idx)
            .and_then(Option::as_ref)
            .ok_or(OpgraphError::MissingRenderedNode(id))?;
        if bindings.is_empty() {
            Ok(root_expr.clone())
        } else {
            let mut out = String::new();
            for line in bindings {
                let _ = writeln!(out, "{line}");
            }
            out.push_str(root_expr);
            Ok(out)
        }
    }
}

impl Real64 {
    /// Creates a named symbolic input leaf carrying concrete value `val`.
    #[inline]
    pub fn input(label: &str, val: f64) -> Self {
        let id = with_arena_mut(|a| a.make_input(label));
        Self { val, id }
    }

    /// Interns a literal constant `val` keyed on its exact IEEE-754 bit pattern.
    #[inline]
    pub fn constant(val: f64) -> Self {
        let id = with_arena_mut(|a| a.make_const(val));
        Self { val, id }
    }

    /// Records unary absolute value (`Op::Abs`).
    #[inline]
    pub fn abs(self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Abs, self.id, 0, 0));
        Self {
            val: self.val.abs(),
            id,
        }
    }

    /// Records unary square root (`Op::Sqrt`).
    #[inline]
    pub fn sqrt(self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Sqrt, self.id, 0, 0));
        Self {
            val: self.val.sqrt(),
            id,
        }
    }

    /// Records binary maximum (`Op::Max`) preserving operand order.
    #[inline]
    pub fn max(self, rhs: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Max, self.id, rhs.id, 0));
        Self {
            val: self.val.max(rhs.val),
            id,
        }
    }

    /// Records binary minimum (`Op::Min`) preserving operand order.
    #[inline]
    pub fn min(self, rhs: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Min, self.id, rhs.id, 0));
        Self {
            val: self.val.min(rhs.val),
            id,
        }
    }

    /// Records ternary fused multiply-add (`Op::Fma`: `self * b + c`).
    #[inline]
    pub fn fma(self, b: Self, c: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Fma, self.id, b.id, c.id));
        Self {
            val: self.val.mul_add(b.val, c.val),
            id,
        }
    }

    /// Serializes the canonical topological DAG dump rooted at this value.
    pub fn sexpr(self) -> String {
        with_arena_mut(|a| a.sexpr(self.id))
    }

    /// Emits this value's expression DAG as a valid Rocq `op_expr` term with exact
    /// dyadic IEEE-754 `EConst m e` constants and `let`-shared multi-parent subgraphs.
    ///
    /// # Examples
    ///
    /// ```
    /// use atome_opgraph::{Real64, with_fresh_arena};
    ///
    /// let term = with_fresh_arena(|| {
    ///     let a = Real64::input("a", 2.0);
    ///     let b = Real64::input("b", 3.0);
    ///     let c = Real64::constant(0.5);
    ///     a.fma(b, c).to_flocq_rocq()
    /// });
    /// assert_eq!(
    ///     term,
    ///     Ok("EFma (EVar \"a\"%string) (EVar \"b\"%string) (EConst 4503599627370496 (-53))".to_owned())
    /// );
    /// ```
    pub fn to_flocq_rocq(self) -> Result<String, OpgraphError> {
        with_arena(|a| a.emit_flocq_rocq(self.id))
    }
}

impl PartialEq for Real64 {
    fn eq(&self, other: &Self) -> bool {
        let r = self.val == other.val;
        with_arena_mut(|a| a.record_branch('=', r));
        r
    }

    #[allow(
        clippy::partialeq_ne_impl,
        reason = "must record '!' branch token explicitly to match C++ operator!="
    )]
    fn ne(&self, other: &Self) -> bool {
        let r = self.val != other.val;
        with_arena_mut(|a| a.record_branch('!', r));
        r
    }
}

impl PartialEq<f64> for Real64 {
    fn eq(&self, other: &f64) -> bool {
        let r = self.val == *other;
        with_arena_mut(|a| a.record_branch('=', r));
        r
    }

    #[allow(
        clippy::partialeq_ne_impl,
        reason = "must record '!' branch token explicitly to match C++ operator!="
    )]
    fn ne(&self, other: &f64) -> bool {
        let r = self.val != *other;
        with_arena_mut(|a| a.record_branch('!', r));
        r
    }
}

impl PartialOrd for Real64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.val.partial_cmp(&other.val)
    }

    fn lt(&self, other: &Self) -> bool {
        let r = self.val < other.val;
        with_arena_mut(|a| a.record_branch('<', r));
        r
    }

    fn le(&self, other: &Self) -> bool {
        let r = self.val <= other.val;
        with_arena_mut(|a| a.record_branch('L', r));
        r
    }

    fn gt(&self, other: &Self) -> bool {
        let r = self.val > other.val;
        with_arena_mut(|a| a.record_branch('>', r));
        r
    }

    fn ge(&self, other: &Self) -> bool {
        let r = self.val >= other.val;
        with_arena_mut(|a| a.record_branch('G', r));
        r
    }
}

impl PartialOrd<f64> for Real64 {
    fn partial_cmp(&self, other: &f64) -> Option<Ordering> {
        self.val.partial_cmp(other)
    }

    fn lt(&self, other: &f64) -> bool {
        let r = self.val < *other;
        with_arena_mut(|a| a.record_branch('<', r));
        r
    }

    fn le(&self, other: &f64) -> bool {
        let r = self.val <= *other;
        with_arena_mut(|a| a.record_branch('L', r));
        r
    }

    fn gt(&self, other: &f64) -> bool {
        let r = self.val > *other;
        with_arena_mut(|a| a.record_branch('>', r));
        r
    }

    fn ge(&self, other: &f64) -> bool {
        let r = self.val >= *other;
        with_arena_mut(|a| a.record_branch('G', r));
        r
    }
}

impl Neg for Real64 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Neg, self.id, 0, 0));
        Self { val: -self.val, id }
    }
}

impl Add for Real64 {
    type Output = Self;
    #[inline]
    fn add(self, r: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Add, self.id, r.id, 0));
        Self {
            val: self.val + r.val,
            id,
        }
    }
}

impl Sub for Real64 {
    type Output = Self;
    #[inline]
    fn sub(self, r: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Sub, self.id, r.id, 0));
        Self {
            val: self.val - r.val,
            id,
        }
    }
}

impl Mul for Real64 {
    type Output = Self;
    #[inline]
    fn mul(self, r: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Mul, self.id, r.id, 0));
        Self {
            val: self.val * r.val,
            id,
        }
    }
}

impl Div for Real64 {
    type Output = Self;
    #[inline]
    fn div(self, r: Self) -> Self {
        let id = with_arena_mut(|a| a.make_op(Op::Div, self.id, r.id, 0));
        Self {
            val: self.val / r.val,
            id,
        }
    }
}

impl AddAssign for Real64 {
    #[inline]
    fn add_assign(&mut self, r: Self) {
        *self = *self + r;
    }
}

impl SubAssign for Real64 {
    #[inline]
    fn sub_assign(&mut self, r: Self) {
        *self = *self - r;
    }
}

impl MulAssign for Real64 {
    #[inline]
    fn mul_assign(&mut self, r: Self) {
        *self = *self * r;
    }
}

impl DivAssign for Real64 {
    #[inline]
    fn div_assign(&mut self, r: Self) {
        *self = *self / r;
    }
}

// - functions section                                                                - //

/// Decomposes a finite IEEE-754 `f64` into an exact dyadic pair `(m, e)` such that
/// `v = m * 2^e` bit-for-bit, returning `None` for `NaN` and infinities.
///
/// Normal values use `(±(2^52 | frac), exp - 1075)`, subnormals use `(±frac, -1074)`,
/// and `±0.0` maps to `(0, 0)`.
///
/// # Examples
///
/// ```
/// use atome_opgraph::f64_to_exact_dyadic;
///
/// assert_eq!(f64_to_exact_dyadic(0.0), Some((0, 0)));
/// assert_eq!(f64_to_exact_dyadic(f64::NAN), None);
/// let (m, e) = f64_to_exact_dyadic(-1.5).unwrap_or((0, 0));
/// assert_eq!((m as f64) * 2.0_f64.powi(e), -1.5);
/// ```
pub fn f64_to_exact_dyadic(v: f64) -> Option<(i64, i32)> {
    if !v.is_finite() {
        return None;
    }
    let bits = v.to_bits();
    let neg = (bits >> 63) != 0;
    let exp_bits = i32::try_from((bits >> 52) & 0x7ff).ok()?;
    let frac = bits & ((1_u64 << 52) - 1);
    if exp_bits == 0 {
        if frac == 0 {
            return Some((0, 0));
        }
        let mant = i64::try_from(frac).ok()?;
        Some((if neg { -mant } else { mant }, -1074))
    } else {
        let mant = i64::try_from((1_u64 << 52) | frac).ok()?;
        Some((if neg { -mant } else { mant }, exp_bits - 1023 - 52))
    }
}

/// Returns child node IDs referenced by `node` in canonical operand order.
fn node_children(node: &Node) -> Vec<u32> {
    match node.op {
        Op::Input | Op::Const => Vec::new(),
        Op::Neg | Op::Abs | Op::Sqrt => vec![node.a],
        Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Max | Op::Min => {
            vec![node.a, node.b]
        }
        Op::Fma => vec![node.a, node.b, node.c],
    }
}

/// Formats a signed integer as a Rocq `Z` literal, parenthesizing negative values.
fn fmt_rocq_z(v: i128) -> String {
    if v < 0 {
        format!("({v})")
    } else {
        format!("{v}")
    }
}

/// Process-global shared arena matching C++ `opgraph::arena()` (`std::mutex`), so node
/// IDs stay globally consistent across threads spawned inside a single recording session.
#[inline]
fn global_arena() -> &'static Mutex<DagArena> {
    static ARENA: OnceLock<Mutex<DagArena>> = OnceLock::new();
    ARENA.get_or_init(|| Mutex::new(DagArena::default()))
}

/// Executes a read-only closure with the locked global [`DagArena`].
#[inline]
fn with_arena<R>(f: impl FnOnce(&DagArena) -> R) -> R {
    let guard = global_arena()
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    f(&guard)
}

/// Executes a mutating closure with the locked global [`DagArena`].
#[inline]
fn with_arena_mut<R>(f: impl FnOnce(&mut DagArena) -> R) -> R {
    let mut guard = global_arena()
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    f(&mut guard)
}

/// Resets the shared global arena. Callers running concurrent test sessions should use
/// [`with_fresh_arena`] so resets never collide across unrelated sessions.
pub fn reset_arena() {
    with_arena_mut(DagArena::reset);
}

/// Clears the shared global arena and releases heap buffers between unrelated sessions.
pub fn release_arena() {
    with_arena_mut(DagArena::release);
}

/// Returns the concatenated branch-decision trace recorded in the global shared arena
/// since the last reset.
pub fn branch_trace() -> String {
    with_arena(DagArena::branch_trace)
}

/// Runs `f` inside an exclusive session over a freshly reset global shared arena.
/// Threads spawned *inside* `f` share the exact same [`DagArena`] safely via its mutex.
///
/// # Examples
///
/// ```
/// use atome_opgraph::{Real64, branch_trace, with_fresh_arena};
///
/// let trace = with_fresh_arena(|| {
///     let a = Real64::input("a", 1.0);
///     let b = Real64::input("b", 2.0);
///     assert!(a < b);
///     branch_trace()
/// });
/// assert_eq!(trace, "<T");
/// ```
pub fn with_fresh_arena<R>(f: impl FnOnce() -> R) -> R {
    static SESSION: OnceLock<Mutex<()>> = OnceLock::new();
    let _session = SESSION
        .get_or_init(|| Mutex::new(()))
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    reset_arena();
    let out = f();
    release_arena();
    out
}

/// Overflow-safe Smith complex division `(ar + i*ai) / (dr + i*di)` mirroring
/// `dev_cdiv_smith` in `cram16_batched.cu` (including exact guard evaluation order).
fn cdiv_smith(ar: Real64, ai: Real64, dr: Real64, di: Real64) -> (Real64, Real64) {
    let adr = dr.abs();
    let adi = di.abs();
    if !dr.val.is_finite() || !di.val.is_finite() || (adr == 0.0 && adi == 0.0) {
        return (Real64::constant(f64::NAN), Real64::constant(f64::NAN));
    }
    if adr >= adi {
        let ratio = di / dr;
        let denom = dr + di * ratio;
        if !denom.val.is_finite() || denom == 0.0 {
            return (Real64::constant(f64::NAN), Real64::constant(f64::NAN));
        }
        ((ar + ai * ratio) / denom, (ai - ar * ratio) / denom)
    } else {
        let ratio = dr / di;
        let denom = di + dr * ratio;
        if !denom.val.is_finite() || denom == 0.0 {
            return (Real64::constant(f64::NAN), Real64::constant(f64::NAN));
        }
        ((ar * ratio + ai) / denom, (ai * ratio - ar) / denom)
    }
}

/// Overflow-safe complex magnitude `hypot(re, im)` mirroring `cram16_batched.cu`.
fn cmag_safe(re: Real64, im: Real64) -> Real64 {
    let mut a = re.abs();
    let mut b = im.abs();
    if a < b {
        std::mem::swap(&mut a, &mut b);
    }
    if a == 0.0 {
        return Real64::constant(0.0);
    }
    let r = b / a;
    a * (Real64::constant(1.0) + r * r).sqrt()
}

/// Exact symbolic mirror of `cram16_batched_ipf_f64` from `cram16_batched.cu`
/// (single substep, single cycle).
#[allow(
    clippy::too_many_arguments,
    reason = "matches exact cram16_batched_ipf CUDA kernel parameter list"
)]
pub fn cram16_batched_ipf_mirror(
    n_zones: usize,
    n_rows: usize,
    nnz_per_zone: usize,
    row_ptr: &[usize],
    col_idx: &[usize],
    zone_vals: &[Real64],
    dt_s: &[Real64],
    n_init: &[Real64],
) -> Vec<Real64> {
    let mut n_out = Vec::with_capacity(n_init.len());
    n_out.extend_from_slice(n_init);
    let zero = Real64::constant(0.0);
    let one = Real64::constant(1.0);
    let two = Real64::constant(2.0);
    let a0 = Real64::constant(K_ALPHA0);
    // Reuse dense complex linear-system scratch across all zones and poles.
    let mut w_re = vec![zero; n_rows * n_rows];
    let mut w_im = vec![zero; n_rows * n_rows];
    let mut rhs_re = vec![zero; n_rows];
    let mut rhs_im = vec![zero; n_rows];
    for z in 0..n_zones {
        let state = &mut n_out[z * n_rows..(z + 1) * n_rows];
        let a_vals = &zone_vals[z * nnz_per_zone..(z + 1) * nnz_per_zone];
        let h_s = dt_s[z] / one;
        for pole in 0..8 {
            let theta_re = Real64::constant(K_THETA_RE[pole]);
            let theta_im = Real64::constant(K_THETA_IM[pole]);
            w_re.fill(zero);
            w_im.fill(zero);
            rhs_re.fill(zero);
            rhs_im.fill(zero);

            // Assemble shifted complex system `W = h_s * A - theta_k * I`.
            for r in 0..n_rows {
                for k in row_ptr[r]..row_ptr[r + 1] {
                    let c = col_idx[k];
                    w_re[r * n_rows + c] += h_s * a_vals[k];
                }
                w_re[r * n_rows + r] -= theta_re;
                w_im[r * n_rows + r] -= theta_im;
                rhs_re[r] = state[r];
                rhs_im[r] = zero;
            }

            // Complex Gaussian elimination with partial pivoting using `cmag_safe`.
            for k in 0..n_rows {
                let mut piv = k;
                let mut best = cmag_safe(w_re[k * n_rows + k], w_im[k * n_rows + k]);
                for r in (k + 1)..n_rows {
                    let mag = cmag_safe(w_re[r * n_rows + k], w_im[r * n_rows + k]);
                    if mag > best {
                        best = mag;
                        piv = r;
                    }
                }
                if piv != k {
                    for c in k..n_rows {
                        w_re.swap(k * n_rows + c, piv * n_rows + c);
                        w_im.swap(k * n_rows + c, piv * n_rows + c);
                    }
                    rhs_re.swap(k, piv);
                    rhs_im.swap(k, piv);
                }
                let dr = w_re[k * n_rows + k];
                let di = w_im[k * n_rows + k];
                if !dr.val.is_finite() || !di.val.is_finite() || (dr == 0.0 && di == 0.0)
                {
                    state.fill(Real64::constant(f64::NAN));
                    break;
                }
                let bk_re = rhs_re[k];
                let bk_im = rhs_im[k];
                for r in (k + 1)..n_rows {
                    let ar = w_re[r * n_rows + k];
                    let ai = w_im[r * n_rows + k];
                    if ar == 0.0 && ai == 0.0 {
                        continue;
                    }
                    let (f_re, f_im) = cdiv_smith(ar, ai, dr, di);
                    w_re[r * n_rows + k] = zero;
                    w_im[r * n_rows + k] = zero;
                    for c in (k + 1)..n_rows {
                        let kr = w_re[k * n_rows + c];
                        let ki = w_im[k * n_rows + c];
                        w_re[r * n_rows + c] -= f_re * kr - f_im * ki;
                        w_im[r * n_rows + c] -= f_re * ki + f_im * kr;
                    }
                    rhs_re[r] -= f_re * bk_re - f_im * bk_im;
                    rhs_im[r] -= f_re * bk_im + f_im * bk_re;
                }
            }

            // Back-substitution over the upper-triangular factor.
            for r in (0..n_rows).rev() {
                let mut sr = rhs_re[r];
                let mut si = rhs_im[r];
                for c in (r + 1)..n_rows {
                    let ar = w_re[r * n_rows + c];
                    let ai = w_im[r * n_rows + c];
                    let xcr = rhs_re[c];
                    let xci = rhs_im[c];
                    sr -= ar * xcr - ai * xci;
                    si -= ar * xci + ai * xcr;
                }
                let (qr, qi) =
                    cdiv_smith(sr, si, w_re[r * n_rows + r], w_im[r * n_rows + r]);
                rhs_re[r] = qr;
                rhs_im[r] = qi;
            }

            // Accumulate conjugate-pair pole contribution `2 * Re(alpha_k * x_k)`.
            let a_re = Real64::constant(K_ALPHA_IPF_RE[pole]);
            let a_im = Real64::constant(K_ALPHA_IPF_IM[pole]);
            for i in 0..n_rows {
                state[i] += two * (a_re * rhs_re[i] - a_im * rhs_im[i]);
            }
        }
        for s in state.iter_mut() {
            *s *= a0;
        }
        for s in state.iter_mut() {
            if *s < 0.0 {
                *s = zero;
            }
        }
    }
    n_out
}

/// Exact symbolic mirror of `cmfd_fission_f64` from `cmfd_resident.cu`.
///
/// # Examples
///
/// ```
/// use atome_opgraph::{Real64, cmfd_fission_mirror, with_fresh_arena};
///
/// let out = with_fresh_arena(|| {
///     let vol = [Real64::input("v0", 2.0)];
///     let prod = [Real64::input("p0", 0.5)];
///     let emit = [Real64::input("e0", 1.0)];
///     let x = [Real64::input("x0", 3.0), Real64::input("x1", 0.5)];
///     cmfd_fission_mirror(1, 1, &vol, &prod, &emit, &x)
/// });
/// assert_eq!(out[0].val, 2.0);
/// assert_eq!(out[1].val, -4.0);
/// ```
pub fn cmfd_fission_mirror(
    n_cells: usize,
    n_groups: usize,
    cell_volumes: &[Real64],
    prod_xs: &[Real64],
    emit_xs: &[Real64],
    x: &[Real64],
) -> Vec<Real64> {
    let zero = Real64::constant(0.0);
    let two = Real64::constant(2.0);
    let neg_two = Real64::constant(-2.0);
    let mut y = vec![zero; 2 * n_cells * n_groups];
    for (i, &vol) in cell_volumes.iter().enumerate().take(n_cells) {
        let base = i * n_groups;
        let mut r = zero;
        for g in 0..n_groups {
            let off = 2 * (g * n_cells + i);
            let phi0 = x[off] - two * x[off + 1];
            r += prod_xs[base + g] * phi0;
        }
        r *= vol;
        for g in 0..n_groups {
            let off = 2 * (g * n_cells + i);
            let q = emit_xs[base + g] * r;
            y[off] = q;
            y[off + 1] = neg_two * q;
        }
    }
    y
}

/// Exact symbolic mirror of `cmfd_scale_copy_f64` (`dst[i] = alpha * src[i]`).
///
/// # Examples
///
/// ```
/// use atome_opgraph::{Real64, cmfd_scale_copy_mirror, with_fresh_arena};
///
/// let dst = with_fresh_arena(|| {
///     let alpha = Real64::input("alpha", 2.5);
///     let src = [Real64::input("s0", 4.0), Real64::input("s1", -2.0)];
///     cmfd_scale_copy_mirror(alpha, &src)
/// });
/// assert_eq!(dst[0].val, 10.0);
/// assert_eq!(dst[1].val, -5.0);
/// ```
pub fn cmfd_scale_copy_mirror(alpha: Real64, src: &[Real64]) -> Vec<Real64> {
    src.iter().map(|&s| alpha * s).collect()
}

/// Exact symbolic mirror of in-place `cmfd_scale_f64` (`x[i] *= alpha`).
pub fn cmfd_scale_mirror(alpha: Real64, x: &mut [Real64]) {
    for v in x.iter_mut() {
        *v *= alpha;
    }
}

/// Exact symbolic mirror of `coarse_dot3_last_block` (ascending block order)
/// and the pure-Rust blocked triple dot-product reference.
pub fn blocked_dot3_mirror(a: &[Real64], b: &[Real64]) -> [Real64; 3] {
    const BLOCK: usize = 256;
    let zero = Real64::constant(0.0);
    let n = a.len();
    let grid = n.div_ceil(BLOCK).max(1);
    let mut sum = [zero; 3];
    // Reuse a single 256-lane CTA scratch buffer across blocks.
    let mut s = [[zero; 3]; BLOCK];
    for blk in 0..grid {
        s.fill([zero; 3]);
        // Per-thread accumulation mirroring one 256-thread CTA block.
        for (tid, slot) in s.iter_mut().enumerate() {
            let idx = blk * BLOCK + tid;
            if idx < n {
                let av = a[idx];
                let bv = b[idx];
                slot[0] += av * av;
                slot[1] += av * bv;
                slot[2] += bv * bv;
            }
        }
        // Shared-memory binary-tree reduction down to warp 0 (s = 128, 64, 32).
        let mut step = 128;
        while step >= 32 {
            for tid in 0..step {
                let hi = s[tid + step];
                s[tid][0] += hi[0];
                s[tid][1] += hi[1];
                s[tid][2] += hi[2];
            }
            step /= 2;
        }
        // Final warp-0 `__shfl_down_sync` binary tree (delta = 16, 8, 4, 2, 1).
        // Ascending `lane` visits `lane < lane + delta`, so updating in place reads
        // strictly unmodified upper lanes without copying the 256-element buffer.
        for delta in [16_usize, 8, 4, 2, 1] {
            for lane in 0..(32 - delta) {
                let hi = s[lane + delta];
                s[lane][0] += hi[0];
                s[lane][1] += hi[1];
                s[lane][2] += hi[2];
            }
        }
        // Deterministic ascending inter-block reduction matching the last-block pass.
        sum[0] += s[0][0];
        sum[1] += s[0][1];
        sum[2] += s[0][2];
    }
    sum
}

// ------------------------------------------------------------------------------------ //
// - tests section                                                                    - //
// ------------------------------------------------------------------------------------ //

#[cfg(test)]
mod tests {
    use super::*;

    /// Confirms two spawned threads record into one mutex-guarded global arena and
    /// preserve `fma`, `max`, `min`, `*=`, and `/=` DAG nodes.
    #[test]
    fn shared_global_arena_works_across_threads() {
        with_fresh_arena(|| {
            let t1 = std::thread::spawn(|| {
                let a = Real64::input("a", 2.0);
                let b = Real64::input("b", 3.0);
                let c = Real64::input("c", 5.0);
                a.fma(b, c)
            });
            let t2 = std::thread::spawn(|| {
                let x = Real64::input("x", 4.0);
                let y = Real64::input("y", 1.0);
                x.max(y).min(Real64::constant(10.0))
            });
            let r1 = t1.join().unwrap_or_else(|_| Real64::constant(0.0));
            let r2 = t2.join().unwrap_or_else(|_| Real64::constant(0.0));
            let mut combined = r1 + r2;
            combined *= Real64::constant(2.0);
            combined /= Real64::constant(4.0);
            assert_eq!(combined.val, (2.0_f64.mul_add(3.0, 5.0) + 4.0) * 2.0 / 4.0);
            let s = combined.sexpr();
            assert!(s.contains("(fma "), "missing fma node: {s}");
            assert!(s.contains("(max "), "missing max node: {s}");
            assert!(s.contains("(min "), "missing min node: {s}");
        });
    }

    /// Confirms `PartialEq` and `PartialOrd` compare concrete `.val` fields consistently
    /// with C++ `opgraph::Real64`.
    #[test]
    fn real64_comparisons_match_values() {
        with_fresh_arena(|| {
            let a = Real64::input("a", 1.5);
            let b = Real64::input("b", 2.5);
            assert!(a < b);
            assert!(b > a);
            assert!(a == 1.5);
            assert!(a <= 1.5);
            assert!(b >= 2.5);
        });
    }

    /// Confirms `branch_trace()` records all 6 comparison tags with exact `T`/`F` outcomes.
    #[test]
    fn branch_trace_records_all_comparison_tags() {
        with_fresh_arena(|| {
            let a = Real64::input("a", 1.5);
            let b = Real64::input("b", 2.5);
            assert!(a == 1.5);
            assert!(a != b);
            assert!(a < b);
            assert!(a <= b);
            assert!(b > a);
            assert!(a >= b || b >= a);
            assert_eq!(branch_trace(), "=T!T<TLT>TGFGT");
        });
    }

    /// Confirms `f64_to_exact_dyadic` roundtrips normals, subnormals, zeros, and rejects
    /// non-finite values.
    #[test]
    fn exact_dyadic_roundtrips_and_rejects_non_finite() {
        assert_eq!(f64_to_exact_dyadic(0.0), Some((0, 0)));
        assert_eq!(f64_to_exact_dyadic(-0.0), Some((0, 0)));
        assert_eq!(f64_to_exact_dyadic(f64::NAN), None);
        assert_eq!(f64_to_exact_dyadic(f64::INFINITY), None);
        assert_eq!(f64_to_exact_dyadic(f64::NEG_INFINITY), None);
        for v in [
            1.0,
            -2.0,
            0.5,
            -1.5,
            std::f64::consts::PI,
            f64::MIN_POSITIVE,
            f64::MIN_POSITIVE / 8.0,
        ] {
            let Some((m, e)) = f64_to_exact_dyadic(v) else {
                assert!(
                    f64_to_exact_dyadic(v).is_some(),
                    "expected exact dyadic pair for finite {v}"
                );
                continue;
            };
            #[allow(
                clippy::cast_precision_loss,
                reason = "IEEE-754 mantissa satisfies |m| < 2^53 so i64 -> f64 is exact"
            )]
            let mut reconstructed = m as f64;
            let mut rem = e;
            while rem > 0 {
                reconstructed *= 2.0;
                rem -= 1;
            }
            while rem < 0 {
                reconstructed *= 0.5;
                rem += 1;
            }
            assert_eq!(reconstructed.to_bits(), v.to_bits());
        }
    }

    /// Confirms `to_flocq_rocq` emits `let`-shared DAG bindings and distinguishes single-
    /// rounding `EFma` from unfused `EAdd (EMul ...)`.
    #[test]
    fn flocq_emitter_shares_subgraphs_and_preserves_fma_contract() {
        let (shared, fused, unfused) = with_fresh_arena(|| {
            let a = Real64::input("a", 2.0);
            let b = Real64::input("b", 3.0);
            let c = Real64::input("c", 5.0);
            let t = a + b;
            let s = (t * t).to_flocq_rocq();
            let f = a.fma(b, c).to_flocq_rocq();
            let u = (a * b + c).to_flocq_rocq();
            (s, f, u)
        });
        assert_eq!(
            shared,
            Ok(
                "let n0 := EAdd (EVar \"a\"%string) (EVar \"b\"%string) in\nEMul n0 n0"
                    .to_owned()
            )
        );
        assert_eq!(
            fused,
            Ok(
                "EFma (EVar \"a\"%string) (EVar \"b\"%string) (EVar \"c\"%string)"
                    .to_owned()
            )
        );
        assert_eq!(
            unfused,
            Ok(
                "EAdd (EMul (EVar \"a\"%string) (EVar \"b\"%string)) (EVar \"c\"%string)"
                    .to_owned()
            )
        );
    }
}
