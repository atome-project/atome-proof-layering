# SPDX-License-Identifier: MIT
ROCQ_SWITCH ?= atome-rocq

.PHONY: help fmt fmt-check doc-check check-axioms check-axioms-strict check-assumptions check-rocq-switch check-bridge-map check-trusted check-creusot-warnings check-status-claims export-mox-k-check export-opgraph-flocq export-opgraph-flocq-check rocq rocq-clean layer2 opgraph faial-drf check-all

help:
	@echo "atome-proof-layering targets:"
	@echo "  make fmt                  Format Rust (rustfmt.toml) and C++20 (.clang-format)"
	@echo "  make fmt-check            Check formatting, SPDX headers, and 90/79/80-col banners"
	@echo "  make doc-check            Build rustdoc (-D warnings) across all Rust crates & run doc-tests"
	@echo "  make check-axioms         Fail closed on uncommented Admitted/admit./Abort./Axiom/Parameter/Conjecture"
	@echo "  make check-axioms-strict  Same as check-axioms, plus require Qed. in every rocq/theories/*.v file"
	@echo "  make check-assumptions    Run Print Assumptions on all 60 headline Layer 1 theorems"
	@echo "  make check-rocq-switch    Verify installed opam packages match rocq/atome-rocq.opam.switch"
	@echo "  make check-bridge-map     Verify doc/BRIDGE-MAP.md matches Rocq theorems and local harnesses"
	@echo "  make check-trusted        Verify exact #[trusted] (simd_lane=10) and unsafe { (simd_arch=16) locks"
	@echo "  make check-creusot-warnings Lock Creusot frontend warning census (0/0)"
	@echo "  make check-status-claims  Verify README/BRIDGE-MAP status claims match live counts"
	@echo "  make faial-drf            Verify Faial static DRF annotations across opgraph/cpp/kernels/*.cu"
	@echo "  make export-mox-k-check   Verify rocq/theories/MoxKCoeffs.v matches Carbajo (2001) SHA-256"
	@echo "  make export-opgraph-flocq       Regenerate rocq/theories/OpgraphFlocqAst.v from opgraph ExprDag mirrors"
	@echo "  make export-opgraph-flocq-check Verify rocq/theories/OpgraphFlocqAst.v matches live opgraph mirrors"
	@echo "  make rocq                 Build rocq/theories/*.v out-of-tree via Dune (rocq/_build/)"
	@echo "  make rocq-clean           Remove compiled Rocq/Dune build output under rocq/"
	@echo "  make layer2               Test, lint, Creusot-replay, and Kani-check layer2_rust/ (host_audit + simd_lane + simd_arch)"
	@echo "  make opgraph              Clippy + C++20 <-> Rust symbolic ExprDag equivalence + mutation tests"
	@echo "  make check-all            Run the complete standalone verification suite"

fmt:
	cd layer2_rust && cargo fmt --all
	cd opgraph && cargo fmt --all
	cd scripts/export_mox_k && cargo fmt --all
	@if command -v clang-format >/dev/null 2>&1; then \
		clang-format -i --style=file opgraph/cpp/expr_dag.h opgraph/cpp/opgraph_harness.cpp; \
	else \
		echo "note: clang-format not found on PATH; skipping C++20 formatting"; \
	fi

fmt-check:
	cd layer2_rust && cargo fmt --all -- --check
	cd opgraph && cargo fmt --all -- --check
	cd scripts/export_mox_k && cargo fmt --all -- --check
	./scripts/check_rust_style.sh
	./scripts/check_cpp_style.sh
	./scripts/check_rocq_style.sh

doc-check:
	cd layer2_rust && RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --locked
	cd layer2_rust && cargo test --workspace --doc --locked
	cd opgraph && RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --locked
	cd opgraph && cargo test --doc --locked
	cd scripts/export_mox_k && RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --locked

check-axioms:
	./scripts/check_rocq_axioms.sh

check-axioms-strict:
	./scripts/check_rocq_axioms.sh --strict

check-assumptions:
	ROCQ_SWITCH="$(ROCQ_SWITCH)" ./scripts/check_rocq_assumptions.sh

check-rocq-switch:
	ROCQ_SWITCH="$(ROCQ_SWITCH)" ./scripts/check_rocq_switch.sh

check-bridge-map:
	./scripts/check_bridge_map.sh

check-trusted:
	./scripts/check_trusted_count.sh

check-creusot-warnings:
	./scripts/check_creusot_warnings.sh

check-status-claims:
	./scripts/check_status_claims.sh

faial-drf:
	./scripts/check_faial_drf.sh

export-mox-k-check:
	cargo run --manifest-path scripts/export_mox_k/Cargo.toml -- --check

export-opgraph-flocq:
	cargo run --manifest-path opgraph/Cargo.toml --bin export_opgraph_flocq

export-opgraph-flocq-check:
	cargo run --manifest-path opgraph/Cargo.toml --bin export_opgraph_flocq -- --check

rocq:
	@if command -v dune >/dev/null 2>&1 && command -v rocq >/dev/null 2>&1; then \
		cd rocq && dune build; \
	elif command -v opam >/dev/null 2>&1 && opam switch list --color=never --short 2>/dev/null | grep -qx "$(ROCQ_SWITCH)"; then \
		cd rocq && opam exec --switch="$(ROCQ_SWITCH)" -- dune build; \
	else \
		echo "error: neither 'dune'+'rocq' in PATH nor opam switch '$(ROCQ_SWITCH)' found."; \
		echo "Provision an isolated opam switch (see rocq/README.md) before running 'make rocq'."; \
		exit 1; \
	fi

rocq-clean:
	rm -rf rocq/_build
	find rocq -type f \( -name '*.vo' -o -name '*.vok' -o -name '*.vos' -o -name '*.glob' -o -name '.*.aux' -o -name '.*.cache' -o -name 'Makefile.coq*' \) -delete

layer2:
	cd layer2_rust && cargo test --workspace
	cd layer2_rust && cargo clippy --workspace --all-targets -- -D warnings
	cd layer2_rust && cargo creusot --replay
	@if command -v cargo-kani >/dev/null 2>&1; then \
		cd layer2_rust && cargo kani --workspace --output-format terse; \
	else \
		echo "note: cargo-kani not installed; skipping Kani check"; \
	fi

opgraph:
	cargo clippy --manifest-path opgraph/Cargo.toml --all-targets -- -D warnings
	cargo test --manifest-path opgraph/Cargo.toml -- --nocapture

check-all: fmt-check doc-check check-trusted check-status-claims export-opgraph-flocq-check rocq check-rocq-switch check-axioms-strict check-assumptions export-mox-k-check layer2 check-creusot-warnings opgraph faial-drf check-bridge-map
