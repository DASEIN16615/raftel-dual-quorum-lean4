# Formal Verification & Trust-Boundary Report

## 1. Verification Status
- **Build Status**: **VERIFIED (Real Lean v4.14.0 Compilation Passed)**
- **Toolchain**: `leanprover/lean4:v4.14.0` (pure Lean 4 core standard library; **zero** Mathlib or external packages)
- **Strictness Flags**: `moreLeanArgs = ["-DwarningAsError=true"]` in `lakefile.toml`; `lake env lean -DwarningAsError=true Audit.lean`
- **Source Hygiene**: Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `partial` in any `.lean` source file.
- **Axiom Audit (`verification/lean_audit.log`)**: All 13 audited theorems depend exclusively on Lean's standard kernel axioms (`propext`, `Quot.sound`, and `Classical.choice` for `resilience_tightness_partition`).

## 2. Theorem Inventory & Mapping to arXiv:2609.09742v2

| Lean 4 Theorem | Module | Corresponding Result in [arXiv:2609.09742v2](https://arxiv.org/abs/2609.09742) | Axioms |
| :--- | :--- | :--- | :--- |
| `Raftel.mixed_mixed_intersection` | `Raftel.Quorum` | Lemma 5.1 (Mixed/Mixed case, both $n\ge 3f+1$ and $m\ge 2f+1$ branches) | `propext`, `Quot.sound` |
| `Raftel.tee_mixed_intersection` | `Raftel.Quorum` | Lemma 5.1 (TEE/Mixed case) | `propext`, `Quot.sound` |
| `Raftel.tee_tee_intersection` | `Raftel.Quorum` | Lemma 5.1 (TEE/TEE case) | `propext`, `Quot.sound` |
| `Raftel.dual_quorum_intersection` | `Raftel.Quorum` | **Lemma 5.1** (Full Dual-Quorum Intersection) | `propext`, `Quot.sound` |
| `Raftel.honest_mixed_quorum_liveness` | `Raftel.Quorum` | Mixed-Quorum availability under $f$ crash faults | `propext`, `Quot.sound` |
| `Raftel.qt_sharpness_counterexample` | `Raftel.Quorum` | Sharpness witness for the $f+1$ term in $Q_T$ at $(10,4,3)$ | `propext`, `Quot.sound` |
| `Raftel.enclave_lock_necessity_witness` | `Raftel.Quorum` | Zero-honest Mixed/Mixed intersection witness at $(6,5,2)$ | `propext`, `Quot.sound` |
| `Raftel.resilience_tightness_partition` | `Raftel.Tightness` | **Section 4.1 Tightness** ($f < \max\{n/3, m/2\}$ necessity, $\forall n,m,f$) | `propext`, `Classical.choice`, `Quot.sound` |
| `Raftel.Execution.prepared_block_uniqueness` | `Raftel.Safety` | Section 5.5 Prepared-Block Uniqueness | `propext`, `Quot.sound` |
| `Raftel.Execution.safe_extension_across_views` | `Raftel.Safety` | Section 5.5 Safe Extension Across Views (strong induction) | `propext`, `Quot.sound` |
| `Raftel.tightness_zero_non_equiv_intersection` | `Raftel.Tightness` | Explicit zero non-equivocating intersection corollary | `propext`, `Classical.choice`, `Quot.sound` |
| `Raftel.Execution.raftel_safety` | `Raftel.Safety` | **Theorem 5.2** (Abstract-Trace Commit Safety) | `propext`, `Quot.sound` |
| `Raftel.Execution.execution_non_vacuous` | `Raftel.Safety` | Non-vacuity witness for `Execution 4 1 Nat` (fast + 4-phase) | `propext`, `Quot.sound` |

## 3. Honest Trust-Boundary Disclosure (In-Kernel vs. Out-of-Kernel)
To avoid overclaiming, we explicitly distinguish what is machine-checked inside Lean 4 from what remains an axiomatized interface assumption:
- **Verified 100% inside Lean 4 kernel**:
  1. All finite-set counting and pigeonhole inequalities over `Fin n` (proved from first principles without Mathlib).
  2. Full parametric dual-quorum intersection for all $(n, m, f) \in \mathbb{N}^3$ satisfying $n \ge 3f+1 \lor m \ge 2f+1$.
  3. Full parametric tightness partition construction for all $(n, m, f)$ with $2 \le n, m \le n, f \le n$ violating $f < \max\{n/3, m/2\}$.
  4. Both formal negative-control witnesses (`qt_sharpness_counterexample` and `enclave_lock_necessity_witness`).
  5. Abstract execution-trace safety (`prepared_block_uniqueness`, `safe_extension_across_views`, `raftel_safety`) derived from `dual_quorum_intersection`, `non_equiv_vote`, and `lock_rule`.
- **Assumed at the abstract execution interface (outside Lean kernel)**:
  1. Cryptographic signature unforgeability, collision-resistant hashing for `BlockTree`, and hardware remote attestation (`isTEE`).
  2. Concrete implementation equivalence between SGX enclave C++/Rust code of `Checker+` and the abstract predicates `non_equiv_vote` and `lock_rule`.
  3. Partial-synchrony pacemaker liveness after GST (only honest-quorum availability `honest_mixed_quorum_liveness` is proved in Lean).
