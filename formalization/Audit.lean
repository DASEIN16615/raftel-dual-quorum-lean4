/-
  Adversarial Audit Script for Raftel Partial-TEE BFT Formalization.
  Verifies all 13 main theorems typecheck with zero sorry/admit/axiom/native_decide
  and prints exact axiom dependencies via `#print axioms`.
-/
import Raftel

#print axioms Raftel.mixed_mixed_intersection
#print axioms Raftel.tee_mixed_intersection
#print axioms Raftel.tee_tee_intersection
#print axioms Raftel.dual_quorum_intersection
#print axioms Raftel.honest_mixed_quorum_liveness
#print axioms Raftel.qt_sharpness_counterexample
#print axioms Raftel.enclave_lock_necessity_witness
#print axioms Raftel.resilience_tightness_partition
#print axioms Raftel.tightness_zero_non_equiv_intersection
#print axioms Raftel.Execution.prepared_block_uniqueness
#print axioms Raftel.Execution.safe_extension_across_views
#print axioms Raftel.Execution.raftel_safety
#print axioms Raftel.Execution.execution_non_vacuous
