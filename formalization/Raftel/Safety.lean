/-
  Raftel Partial-TEE BFT: Abstract-Trace Protocol Safety Invariants
  Formalizes:
    - Dual-path commit conditions (TEE-leader 2-phase fast path & non-TEE 4-phase path)
    - Prepared-Block Uniqueness (same view, same phase)
    - Safe Extension Across Views (strong induction over views)
    - Theorem 5.2 (Abstract-Trace Commit Safety: no two committed blocks conflict)
    - Explicit Non-Vacuity Witness (`execution_non_vacuous`)
  Pure Lean 4 v4.14.0 standard library.
-/
import Raftel.Quorum

namespace Raftel

/-- Protocol phases of Raftel (Section 5.2): new-view, prepare, pre-commit, commit. -/
inductive Phase where
  | nv
  | prep
  | prec
  | com
  deriving DecidableEq, Repr

/-- Abstract blockchain structure with a reflexive, transitive extension relation. -/
structure BlockTree (Block : Type) where
  Extends : Block → Block → Prop
  extends_refl : ∀ b, Extends b b
  extends_trans : ∀ {a b c}, Extends a b → Extends b c → Extends a c

/-- Abstract execution trace of Raftel over `n` replicas and fault bound `f`. -/
structure Execution (n f : Nat) (Block : Type) where
  cfg : Config n
  tree : BlockTree Block
  isLeaderTEE : Nat → Bool
  byz_bound : cfg.byzCount ≤ f
  resilience : Resilience n cfg.m f
  /-- `vote r v ph b` means replica `r` signed a message/vote for `b` in `(v, ph)`. -/
  vote : Fin n → Nat → Phase → Block → Prop
  /-- `locked r v b` means replica `r` updated its lock to `(v, b)`
      (on non-TEE leader path via `pre-commit` QC; on TEE-leader fast path via Checker+ `prep`). -/
  locked : Fin n → Nat → Block → Prop
  /-- Non-equivocation: neither honest replicas nor TEE replicas vote for two distinct blocks
      in the same `(view, phase)`. -/
  non_equiv_vote :
    ∀ r v ph b1 b2,
      cfg.isNonEquiv r = true →
      vote r v ph b1 →
      vote r v ph b2 →
      b1 = b2
  /-- Raftel Enclave + Honest Lock Rule (Checker+ & SafeNode):
      If a non-equivocating replica `r` is locked on `(v, b)` and votes in `prep`
      for `b'` in a strictly higher view `v' > v`, then either `b'` extends `b`,
      or `b'` is justified by a valid `prep`-QC from some strictly higher intermediate
      view `v_j` with `v < v_j < v'`. -/
  lock_rule :
    ∀ r v v' b b',
      cfg.isNonEquiv r = true →
      locked r v b →
      v < v' →
      vote r v' Phase.prep b' →
      tree.Extends b' b ∨
        ∃ vj bj Qj,
          v < vj ∧ vj < v' ∧
          IsValidQuorum cfg f Qj ∧
          (∀ q, Qj q = true → vote q vj Phase.prep bj) ∧
          tree.Extends b' bj

namespace Execution

/-- A valid Quorum Certificate (TEE-QC or Mixed-QC) for `(v, ph, b)`. -/
def ValidQC {n f : Nat} {Block : Type} (E : Execution n f Block)
    (v : Nat) (ph : Phase) (b : Block) : Prop :=
  ∃ Q : Fin n → Bool, IsValidQuorum E.cfg f Q ∧ ∀ r, Q r = true → E.vote r v ph b

/-- TEE-leader 2-phase fast path (`nv -> prep`): requires a `nv` QC, `prep` QC,
    and a valid quorum locked on `(v, b)` via Checker+. -/
def IsFastCommit {n f : Nat} {Block : Type} (E : Execution n f Block)
    (v : Nat) (b : Block) : Prop :=
  E.isLeaderTEE v = true ∧
  E.ValidQC v Phase.nv b ∧
  E.ValidQC v Phase.prep b ∧
  ∃ Q : Fin n → Bool, IsValidQuorum E.cfg f Q ∧ ∀ r, Q r = true → E.locked r v b

/-- Non-TEE leader 4-phase standard path (`nv -> prep -> prec -> com`). -/
def IsStandardCommit {n f : Nat} {Block : Type} (E : Execution n f Block)
    (v : Nat) (b : Block) : Prop :=
  E.ValidQC v Phase.nv b ∧
  E.ValidQC v Phase.prep b ∧
  E.ValidQC v Phase.prec b ∧
  E.ValidQC v Phase.com b ∧
  ∃ Q : Fin n → Bool, IsValidQuorum E.cfg f Q ∧ ∀ r, Q r = true → E.locked r v b

/-- A block `b` is committed in view `v` via either the TEE-leader fast path
    or the standard 4-phase BFT commit path. -/
def CommittedIn {n f : Nat} {Block : Type} (E : Execution n f Block)
    (v : Nat) (b : Block) : Prop :=
  E.IsFastCommit v b ∨ E.IsStandardCommit v b

private theorem committed_prep_qc {n f : Nat} {Block : Type} {E : Execution n f Block}
    {v : Nat} {b : Block} (h : E.CommittedIn v b) : E.ValidQC v Phase.prep b := by
  cases h with
  | inl hf => exact hf.2.2.1
  | inr hs => exact hs.2.1

private theorem committed_lock_quorum {n f : Nat} {Block : Type} {E : Execution n f Block}
    {v : Nat} {b : Block} (h : E.CommittedIn v b) :
    ∃ Q : Fin n → Bool, IsValidQuorum E.cfg f Q ∧ ∀ r, Q r = true → E.locked r v b := by
  cases h with
  | inl hf => exact hf.2.2.2
  | inr hs => exact hs.2.2.2.2

/-- Lemma (Prepared-Block Uniqueness, Section 5.5):
    In any view `v` and phase `ph`, two valid QCs cannot certify distinct blocks. -/
theorem prepared_block_uniqueness {n f : Nat} {Block : Type}
    (E : Execution n f Block)
    {v : Nat} {ph : Phase} {b1 b2 : Block}
    (h1 : E.ValidQC v ph b1)
    (h2 : E.ValidQC v ph b2) :
    b1 = b2 := by
  rcases h1 with ⟨Q1, hQ1, hv1⟩
  rcases h2 with ⟨Q2, hQ2, hv2⟩
  obtain ⟨r, hr1, hr2, hrNE⟩ :=
    dual_quorum_intersection E.cfg E.byz_bound E.resilience hQ1 hQ2
  exact E.non_equiv_vote r v ph b1 b2 hrNE (hv1 r hr1) (hv2 r hr2)

/-- Lemma (Safe Extension Across Views, Section 5.5):
    If block `b` is committed in view `v`, then EVERY block `b'` that achieves a
    valid `prep`-QC in any view `v' ≥ v` extends `b`. -/
theorem safe_extension_across_views {n f : Nat} {Block : Type}
    (E : Execution n f Block)
    {v : Nat} {b : Block}
    (hCom : E.CommittedIn v b) :
    ∀ v' b', v ≤ v' → E.ValidQC v' Phase.prep b' → E.tree.Extends b' b := by
  intro v'
  refine Nat.strongRecOn (motive := fun k => ∀ b', v ≤ k → E.ValidQC k Phase.prep b' → E.tree.Extends b' b) v' ?_
  intro k ih b' hvk hQC'
  by_cases heq : k = v
  · subst heq
    have hbe : b' = b := E.prepared_block_uniqueness hQC' (committed_prep_qc hCom)
    subst hbe
    exact E.tree.extends_refl b'
  · have hlt : v < k := by omega
    rcases committed_lock_quorum hCom with ⟨Qlock, hQlock, hLocked⟩
    rcases hQC' with ⟨Qprep, hQprep, hVoted⟩
    obtain ⟨r, hrLock, hrPrep, hrNE⟩ :=
      dual_quorum_intersection E.cfg E.byz_bound E.resilience hQlock hQprep
    have hRule := E.lock_rule r v k b b' hrNE (hLocked r hrLock) hlt (hVoted r hrPrep)
    cases hRule with
    | inl hExt => exact hExt
    | inr hJust =>
      rcases hJust with ⟨vj, bj, Qj, hvj_gt, hvj_lt, hQj, hvj_votes, hExt_b'_bj⟩
      have hExt_bj_b : E.tree.Extends bj b :=
        ih vj hvj_lt bj (by omega) ⟨Qj, hQj, hvj_votes⟩
      exact E.tree.extends_trans hExt_b'_bj hExt_bj_b

/-- Theorem 5.2 (Raftel Abstract-Trace Safety):
    No two committed blocks can conflict — for any `b1` committed in view `v1`
    and `b2` committed in view `v2`, one extends the other. -/
theorem raftel_safety {n f : Nat} {Block : Type}
    (E : Execution n f Block)
    {v1 v2 : Nat} {b1 b2 : Block}
    (h1 : E.CommittedIn v1 b1)
    (h2 : E.CommittedIn v2 b2) :
    E.tree.Extends b1 b2 ∨ E.tree.Extends b2 b1 := by
  by_cases hle : v1 ≤ v2
  · right
    exact E.safe_extension_across_views h1 v2 b2 hle (committed_prep_qc h2)
  · left
    exact E.safe_extension_across_views h2 v1 b1 (by omega) (committed_prep_qc h1)

/-- Non-Vacuity Witness:
    Demonstrates that `Execution 4 1 Nat` is inhabited and non-trivial:
    block `1` commits via the TEE-leader fast path in view `1` (using a TEE-Quorum),
    and block `2` commits via the standard 4-phase path in view `2` (using a Mixed-Quorum). -/
theorem execution_non_vacuous :
    ∃ (E : Execution 4 1 Nat), E.IsFastCommit 1 1 ∧ E.IsStandardCommit 2 2 := by
  let cfg4 : Config 4 := {
    isTEE := fun i => decide (i.val < 2)
    isByz := fun i => decide (i.val = 3)
  }
  let treeNat : BlockTree Nat := {
    Extends := fun a b => b ≤ a
    extends_refl := fun _ => Nat.le_refl _
    extends_trans := fun h1 h2 => Nat.le_trans h2 h1
  }
  let E : Execution 4 1 Nat := {
    cfg := cfg4
    tree := treeNat
    isLeaderTEE := fun v => decide (v = 1)
    byz_bound := by decide
    resilience := Or.inl (by omega)
    vote := fun _ v _ b => b = v
    locked := fun _ v b => b = v
    non_equiv_vote := fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm
    lock_rule := fun _ v v' b b' _ hlock hlt hvote => by
      left
      show b ≤ b'
      omega
  }
  let Qtee : Fin 4 → Bool := fun i => decide (i.val < 2)
  let Qmix : Fin 4 → Bool := fun i => decide (i.val < 3)
  have hQtee : IsValidQuorum cfg4 1 Qtee := by
    left
    refine ⟨fun i hi => hi, ?_⟩
    unfold Q_T Config.m; decide
  have hQmix : IsValidQuorum cfg4 1 Qmix := by
    right
    unfold IsMixedQuorum Q_M; decide
  refine ⟨E, ?_, ?_⟩
  · refine ⟨by decide, ⟨Qtee, hQtee, fun _ _ => rfl⟩, ⟨Qtee, hQtee, fun _ _ => rfl⟩,
            ⟨Qtee, hQtee, fun _ _ => rfl⟩⟩
  · refine ⟨⟨Qmix, hQmix, fun _ _ => rfl⟩, ⟨Qmix, hQmix, fun _ _ => rfl⟩,
            ⟨Qmix, hQmix, fun _ _ => rfl⟩, ⟨Qmix, hQmix, fun _ _ => rfl⟩,
            ⟨Qmix, hQmix, fun _ _ => rfl⟩⟩

end Execution
end Raftel
