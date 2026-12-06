/-
  Raftel Partial-TEE BFT: Constructive Tightness of f < max(n/3, m/2).
  Proves that for EVERY (n, m, f) with 2 ≤ n, m ≤ n, 1 ≤ f ≤ n violating
  `Resilience n m f` (i.e. n ≤ 3f ∧ m ≤ 2f), there exists a 3-way split-brain
  partition (S1, S2, S3) with |S1|, |S2|, |S3| ≤ f, S1 and S2 non-empty,
  S3 consisting exclusively of non-TEE replicas, such that S1 ∪ S3 and S2 ∪ S3
  both have size ≥ n - f yet intersect solely in the equivocating set S3.
-/
import Raftel.Quorum

namespace Raftel

private theorem countP_congr {n : Nat} {P Q : Fin n → Bool}
    (h : ∀ i, P i = Q i) : countP n P = countP n Q := by
  have heq : P = Q := funext h
  rw [heq]

private theorem countP_false (n : Nat) : countP n (fun _ => false) = 0 := by
  induction n with
  | zero => simp [countP]
  | succ n ih => simp [countP, ih]

private theorem countP_interval (n a b : Nat) (hab : a ≤ b) (hbn : b ≤ n) :
    countP n (fun i => decide (a ≤ i.val ∧ i.val < b)) = b - a := by
  induction n generalizing a b with
  | zero =>
    have : a = 0 ∧ b = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; simp [countP]
  | succ n ih =>
    simp only [countP, Fin.val_last]
    have hcast : ∀ i : Fin n, i.castSucc.val = i.val := fun _ => rfl
    by_cases hbn' : b ≤ n
    · have h1 : countP n (fun i => decide (a ≤ i.castSucc.val ∧ i.castSucc.val < b)) =
                countP n (fun i => decide (a ≤ i.val ∧ i.val < b)) := by
        apply countP_congr; intro i; rw [hcast]
      rw [h1, ih a b hab hbn']
      have hnot : ¬ (a ≤ n ∧ n < b) := by omega
      simp [hnot]
    · have hb_eq : b = n + 1 := by omega
      subst hb_eq
      by_cases han : a ≤ n
      · have h1 : countP n (fun i => decide (a ≤ i.castSucc.val ∧ i.castSucc.val < n + 1)) =
                  countP n (fun i => decide (a ≤ i.val ∧ i.val < n)) := by
          apply countP_congr; intro i; rw [hcast]
          have hi : i.val < n := i.isLt
          have hi1 : i.val < n + 1 := by omega
          simp [hi, hi1]
        rw [h1, ih a n han (Nat.le_refl n)]
        have hlast : a ≤ n ∧ n < n + 1 := ⟨han, by omega⟩
        simp [hlast]
        omega
      · have ha_eq : a = n + 1 := by omega
        subst ha_eq
        have h1 : countP n (fun i => decide (n + 1 ≤ i.castSucc.val ∧ i.castSucc.val < n + 1)) =
                  countP n (fun _ => false) := by
          apply countP_congr; intro i; rw [hcast]
          have hi : i.val < n := i.isLt
          have hnot : ¬ (n + 1 ≤ i.val ∧ i.val < n + 1) := by omega
          simp [hnot]
        rw [h1, countP_false]
        have hnot : ¬ (n + 1 ≤ n ∧ n < n + 1) := by omega
        simp [hnot]

/-- Exact Tightness Theorem (Converse of Lemma 5.1 / Section 4.1 Impossibility):
    Whenever `2 ≤ n`, `m ≤ n`, `1 ≤ f ≤ n`, and `¬ Resilience n m f` (so `n ≤ 3f ∧ m ≤ 2f`),
    with canonical TEE replicas `{0, ..., m-1}`, there exists a 3-way split-brain partition
    `(S1, S2, S3)` where:
      - `S1, S2, S3` partition `Fin n` pairwise disjointly;
      - `S1` and `S2` are both non-empty;
      - `|S1| ≤ f`, `|S2| ≤ f`, `|S3| ≤ f`;
      - `S3` contains exclusively non-TEE replicas (hence can be corrupted to equivocate);
      - Both `S1 ∪ S3` and `S2 ∪ S3` satisfy the Mixed-Quorum size `≥ n - f`,
        while their intersection `S3` contains zero non-equivocating replicas. -/
theorem resilience_tightness_partition (n m f : Nat)
    (hn : 2 ≤ n) (hm : m ≤ n) (hfn : f ≤ n)
    (hFail : ¬ Resilience n m f) :
    ∃ (S1 S2 S3 : Fin n → Bool),
      (∀ i, (S1 i = true ∨ S2 i = true ∨ S3 i = true)) ∧
      (∀ i, ¬ (S1 i = true ∧ S2 i = true)) ∧
      (∀ i, ¬ (S1 i = true ∧ S3 i = true)) ∧
      (∀ i, ¬ (S2 i = true ∧ S3 i = true)) ∧
      0 < countP n S1 ∧
      0 < countP n S2 ∧
      countP n S1 ≤ f ∧
      countP n S2 ≤ f ∧
      countP n S3 ≤ f ∧
      (∀ i, S3 i = true → m ≤ i.val) ∧
      Q_M n f ≤ countP n (fun i => S1 i || S3 i) ∧
      Q_M n f ≤ countP n (fun i => S2 i || S3 i) := by
  have hn3f : n ≤ 3 * f := Nat.le_of_not_lt (fun h => hFail (Or.inl h))
  have hm2f : m ≤ 2 * f := Nat.le_of_not_lt (fun h => hFail (Or.inr h))
  let b : Nat := max (max m 2) (n - f)
  let a : Nat := b / 2
  have hb_le_n : b ≤ n := by omega
  have hb_le_2f : b ≤ 2 * f := by omega
  have hb_ge_2 : 2 ≤ b := by omega
  have hb_ge_m : m ≤ b := by omega
  have ha_ge_1 : 1 ≤ a := by omega
  have ha_le_f : a ≤ f := by omega
  have hba_ge_1 : 1 ≤ b - a := by omega
  have hba_le_f : b - a ≤ f := by omega
  have hnb_le_f : n - b ≤ f := by omega
  let S1 : Fin n → Bool := fun i => decide (0 ≤ i.val ∧ i.val < a)
  let S2 : Fin n → Bool := fun i => decide (a ≤ i.val ∧ i.val < b)
  let S3 : Fin n → Bool := fun i => decide (b ≤ i.val ∧ i.val < n)
  have hc1 : countP n S1 = a := by
    have := countP_interval n 0 a (Nat.zero_le a) (by omega)
    simpa [S1] using this
  have hc2 : countP n S2 = b - a := by
    have := countP_interval n a b (by omega) hb_le_n
    simpa [S2] using this
  have hc3 : countP n S3 = n - b := by
    have := countP_interval n b n hb_le_n (Nat.le_refl n)
    simpa [S3] using this
  have hdisj13 : countP n (fun i => S1 i && S3 i) = 0 := by
    rw [countP_congr (Q := fun _ => false) (fun i => by simp [S1, S3]; try omega)]
    exact countP_false n
  have hdisj23 : countP n (fun i => S2 i && S3 i) = 0 := by
    rw [countP_congr (Q := fun _ => false) (fun i => by simp [S2, S3]; try omega)]
    exact countP_false n
  have hu13 := countP_and_add_or n S1 S3
  have hu23 := countP_and_add_or n S2 S3
  refine ⟨S1, S2, S3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    by_cases h1 : i.val < a
    · left; simp [S1, h1]
    · by_cases h2 : i.val < b
      · right; left; simp [S2, h2]; omega
      · right; right; simp [S3, hi]; omega
  · intro i ⟨h1, h2⟩; simp [S1, S2] at h1 h2; omega
  · intro i ⟨h1, h3⟩; simp [S1, S3] at h1 h3; omega
  · intro i ⟨h2, h3⟩; simp [S2, S3] at h2 h3; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro i h3; simp [S3] at h3; omega
  · unfold Q_M; omega
  · unfold Q_M; omega

end Raftel

namespace Raftel

/-- Explicit Closing Corollary:
    Under the tightness partition `(S1, S2, S3)` with canonical TEE set `[0, m)`
    and Byzantine set `S3` (`|S3| ≤ f`), the two Mixed-Quorums `M1 = S1 ∪ S3` and
    `M2 = S2 ∪ S3` contain ZERO non-equivocating replicas in their intersection. -/
theorem tightness_zero_non_equiv_intersection (n m f : Nat)
    (hn : 2 ≤ n) (hm : m ≤ n) (hfn : f ≤ n)
    (hFail : ¬ Resilience n m f) :
    ∃ (cfg : Config n) (M1 M2 : Fin n → Bool),
      cfg.m = m ∧
      cfg.byzCount ≤ f ∧
      IsMixedQuorum n f M1 ∧
      IsMixedQuorum n f M2 ∧
      (∀ i, M1 i = true → M2 i = true → cfg.isNonEquiv i = false) := by
  obtain ⟨S1, S2, S3, _, h12, _, _, _, _, _, _, hS3le, hS3nonTEE, hM1, hM2⟩ :=
    resilience_tightness_partition n m f hn hm hfn hFail
  let cfg : Config n := {
    isTEE := fun i => decide (i.val < m)
    isByz := S3
  }
  have hm_eq : cfg.m = m := by
    unfold Config.m
    have h0 := countP_interval n 0 m (Nat.zero_le m) hm
    have hEq : (fun i : Fin n => decide (i.val < m)) = (fun i : Fin n => decide (0 ≤ i.val ∧ i.val < m)) := by
      funext i; simp
    simpa [cfg, hEq] using h0
  refine ⟨cfg, fun i => S1 i || S3 i, fun i => S2 i || S3 i, hm_eq, hS3le, hM1, hM2, ?_⟩
  intro i hi1 hi2
  rcases Bool.eq_false_or_eq_true (S3 i) with h3 | h3
  · have hnonTEE : m ≤ i.val := hS3nonTEE i h3
    have hTEEfalse : decide (i.val < m) = false := by
      simp; omega
    simp [Config.isNonEquiv, Config.isHonest, cfg, h3, hTEEfalse]
  · simp [h3] at hi1 hi2
    exact False.elim (h12 i ⟨hi1, hi2⟩)

end Raftel
