/-
  Raftel Partial-TEE BFT: Dual-Quorum Counting, Intersection (Lemma 5.1),
  Honest Liveness, and Sharpness Counterexamples.
  Pure Lean 4 v4.14.0 standard library — zero external dependencies.
-/

namespace Raftel

/-- Count the number of elements `i : Fin n` satisfying `P i = true`. -/
def countP : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
    countP n (fun i => P i.castSucc) + (if P (Fin.last n) then 1 else 0)

theorem countP_le (n : Nat) (P : Fin n → Bool) : countP n P ≤ n := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    have h := ih (fun i => P i.castSucc)
    rcases Bool.eq_false_or_eq_true (P (Fin.last n)) with hp | hp <;> simp [hp] <;> omega

theorem countP_mono {n : Nat} {P Q : Fin n → Bool}
    (h : ∀ i, P i = true → Q i = true) : countP n P ≤ countP n Q := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    have h1 := ih (P := fun i => P i.castSucc) (Q := fun i => Q i.castSucc)
      (fun i hi => h i.castSucc hi)
    have h2 : (if P (Fin.last n) then 1 else 0) ≤ (if Q (Fin.last n) then 1 else 0) := by
      cases hp : P (Fin.last n) with
      | false => simp
      | true =>
        have hq := h (Fin.last n) hp
        simp [hq]
    omega

theorem countP_and_add_or (n : Nat) (P Q : Fin n → Bool) :
    countP n (fun i => P i && Q i) + countP n (fun i => P i || Q i) =
    countP n P + countP n Q := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    have h := ih (fun i => P i.castSucc) (fun i => Q i.castSucc)
    rcases Bool.eq_false_or_eq_true (P (Fin.last n)) with hp | hp <;> rcases Bool.eq_false_or_eq_true (Q (Fin.last n)) with hq | hq <;> simp [hp, hq] <;> omega

theorem countP_inter_ge (n : Nat) (P Q : Fin n → Bool) :
    countP n P + countP n Q ≤ n + countP n (fun i => P i && Q i) := by
  have h1 := countP_and_add_or n P Q
  have h2 := countP_le n (fun i => P i || Q i)
  omega

theorem countP_inter_subset_ge {n : Nat} {S P Q : Fin n → Bool}
    (hP : ∀ i, P i = true → S i = true)
    (hQ : ∀ i, Q i = true → S i = true) :
    countP n P + countP n Q ≤ countP n S + countP n (fun i => P i && Q i) := by
  have h1 := countP_and_add_or n P Q
  have h2 : countP n (fun i => P i || Q i) ≤ countP n S := by
    apply countP_mono
    intro i hi
    cases hp : P i <;> cases hq : Q i <;> simp [hp, hq] at hi
    · exact hQ i hq
    · exact hP i hp
    · exact hP i hp
  omega

theorem countP_partition (n : Nat) (P Q : Fin n → Bool) :
    countP n P = countP n (fun i => P i && Q i) + countP n (fun i => P i && !Q i) := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    have h := ih (fun i => P i.castSucc) (fun i => Q i.castSucc)
    rcases Bool.eq_false_or_eq_true (P (Fin.last n)) with hp | hp <;> rcases Bool.eq_false_or_eq_true (Q (Fin.last n)) with hq | hq <;> simp [hp, hq] <;> omega

theorem countP_add_not (n : Nat) (P : Fin n → Bool) :
    countP n P + countP n (fun i => !P i) = n := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    have h := ih (fun i => P i.castSucc)
    rcases Bool.eq_false_or_eq_true (P (Fin.last n)) with hp | hp <;> simp [hp] <;> omega

theorem exists_of_countP_pos {n : Nat} {P : Fin n → Bool}
    (h : 0 < countP n P) : ∃ i : Fin n, P i = true := by
  induction n with
  | zero => simp [countP] at h
  | succ n ih =>
    simp only [countP] at h
    cases hp : P (Fin.last n) with
    | true => exact ⟨Fin.last n, hp⟩
    | false =>
      simp [hp] at h
      obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩

/-- Heterogeneous partial-TEE system configuration over `n` replicas. -/
structure Config (n : Nat) where
  isTEE : Fin n → Bool
  isByz : Fin n → Bool

namespace Config

def m {n : Nat} (cfg : Config n) : Nat := countP n cfg.isTEE

def byzCount {n : Nat} (cfg : Config n) : Nat := countP n cfg.isByz

def isHonest {n : Nat} (cfg : Config n) (i : Fin n) : Bool := !cfg.isByz i

/-- Replicas that cannot equivocate: honest replicas and TEE-enabled replicas. -/
def isNonEquiv {n : Nat} (cfg : Config n) (i : Fin n) : Bool :=
  cfg.isHonest i || cfg.isTEE i

end Config

/-- Raftel tight fault-tolerance bound: `f < max(n/3, m/2)`, i.e. `n ≥ 3f+1 ∨ m ≥ 2f+1`. -/
def Resilience (n m f : Nat) : Prop :=
  3 * f + 1 ≤ n ∨ 2 * f + 1 ≤ m

/-- TEE-Quorum threshold `Q_T = max(⌊m/2⌋ + 1, f + 1)`. -/
def Q_T (m f : Nat) : Nat := max (m / 2 + 1) (f + 1)

/-- Mixed-Quorum threshold `Q_M = n - f`. -/
def Q_M (n f : Nat) : Nat := n - f

/-- A TEE-Quorum contains at least `Q_T(m, f)` replicas, all TEE-enabled. -/
def IsTEEQuorum {n : Nat} (cfg : Config n) (f : Nat) (Q : Fin n → Bool) : Prop :=
  (∀ i, Q i = true → cfg.isTEE i = true) ∧ Q_T cfg.m f ≤ countP n Q

/-- A Mixed-Quorum contains at least `Q_M(n, f)` arbitrary replicas. -/
def IsMixedQuorum (n f : Nat) (Q : Fin n → Bool) : Prop :=
  Q_M n f ≤ countP n Q

/-- A valid Raftel dual quorum is either a TEE-Quorum or a Mixed-Quorum. -/
def IsValidQuorum {n : Nat} (cfg : Config n) (f : Nat) (Q : Fin n → Bool) : Prop :=
  IsTEEQuorum cfg f Q ∨ IsMixedQuorum n f Q

/-- Case 1 (Mixed/Mixed): Under `Resilience`, any two Mixed-Quorums share a non-equivocating replica. -/
theorem mixed_mixed_intersection {n f : Nat} (cfg : Config n)
    (hByz : cfg.byzCount ≤ f)
    (hRes : Resilience n cfg.m f)
    {M1 M2 : Fin n → Bool}
    (hM1 : IsMixedQuorum n f M1)
    (hM2 : IsMixedQuorum n f M2) :
    ∃ i : Fin n, M1 i = true ∧ M2 i = true ∧ cfg.isNonEquiv i = true := by
  have hInter := countP_inter_ge n M1 M2
  unfold IsMixedQuorum Q_M at hM1 hM2
  have hRes' : f ≤ n := by
    cases hRes with
    | inl h => omega
    | inr h =>
      have hm : cfg.m ≤ n := countP_le n cfg.isTEE
      omega
  have hInterSize : n - 2 * f ≤ countP n (fun i => M1 i && M2 i) := by omega
  cases hRes with
  | inl hClassical =>
    -- Classical branch: intersection has ≥ f+1 replicas, so at least one is honest.
    have hPart := countP_partition n (fun i => M1 i && M2 i) cfg.isByz
    have hByzSub : countP n (fun i => (M1 i && M2 i) && cfg.isByz i) ≤ cfg.byzCount := by
      apply countP_mono
      intro i hi
      cases hm1 : M1 i <;> cases hm2 : M2 i <;> cases hb : cfg.isByz i <;> simp [hm1, hm2, hb] at hi ⊢
    have hPos : 0 < countP n (fun i => (M1 i && M2 i) && !cfg.isByz i) := by omega
    obtain ⟨i, hi⟩ := exists_of_countP_pos hPos
    cases hm1 : M1 i <;> cases hm2 : M2 i <;> cases hb : cfg.isByz i <;>
      simp [hm1, hm2, hb] at hi
    exact ⟨i, hm1, hm2, by simp [Config.isNonEquiv, Config.isHonest, hb]⟩
  | inr hTEEDom =>
    -- TEE-dominated branch: intersection size ≥ n - 2f > n - m = #non-TEE, so ≥ 1 TEE replica.
    have hPart := countP_partition n (fun i => M1 i && M2 i) cfg.isTEE
    have hNonTEESub : countP n (fun i => (M1 i && M2 i) && !cfg.isTEE i) ≤
        countP n (fun i => !cfg.isTEE i) := by
      apply countP_mono
      intro i hi
      cases hm1 : M1 i <;> cases hm2 : M2 i <;> cases ht : cfg.isTEE i <;> simp [hm1, hm2, ht] at hi ⊢
    have hSumTEE := countP_add_not n cfg.isTEE
    have hPos : 0 < countP n (fun i => (M1 i && M2 i) && cfg.isTEE i) := by
      unfold Config.m at hTEEDom
      omega
    obtain ⟨i, hi⟩ := exists_of_countP_pos hPos
    cases hm1 : M1 i <;> cases hm2 : M2 i <;> cases ht : cfg.isTEE i <;>
      simp [hm1, hm2, ht] at hi
    exact ⟨i, hm1, hm2, by simp [Config.isNonEquiv, ht]⟩

/-- Case 2 (TEE/Mixed): Any TEE-Quorum and Mixed-Quorum intersect in at least one TEE replica. -/
theorem tee_mixed_intersection {n f : Nat} (cfg : Config n)
    {T M : Fin n → Bool}
    (hT : IsTEEQuorum cfg f T)
    (hM : IsMixedQuorum n f M) :
    ∃ i : Fin n, T i = true ∧ M i = true ∧ cfg.isNonEquiv i = true := by
  have hInter := countP_inter_ge n T M
  rcases hT with ⟨hTsub, hTsize⟩
  unfold IsMixedQuorum Q_M at hM
  unfold Q_T at hTsize
  have hTge : f + 1 ≤ countP n T := Nat.le_trans (Nat.le_max_right _ _) hTsize
  have hTle : countP n T ≤ n := countP_le n T
  have hPos : 0 < countP n (fun i => T i && M i) := by omega
  obtain ⟨i, hi⟩ := exists_of_countP_pos hPos
  cases ht : T i <;> cases hm : M i <;> simp [ht, hm] at hi
  have hiTEE : cfg.isTEE i = true := hTsub i ht
  exact ⟨i, ht, hm, by simp [Config.isNonEquiv, hiTEE]⟩

/-- Case 3 (TEE/TEE): Any two TEE-Quorums intersect in at least one TEE replica. -/
theorem tee_tee_intersection {n f : Nat} (cfg : Config n)
    {T1 T2 : Fin n → Bool}
    (hT1 : IsTEEQuorum cfg f T1)
    (hT2 : IsTEEQuorum cfg f T2) :
    ∃ i : Fin n, T1 i = true ∧ T2 i = true ∧ cfg.isNonEquiv i = true := by
  rcases hT1 with ⟨hT1sub, hT1size⟩
  rcases hT2 with ⟨hT2sub, hT2size⟩
  have hInter := countP_inter_subset_ge hT1sub hT2sub
  unfold Q_T at hT1size hT2size
  have h1 : cfg.m / 2 + 1 ≤ countP n T1 := Nat.le_trans (Nat.le_max_left _ _) hT1size
  have h2 : cfg.m / 2 + 1 ≤ countP n T2 := Nat.le_trans (Nat.le_max_left _ _) hT2size
  unfold Config.m at h1 h2
  have hPos : 0 < countP n (fun i => T1 i && T2 i) := by omega
  obtain ⟨i, hi⟩ := exists_of_countP_pos hPos
  cases ht1 : T1 i <;> cases ht2 : T2 i <;> simp [ht1, ht2] at hi
  have hiTEE : cfg.isTEE i = true := hT1sub i ht1
  exact ⟨i, ht1, ht2, by simp [Config.isNonEquiv, hiTEE]⟩

/-- Lemma 5.1 (Raftel Dual-Quorum Intersection):
    Under `Resilience n cfg.m f`, any two valid quorums share a non-equivocating replica. -/
theorem dual_quorum_intersection {n f : Nat} (cfg : Config n)
    (hByz : cfg.byzCount ≤ f)
    (hRes : Resilience n cfg.m f)
    {Q1 Q2 : Fin n → Bool}
    (hQ1 : IsValidQuorum cfg f Q1)
    (hQ2 : IsValidQuorum cfg f Q2) :
    ∃ i : Fin n, Q1 i = true ∧ Q2 i = true ∧ cfg.isNonEquiv i = true := by
  cases hQ1 with
  | inl hT1 =>
    cases hQ2 with
    | inl hT2 => exact tee_tee_intersection cfg hT1 hT2
    | inr hM2 => exact tee_mixed_intersection cfg hT1 hM2
  | inr hM1 =>
    cases hQ2 with
    | inl hT2 =>
      obtain ⟨i, hiT, hiM, hiNE⟩ := tee_mixed_intersection cfg hT2 hM1
      exact ⟨i, hiM, hiT, hiNE⟩
    | inr hM2 => exact mixed_mixed_intersection cfg hByz hRes hM1 hM2

/-- Honest Liveness: the set of honest replicas always forms a valid Mixed-Quorum. -/
theorem honest_mixed_quorum_liveness {n f : Nat} (cfg : Config n)
    (hByz : cfg.byzCount ≤ f) :
    IsMixedQuorum n f cfg.isHonest := by
  unfold IsMixedQuorum Q_M Config.isHonest
  have hSum := countP_add_not n cfg.isByz
  unfold Config.byzCount at hByz
  omega

/-- Negative Control 1 (Formal Sharpness of the `f + 1` term in `Q_T`):
    At `(n, m, f) = (10, 4, 3)` (valid classical resilience `10 ≥ 3*3+1`),
    dropping `f + 1` to `Q_T' = ⌊m/2⌋ + 1 = 3` admits completely disjoint T and M quorums. -/
theorem qt_sharpness_counterexample :
    ∃ (T M : Fin 10 → Bool),
      Resilience 10 4 3 ∧
      (∀ i, T i = true → i.val < 4) ∧
      countP 10 T = 4 / 2 + 1 ∧
      countP 10 M = Q_M 10 3 ∧
      (∀ i, ¬ (T i = true ∧ M i = true)) := by
  refine ⟨fun i => decide (i.val < 3), fun i => decide (3 ≤ i.val), ?_, ?_, ?_, ?_, ?_⟩
  · left; omega
  · intro i hi
    simp at hi
    omega
  · decide
  · decide
  · intro i ⟨h1, h2⟩
    simp at h1 h2
    omega

/-- Negative Control 3 (Formal Necessity of Checker+ Enclave Lock in TEE-Dominated Regime):
    At `(n, m, f) = (6, 5, 2)` (valid TEE-dominated resilience `5 ≥ 2*2+1`),
    there exist two Mixed-Quorums `M1, M2` whose intersection contains ZERO honest replicas,
    relying solely on Byzantine TEE replica 4's enclave lock for cross-view safety. -/
theorem enclave_lock_necessity_witness :
    let cfg : Config 6 := {
      isTEE := fun i => decide (i.val < 5)
      isByz := fun i => decide (4 ≤ i.val)
    }
    ∃ (M1 M2 : Fin 6 → Bool),
      cfg.byzCount ≤ 2 ∧
      Resilience 6 cfg.m 2 ∧
      IsMixedQuorum 6 2 M1 ∧
      IsMixedQuorum 6 2 M2 ∧
      (∀ i, M1 i = true → M2 i = true → cfg.isHonest i = false) ∧
      (∃ i, M1 i = true ∧ M2 i = true ∧ cfg.isTEE i = true ∧ cfg.isByz i = true) := by
  dsimp only
  refine ⟨fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5),
          fun i => decide (i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · right; decide
  · unfold IsMixedQuorum Q_M; decide
  · unfold IsMixedQuorum Q_M; decide
  · intro i h1 h2
    simp [Config.isHonest] at h1 h2 ⊢; omega
  · refine ⟨⟨4, by omega⟩, by decide, by decide, by decide, by decide⟩

end Raftel
