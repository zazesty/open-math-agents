import OMAStatements.S_mo_250339

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have hsq_le : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by omega
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_gt_atTop (2 * a)).exists
  set N : ℕ := max K 4
  have hdom : ∀ᶠ i : ℕ in Filter.atTop, ‖a ^ i * (1 / b) ^ (2 ^ i)‖ ≤ (1 / 2 : ℝ) ^ i := by
    filter_upwards [Filter.eventually_ge_atTop N] with i hi
    have hiK : K ≤ i := le_trans (le_max_left K 4) hi
    have hi4 : 4 ≤ i := le_trans (le_max_right K 4) hi
    have hKi : K * i ≤ 2 ^ i := calc
      K * i ≤ i * i := Nat.mul_le_mul_right i hiK
      _ = i ^ 2 := (sq i).symm
      _ ≤ 2 ^ i := hsq_le i hi4
    have hpow : (2 * a) ^ i ≤ b ^ (2 ^ i) := calc
      (2 * a) ^ i ≤ (b ^ K) ^ i := pow_le_pow_left₀ (by positivity) hK.le i
      _ = b ^ (K * i) := (pow_mul b K i).symm
      _ ≤ b ^ (2 ^ i) := pow_le_pow_right₀ hb.le hKi
    have hnn : 0 ≤ a ^ i * (1 / b) ^ (2 ^ i) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hbpos : (0 : ℝ) < b ^ (2 ^ i) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_div, inv_pow, div_le_iff₀ hbpos]
    rw [← div_eq_inv_mul, le_div_iff₀' h2pos]
    rw [mul_pow] at hpow
    linarith
  exact Summable.of_norm_bounded_eventually_nat (g := fun i : ℕ => (1 / 2 : ℝ) ^ i)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hdom
