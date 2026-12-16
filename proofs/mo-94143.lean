import OMAStatements.S_mo_94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have hformula : ∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
    intro k
    have hsimp : ∀ l : ℕ, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = (2 : ℝ)⁻¹ ^ l := fun l => by ring
    simp_rw [hsimp]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    induction k with
    | zero => decide
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hdiv : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
      have hdiv2 : 2 ∣ (m + 1) * (m + 1 + 1) := (Nat.even_mul_succ_self (m + 1)).two_dvd
      have hmul : 2 * (m + 1 + m * (m + 1) / 2) = 2 * ((m + 1) * (m + 1 + 1) / 2) := by
        rw [mul_add, Nat.mul_div_cancel' hdiv, Nat.mul_div_cancel' hdiv2]
        ring
      omega
  refine ⟨hformula, ?_⟩
  simp_rw [hformula]
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  intro k
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  rcases k with _ | k
  · simp
  · have h2 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    omega
