import OMAStatements.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha hj
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hj
      exact inv_ne_zero ha (by simpa using hj)
    have hmul : j * (a * (1 - a)) = 432 := by
      have := (div_eq_div_iff ha (by norm_num : (432 : ℝ) ≠ 0)).mp hj
      linarith
    field_simp [hj0]
    linear_combination -4 * hmul
  · intro k hk
    set s : ℝ := Real.sqrt (4 * k ^ 2 - 1728 ^ 2)
    have hdisc_pos : 0 < 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hsq : s ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hdisc_pos.le
    have hlt : s < -(2 * k) := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have hd_eq : OMA.S_mse_2069657.d k = -(2 * k + s) / 1728 := rfl
    have hdpos : 0 < OMA.S_mse_2069657.d k := by
      rw [hd_eq]; linarith
    have hquad : OMA.S_mse_2069657.d k ^ 2 + k / 432 * OMA.S_mse_2069657.d k + 1 = 0 := by
      rw [hd_eq]
      linear_combination (1 / 1728 ^ 2 : ℝ) * hsq
    refine ⟨hdpos, hquad, ?_⟩
    have hdne : OMA.S_mse_2069657.d k ≠ 0 := hdpos.ne'
    field_simp [hdne]
    nlinarith [hquad]
