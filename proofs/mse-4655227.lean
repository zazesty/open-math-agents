import OMAStatements.S_mse_4655227

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have h1 : Real.pi / 3 < Real.arccos (1 / 3) := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos])]
    rw [Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 5) (by linarith [Real.pi_pos])]
    have hcos : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
      have heq : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
      rw [heq, Real.cos_two_mul, Real.cos_pi_div_five]
      have h5 : Real.sqrt 5 < 7 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos (2 * Real.pi / 5)]) hcos (by norm_num)
  refine ⟨h1, h2, ?_⟩
  intro n hEq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt6 : (n : ℝ) < 6 := by nlinarith
  have hgt5 : (5 : ℝ) < (n : ℝ) := by nlinarith
  have hn6 : n < 6 := by exact_mod_cast hlt6
  have hn5 : 5 < n := by exact_mod_cast hgt5
  omega
