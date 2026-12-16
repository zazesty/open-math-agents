import OMAStatements.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    unfold OMA.S_mo_279602.S
    calc ‖∑ n ∈ Finset.Icc 1 N, z ^ (OMA.S_mo_279602.H n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (OMA.S_mo_279602.H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
          rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
            hz, Real.log_one, zero_mul, Real.exp_zero]
      _ = (N : ℝ) := by simp [Nat.card_Icc]
  · unfold OMA.S_mo_279602.S
    simp [Complex.one_cpow, Nat.card_Icc]
