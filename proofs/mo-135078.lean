import OMAStatements.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  constructor
  · intro a ha T
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ)) / a) (Complex.exp (a * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
        have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
        simpa using this
      have h2 := (h1.cexp).div_const a
      simpa [mul_div_cancel_right₀ _ ha] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (a * (t : ℂ))) MeasureTheory.volume 0 T :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · intro T
    simp
