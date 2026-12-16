import OMAStatements.S_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t => -Real.cos (x + t)) (Real.sin (x + y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => x + t) 1 y := (hasDerivAt_id y).const_add x
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (x + t)) (-Real.sin (x + y) * 1) y :=
      (Real.hasDerivAt_cos (x + y)).comp y h1
    have h3 : HasDerivAt (fun t : ℝ => -(Real.cos (x + t))) (-(-Real.sin (x + y) * 1)) y :=
      h2.neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun y => Real.sin (x + y)) MeasureTheory.volume 0 L :=
    (Real.continuous_sin.comp (continuous_const.add continuous_id)).intervalIntegrable 0 L
  have heval : ∫ y in (0 : ℝ)..L, Real.sin (x + y) = -Real.cos (x + L) - (-Real.cos (x + 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heval, abs_div, abs_of_pos hL]
  refine div_le_div_of_nonneg_right ?_ hL.le
  have h1 : |Real.cos (x + L)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one _
  simp only [add_zero, sub_neg_eq_add]
  calc
    |-Real.cos (x + L) + Real.cos x| ≤ |-Real.cos (x + L)| + |Real.cos x| := abs_add_le _ _
    _ = |Real.cos (x + L)| + |Real.cos x| := by rw [abs_neg]
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num
