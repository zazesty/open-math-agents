import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have hpi := h (Real.pi / 4)
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hab : a * b * Real.sqrt 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp hab with hab0 | hrt0
    · exact mul_eq_zero.mp hab0
    · exact absurd hrt0 hpos.ne'
  · rintro (rfl | rfl) <;> intro x <;> ring
