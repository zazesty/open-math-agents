import OMAStatements.S_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y h
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hsq : (‖x‖ + ‖y‖) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]
  · refine ⟨1, -1, ?_, ?_⟩ <;> norm_num
