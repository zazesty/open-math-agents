import OMAStatements.S_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨by nlinarith [sq_nonneg (y - 1 / 2)], by nlinarith [sq_nonneg (y - 1 / 2)],
            by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [sq_nonneg (x - 1 / 2)]⟩
  · intro x1 y1 x2 y2 _ _ _ _ _ _ _ _
    nlinarith
