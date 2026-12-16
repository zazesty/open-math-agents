import OMAStatements.S_mo_72801

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x1 x2 y1 y2 h12 h1y
  have hd1 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd2 : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr h1y⟩ <;>
    (field_simp [hd1, hd2]; ring)
