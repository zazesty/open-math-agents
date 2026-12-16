import OMAStatements.S_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  simp only [Matrix.det_fin_two_of, zero_mul, sub_zero, zero_sub]
  refine ⟨trivial, by ring, ?_⟩
  simp [neg_eq_zero, mul_eq_zero]
