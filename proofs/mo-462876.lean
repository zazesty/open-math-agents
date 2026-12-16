import OMAStatements.S_mo_462876

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_462876.A]
  · rw [Matrix.charpoly_fin_two]
    simp [OMA.S_mo_462876.A, Matrix.trace_fin_two, Matrix.det_fin_two, map_ofNat]
    ring
