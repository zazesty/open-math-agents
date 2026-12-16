import OMAStatements.S_mo_172837

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d1 d2 d3
  rw [Matrix.det_fin_two]
  dsimp only [Matrix.submatrix, OMA.S_mo_172837.perturbedPath]
  simp
  ring
