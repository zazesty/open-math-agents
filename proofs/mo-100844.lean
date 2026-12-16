import OMAStatements.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  dsimp only
  constructor
  · exact Matrix.det_transvection_of_ne 0 1 (by decide) t
  · unfold OMA.S_mo_100844.pf
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    simp [OMA.S_mo_100844.skew, Matrix.transvection, Matrix.single]
    ring
