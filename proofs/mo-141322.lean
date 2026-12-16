import OMAStatements.S_mo_141322

open OMA.S_mo_141322

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [Matrix.scalar, Matrix.diagonal, M, w]
    ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix, Matrix.scalar, Matrix.diagonal, M, w,
      Fin.succAbove]
    ring
