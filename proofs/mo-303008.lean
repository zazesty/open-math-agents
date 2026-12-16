import OMAStatements.S_mo_303008

theorem OMA.solution : type_of% @OMA.S_mo_303008.main := by
  intro a b c
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_303008.U, OMA.S_mo_303008.J, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
