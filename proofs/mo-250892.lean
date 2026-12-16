import OMAStatements.S_mo_250892

theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.Q, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.Q, OMA.S_mo_250892.A, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [OMA.S_mo_250892.Q, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.A, OMA.S_mo_250892.D] <;> norm_num
