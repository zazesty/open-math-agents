import OMAStatements.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hsym hS
  have htr : S.trace = OMA.S_mo_346962.T.trace := by
    rw [hS, Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  have hdet : S.det = OMA.S_mo_346962.T.det := by
    rw [hS, Matrix.det_mul, Matrix.det_mul]
    have hdetPQ : Q.det * P.det = 1 := by
      rw [← Matrix.det_mul, hQP, Matrix.det_one]
    linear_combination OMA.S_mo_346962.T.det * hdetPQ
  have hTtr : OMA.S_mo_346962.T.trace = 0 := by
    simp [OMA.S_mo_346962.T, Matrix.trace_fin_two]
  have hTdet : OMA.S_mo_346962.T.det = 1 := by
    simp [OMA.S_mo_346962.T, Matrix.det_fin_two]
  rw [hTtr, Matrix.trace_fin_two] at htr
  rw [hTdet, Matrix.det_fin_two] at hdet
  have hsym01 : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  have h11 : S 1 1 = -S 0 0 := by linarith
  rw [hsym01, h11] at hdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
