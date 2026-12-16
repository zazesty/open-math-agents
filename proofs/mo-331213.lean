import OMAStatements.S_mo_331213

theorem OMA.solution : type_of% @OMA.S_mo_331213.main := by
  intro p1 p2 u1 phi phi1 hphi hp2
  nlinarith [mul_nonneg hphi hp2, sq_nonneg u1]
