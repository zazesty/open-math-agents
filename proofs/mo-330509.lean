import OMAStatements.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G hdeg
  classical
  have h1 : ∀ v : Fin n, G.degree v = 1 := by
    intro v
    have := hdeg v
    unfold OMA.S_mo_330509.vertexDegree at this
    convert this
  have hhand := G.sum_degrees_eq_twice_card_edges
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hhand
  unfold OMA.S_mo_330509.edgeCount
  convert hhand.symm
