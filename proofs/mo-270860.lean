import OMAStatements.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  dsimp only
  constructor
  · intro h0
    have h0' : Complex.I * (a : ℂ) = 0 := congrFun h0 0
    rcases mul_eq_zero.mp h0' with hI | ha0
    · exact Complex.I_ne_zero hI
    · exact ha (Complex.ofReal_eq_zero.mp ha0)
  · ext i
    fin_cases i
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (b : ℂ) * (Complex.I * (a : ℂ))
          = (Complex.I * Complex.I) * ((a : ℂ) * (b : ℂ)) := by ring
        _ = -(a : ℂ) * (b : ℂ) := by rw [hI]; ring
        _ = lam ^ 2 := hlam.symm
        _ = lam * lam := sq lam
