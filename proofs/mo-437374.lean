import OMAStatements.S_mo_437374

open OMA.S_mo_437374 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  dsimp only
  have h2 : (2 : MvPolynomial (Fin 3) ℝ) = C 2 := (map_ofNat C 2).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℝ) = C 3 := (map_ofNat C 3).symm
  rw [Fin.sum_univ_three]
  simp only [h2, h3, map_add, map_sub, map_neg, pderiv_mul, pderiv_pow,
    pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    neg_zero, pderiv_C]
  ring
