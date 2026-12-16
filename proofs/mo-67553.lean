import OMAStatements.S_mo_67553

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    set a := (∑ j : Fin n, f j) / (n : ℝ)
    set b := (∑ j : Fin n, g j) / (n : ℝ)
    have hsum_f : ∑ i : Fin n, (f i - a) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [a]
      field_simp
      ring
    have hsum_g : ∑ i : Fin n, (g i - b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [b]
      field_simp
      ring
    have hpt : ∀ i : Fin n, (f i - a) * (g i - b) =
        f i * g i - a * b - a * (g i - b) - b * (f i - a) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_g, hsum_f, mul_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
