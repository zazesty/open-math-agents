import OMAStatements.S_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hterm : ∀ i j : Fin n, (a i j / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    intro i j
    rw [div_pow, ha i j, hsq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]
