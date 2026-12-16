import OMAStatements.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  rw [Polynomial.coeff_mul]
  have hterm_nn : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal i, 0 ≤ A.coeff p.1 * B.coeff p.2 :=
    fun p _ => mul_nonneg (hA p.1) (hB p.2)
  refine ⟨Finset.sum_nonneg hterm_nn, ?_⟩
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal i, A.coeff p.1 * B.coeff p.2 = 0 := by
      intro p hp
      have hp_sum : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases ha : A.coeff p.1 = 0
      · simp [ha]
      · have hapos : 0 < A.coeff p.1 := lt_of_le_of_ne (hA p.1) (Ne.symm ha)
        have hble : B.coeff p.2 ≤ 0 := hno p.1 p.2 hp_sum hapos
        have hb0 : B.coeff p.2 = 0 := le_antisymm hble (hB p.2)
        simp [hb0]
    rw [Finset.sum_eq_zero hzero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨j, k, hjk, ha, hb⟩
    have hmem : (j, k) ∈ Finset.HasAntidiagonal.antidiagonal i :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hjk
    have hle : A.coeff j * B.coeff k ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, A.coeff p.1 * B.coeff p.2 :=
      Finset.single_le_sum hterm_nn hmem
    linarith [mul_pos ha hb]
