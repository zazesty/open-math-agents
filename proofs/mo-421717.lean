import OMAStatements.S_mo_421717

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  constructor
  · intro hirr
    rcases hb with rfl | rfl
    · exfalso
      have hfac : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C 0 : Polynomial ℚ) =
          Polynomial.X * (Polynomial.X + Polynomial.C a) := by
        simp; ring
      rw [hfac] at hirr
      rcases hirr.isUnit_or_isUnit rfl with hu | hu
      · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at hd
      · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (Polynomial.X + Polynomial.C a : Polynomial ℚ).natDegree = 1 :=
          Polynomial.natDegree_X_add_C a
        omega
    · rfl
  · rintro rfl
    set P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C 1
    have hdeg : P.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C 1 : Polynomial ℚ).natDegree = 2 := by
        compute_degree!
      exact h1
    have hnoroot : ∀ x : ℚ, P.eval x ≠ 0 := by
      intro x
      simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      rcases ha with rfl | rfl
      · nlinarith [sq_nonneg x]
      · nlinarith [sq_nonneg (2 * x + 1)]
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro p q hpq
      have hp0 : p ≠ 0 := by
        rintro rfl; simp at hpq
        have : P.natDegree = 0 := by rw [hpq]; simp
        omega
      have hq0 : q ≠ 0 := by
        rintro rfl; simp at hpq
        have : P.natDegree = 0 := by rw [hpq]; simp
        omega
      have hsum : p.natDegree + q.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
      have hdeg0 : p.natDegree = 0 ∨ q.natDegree = 0 := by
        by_contra hne
        push_neg at hne
        have hp1 : p.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hp0, hp1]; rfl)
        have hPr : P.eval r = 0 := by
          rw [hpq, Polynomial.eval_mul, hr, zero_mul]
        exact hnoroot r hPr
      rcases hdeg0 with hp0d | hq0d
      · left
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp0, hp0d]
        rfl
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hq0d]
        rfl
