import OMAStatements.S_mo_396048

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have hcomp1 : (X - C 1 : ℚ[X]).comp (X ^ 2) = (X - C 1) * (X + C 1) := by
    simp [sub_comp, X_comp, C_comp]
    ring
  have hcomp2 : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    simp [add_comp, pow_comp, X_comp, C_comp, map_ofNat]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, hcomp2⟩⟩
  · exact Polynomial.irreducible_X_sub_C (1 : ℚ)
  · rw [hcomp1]
    intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (X - C 1 : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (X + C 1 : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
      omega
  · set P : ℚ[X] := X ^ 2 + C 4
    have hdeg : P.natDegree = 2 := by
      have : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
      exact this
    have hnoroot : ∀ x : ℚ, P.eval x ≠ 0 := by
      intro x
      simp [P]
      nlinarith [sq_nonneg x]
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
        push Not at hne
        have hp1 : p.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hp0, hp1]; rfl)
        have hPr : P.eval r = 0 := by rw [hpq, Polynomial.eval_mul, hr, zero_mul]
        exact hnoroot r hPr
      rcases hdeg0 with hp0d | hq0d
      · left
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp0, hp0d]; rfl
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hq0d]; rfl
  · rw [hcomp2]
    intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
