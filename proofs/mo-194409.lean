import OMAStatements.S_mo_194409

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  constructor
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      exact ⟨9, by norm_num⟩
    · have hsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = 0 := by
        have hfac : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) = w ^ 7 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
      have hnorm1 : ‖w‖ = 1 := by
        have h7 : ‖w‖ ^ 7 = 1 := by rw [← norm_pow, hw, norm_one]
        have hnn : 0 ≤ ‖w‖ := norm_nonneg w
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖w‖ ^ 7 < 1 ^ 7 := pow_lt_pow_left₀ hlt hnn (by norm_num)
          norm_num at this; linarith
        · have : 1 ^ 7 < ‖w‖ ^ 7 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          norm_num at this; linarith
      have hconj : starRingEnd ℂ w = w ^ 6 := by
        have hmul : w * starRingEnd ℂ w = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
        have hw0 : w ≠ 0 := by intro h0; simp [h0] at hnorm1
        apply mul_left_cancel₀ hw0
        calc w * starRingEnd ℂ w = 1 := hmul
          _ = w ^ 7 := hw.symm
          _ = w * w ^ 6 := by ring
      refine ⟨2, ?_⟩
      have hsq : ((‖w ^ 3 + w + 1‖ ^ 2 : ℝ) : ℂ) = (w ^ 3 + w + 1) * starRingEnd ℂ (w ^ 3 + w + 1) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hval : (w ^ 3 + w + 1) * starRingEnd ℂ (w ^ 3 + w + 1) = (2 : ℂ) := by
        simp only [map_add, map_pow, map_one, hconj]
        have h9 : w ^ 9 = w ^ 2 := by calc w ^ 9 = w ^ 7 * w ^ 2 := by ring
          _ = w ^ 2 := by rw [hw, one_mul]
        have h18 : w ^ 18 = w ^ 4 := by calc w ^ 18 = (w ^ 7) ^ 2 * w ^ 4 := by ring
          _ = w ^ 4 := by rw [hw]; ring
        have h19 : w ^ 19 = w ^ 5 := by calc w ^ 19 = (w ^ 7) ^ 2 * w ^ 5 := by ring
          _ = w ^ 5 := by rw [hw]; ring
        linear_combination hsum + w ^ 3 * h18 + h19 + h18 + h9 + 2 * hw
      have hfinal : ((‖w ^ 3 + w + 1‖ ^ 2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) := by
        rw [hsq, hval]; norm_num
      exact_mod_cast hfinal
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      exact ⟨16, by norm_num⟩
    · have hsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12 = 0 := by
        have hfac : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12) = w ^ 13 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
      have hnorm1 : ‖w‖ = 1 := by
        have h13 : ‖w‖ ^ 13 = 1 := by rw [← norm_pow, hw, norm_one]
        have hnn : 0 ≤ ‖w‖ := norm_nonneg w
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖w‖ ^ 13 < 1 ^ 13 := pow_lt_pow_left₀ hlt hnn (by norm_num)
          norm_num at this; linarith
        · have : 1 ^ 13 < ‖w‖ ^ 13 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          norm_num at this; linarith
      have hconj : starRingEnd ℂ w = w ^ 12 := by
        have hmul : w * starRingEnd ℂ w = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
        have hw0 : w ≠ 0 := by intro h0; simp [h0] at hnorm1
        apply mul_left_cancel₀ hw0
        calc w * starRingEnd ℂ w = 1 := hmul
          _ = w ^ 13 := hw.symm
          _ = w * w ^ 12 := by ring
      refine ⟨3, ?_⟩
      have hsq : ((‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 : ℝ) : ℂ) =
          (w ^ 6 + w ^ 5 + w ^ 2 + 1) * starRingEnd ℂ (w ^ 6 + w ^ 5 + w ^ 2 + 1) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hval : (w ^ 6 + w ^ 5 + w ^ 2 + 1) * starRingEnd ℂ (w ^ 6 + w ^ 5 + w ^ 2 + 1) = (3 : ℂ) := by
        simp only [map_add, map_pow, map_one, hconj]
        have hc2 : (w ^ 12) ^ 2 = w ^ 11 := by calc (w ^ 12) ^ 2 = w ^ 13 * w ^ 11 := by ring
          _ = w ^ 11 := by rw [hw, one_mul]
        have hc5 : (w ^ 12) ^ 5 = w ^ 8 := by calc (w ^ 12) ^ 5 = (w ^ 13) ^ 4 * w ^ 8 := by ring
          _ = w ^ 8 := by rw [hw]; ring
        have hc6 : (w ^ 12) ^ 6 = w ^ 7 := by calc (w ^ 12) ^ 6 = (w ^ 13) ^ 5 * w ^ 7 := by ring
          _ = w ^ 7 := by rw [hw]; ring
        rw [hc2, hc5, hc6]
        have hr14 : w ^ 14 = w := by calc w ^ 14 = w ^ 13 * w := by ring
          _ = w := by rw [hw, one_mul]
        have hr16 : w ^ 16 = w ^ 3 := by calc w ^ 16 = w ^ 13 * w ^ 3 := by ring
          _ = w ^ 3 := by rw [hw, one_mul]
        have hr17 : w ^ 17 = w ^ 4 := by calc w ^ 17 = w ^ 13 * w ^ 4 := by ring
          _ = w ^ 4 := by rw [hw, one_mul]
        linear_combination hsum + hr17 + hr16 + hr14 + 3 * hw
      have hfinal : ((‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) := by
        rw [hsq, hval]; norm_num
      exact_mod_cast hfinal
