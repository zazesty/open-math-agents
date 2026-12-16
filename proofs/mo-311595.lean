import OMAStatements.S_mo_311595

open OMA.S_mo_311595

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < 2 * (Real.sqrt 3 + 2) := by linarith
  have hx11_pos : 0 < -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) := by
    rw [neg_pos]; exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hx11_le : -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) ≤ 1 / 2 := by
    rw [← neg_div, div_le_iff₀ hden_pos]; linarith
  have htrA : A.trace = -1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, A]
  have hchar : A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    rw [Matrix.charpoly_fin_two, htrA]
    have hdet : A.det = 1 / 4 := by
      rw [Matrix.det_fin_two]
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hsq3]
    rw [hdet]
    have h14 : Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 2) ^ 2 := by
      rw [← map_pow]; norm_num
    have h12 : Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← map_mul]; norm_num
    simp only [map_neg, map_one]
    linear_combination h14 - Polynomial.X * h12
  have hX_psd : X.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hLyap_psd : (-(A * X + X * A.transpose)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · have hXh : X.IsHermitian := hX_psd.isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXh.eq,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, add_comm]
    · simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, A, X, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      have hsimp :
          v 0 * (-((-1 * (1 / 2) + (Real.sqrt 3 + 2) / 2 * 0) + (1 / 2 * -1 + 0 * ((Real.sqrt 3 + 2) / 2))) * v 0 +
            -((-1 * 0 + (Real.sqrt 3 + 2) / 2 * -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))) +
              (1 / 2 * ((Real.sqrt 3 - 2) / 2) + 0 * 0)) * v 1) +
          v 1 * (-(((Real.sqrt 3 - 2) / 2 * (1 / 2) + 0 * 0) +
              (0 * -1 + -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) * ((Real.sqrt 3 + 2) / 2))) * v 0 +
            -(((Real.sqrt 3 - 2) / 2 * 0 + 0 * -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2)))) +
              (0 * ((Real.sqrt 3 - 2) / 2) + -((Real.sqrt 3 - 2) / (2 * (Real.sqrt 3 + 2))) * 0)) * v 1) =
          (v 0) ^ 2 := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [hsimp]
      exact sq_nonneg (v 0)
  have hI_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    · simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, X, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, star_trivial, Fin.reduceEq, ↓reduceIte]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have htrAX : (A * X).trace = -1 / 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, A, X,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact ⟨htrA, hchar, hX_psd, hLyap_psd, hI_psd, htrAX⟩
