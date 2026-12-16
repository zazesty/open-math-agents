import OMAStatements.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  set r1 : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 3) / 2)
  set r2 : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 3) / 2)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one h3pos]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1sq : r1 ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := Real.sq_sqrt (by positivity)
  have hr2sq : r2 ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := Real.sq_sqrt (by linarith)
  have hprod : r1 ^ 2 * r2 ^ 2 = 1 / 6 := by
    rw [hr1sq, hr2sq]
    have h3ne : Real.sqrt 3 ≠ 0 := h3pos.ne'
    field_simp [h3ne]
    nlinarith [h3sq]
  refine ⟨(r1 : ℂ), (r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2), ?_, ?_, ?_, ?_⟩
  · simp only [Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_div]
    have hI : Complex.normSq (1 + Complex.I) = 2 := by
      simp [Complex.normSq_apply]; norm_num
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq]; exact h2sq
    rw [hI, h2ne]
    have : r1 * r1 = r1 ^ 2 := (sq r1).symm
    have : r2 * r2 = r2 ^ 2 := (sq r2).symm
    nlinarith [hr1sq, hr2sq]
  · have heq : star (r1 : ℂ) * ((r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2)) +
        star ((r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2)) * (r1 : ℂ) =
        ((r1 * r2 * Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_mul, map_div₀, map_add, map_one, Complex.conj_I,
        Complex.conj_ofReal]
      have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      push_cast
      field_simp [h2ne]
      ring_nf
      rw [h2sq]
    rw [heq, Complex.normSq_ofReal]
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hprod, h2sq]
  · have heq : star (r1 : ℂ) * (r1 : ℂ) -
        star ((r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2)) * ((r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2)) =
        ((r1 ^ 2 - r2 ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_mul, map_div₀, map_add, map_one, Complex.conj_I,
        Complex.conj_ofReal]
      have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      push_cast
      field_simp [h2ne]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf
      rw [hI, h2sq]
      ring
    rw [heq, Complex.normSq_ofReal, hr1sq, hr2sq]
    have h3ne : Real.sqrt 3 ≠ 0 := h3pos.ne'
    field_simp [h3ne]
    nlinarith [h3sq]
  · have heq : star (r1 : ℂ) * ((r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2)) -
        star ((r2 : ℂ) * ((1 + Complex.I) / Real.sqrt 2)) * (r1 : ℂ) =
        ((r1 * r2 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.star_def, map_mul, map_div₀, map_add, map_one, Complex.conj_I,
        Complex.conj_ofReal]
      have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      push_cast
      field_simp [h2ne]
      ring_nf
      rw [h2sq]
    rw [heq, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hprod, h2sq]
