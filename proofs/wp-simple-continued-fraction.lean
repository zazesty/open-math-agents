import OMAStatements.S_wp_simple_continued_fraction

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  have hind : ∀ n : ℕ,
      let p := (OMA.S_wp_simple_continued_fraction.pair n).1
      let q := (OMA.S_wp_simple_continued_fraction.pair n).2
      0 < p ∧ 0 < q ∧
      OMA.S_wp_simple_continued_fraction.convergent n = (p : ℝ) / (q : ℝ) ∧
      p ^ 2 - 2 * q ^ 2 = (-1 : ℤ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp [OMA.S_wp_simple_continued_fraction.pair, OMA.S_wp_simple_continued_fraction.convergent]
    | succ k ih =>
      dsimp only at ih ⊢
      rcases ih with ⟨hp, hq, hconv, hpell⟩
      set p := (OMA.S_wp_simple_continued_fraction.pair k).1
      set q := (OMA.S_wp_simple_continued_fraction.pair k).2
      simp only [OMA.S_wp_simple_continued_fraction.pair, OMA.S_wp_simple_continued_fraction.convergent]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · change 1 + 1 / (OMA.S_wp_simple_continued_fraction.convergent k + 1) =
            ((p + 2 * q : ℤ) : ℝ) / ((p + q : ℤ) : ℝ)
        rw [hconv]
        have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hq0 : (q : ℝ) ≠ 0 := hq_r.ne'
        have hpq0 : (p : ℝ) + (q : ℝ) ≠ 0 := by linarith
        have hden : (p : ℝ) / (q : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hq0, hpq0, hden]
        ring
      · rw [pow_succ]
        linear_combination -hpell
  intro n
  dsimp only
  obtain ⟨hp, hq, hconv, hpell⟩ := hind n
  refine ⟨hp, hq, hconv, hpell, ?_⟩
  set p := (OMA.S_wp_simple_continued_fraction.pair n).1
  set q := (OMA.S_wp_simple_continued_fraction.pair n).2
  rw [hconv]
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpq_pos : 0 < (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by positivity
  have hdiff : (p : ℝ) / (q : ℝ) - Real.sqrt 2 =
      ((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2) / ((q : ℝ) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2)) := by
    field_simp [hq_r.ne', hpq_pos.ne']
    nlinarith [hs2]
  have hpell_r : |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| = 1 := by
    have h1 : (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by exact_mod_cast hpell
    rw [h1, abs_pow, abs_neg, abs_one, one_pow]
  rw [hdiff, abs_div, hpell_r, abs_of_pos (mul_pos hq_r hpq_pos)]
  have hden_lt : (q : ℝ) ^ 2 < (q : ℝ) * ((p : ℝ) + (q : ℝ) * Real.sqrt 2) := by
    nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hden_lt
