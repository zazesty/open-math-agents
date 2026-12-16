import OMAStatements.S_mo_124111

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hmon hdeg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · have hp : ∀ x : ℝ, p.eval x = x + p.coeff 0 := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
      have h1 : p.coeff 1 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rw [h1]; ring
    by_cases h1 : (1 : ℝ) ≤ |p.eval 1|
    · exact ⟨1, by norm_num, by simpa using h1⟩
    · refine ⟨-1, by norm_num, ?_⟩
      have hdiff : p.eval 1 - p.eval (-1) = 2 := by rw [hp 1, hp (-1)]; ring
      have htri : 2 ≤ |p.eval 1| + |p.eval (-1)| := by
        have := abs_sub (p.eval 1) (p.eval (-1))
        rw [hdiff] at this
        norm_num at this
        linarith
      norm_num at h1 ⊢
      linarith
  · have hp : ∀ x : ℝ, p.eval x = x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h2 : p.coeff 2 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rw [h2]; ring
    by_contra h
    push Not at h
    have h1 := h 1 (by norm_num)
    have hm1 := h (-1) (by norm_num)
    have h0 := h 0 (by norm_num)
    norm_num at h1 hm1 h0
    have hcomb : p.eval 1 + p.eval (-1) - 2 * p.eval 0 = 2 := by
      rw [hp 1, hp (-1), hp 0]; ring
    rw [abs_lt] at h1 hm1 h0
    linarith
  · have hp : ∀ x : ℝ, p.eval x = x ^ 3 + p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h3 : p.coeff 3 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rw [h3]; ring
    by_contra h
    push Not at h
    have h1 := h 1 (by norm_num)
    have hm1 := h (-1) (by norm_num)
    have hhalf := h (1 / 2) (by norm_num)
    have hmhalf := h (-1 / 2) (by norm_num)
    norm_num at h1 hm1 hhalf hmhalf
    have hcomb : p.eval 1 - 2 * p.eval (1 / 2) + 2 * p.eval (-1 / 2) - p.eval (-1) = 3 / 2 := by
      rw [hp 1, hp (-1), hp (1 / 2), hp (-1 / 2)]; ring
    rw [abs_lt] at h1 hm1 hhalf hmhalf
    linarith
