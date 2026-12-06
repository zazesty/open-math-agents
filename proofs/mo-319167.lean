import OMAStatements.S_mo_319167

open OMA.S_mo_319167

private lemma rpow_half_of_neg {x : ℝ} (hx : x < 0) : x ^ ((1 : ℝ) / 2) = 0 := by
  rw [Real.rpow_def_of_neg hx]
  have hcos : Real.cos ((1 : ℝ) / 2 * Real.pi) = 0 := by
    rw [show (1 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [hcos, mul_zero]

private lemma mem_A0_of_rat (q : ℚ) : (q : ℝ) ∈ A 0 := ⟨q, rfl⟩

private lemma neg_mem_A1 {x : ℝ} (hx : x < 0) : x ∈ A 1 := by
  refine ⟨1, ![1], ![((1 : ℝ) / 2)], le_rfl, fun i j _ => Subsingleton.elim i j, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    have : ((1 : ℝ) / 2) = ((1 / 2 : ℚ) : ℝ) := by norm_num
    rw [this]; exact mem_A0_of_rat (1 / 2)
  · intro i; fin_cases i
    exact ⟨by simpa using mem_A0_of_rat 1, one_ne_zero⟩
  · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; exact rpow_half_of_neg hx

private lemma zero_mem_A1 : (0 : ℝ) ∈ A 1 := by
  refine ⟨1, ![1], ![1], le_rfl, fun i j _ => Subsingleton.elim i j, ?_, ?_, ?_⟩
  · intro i; fin_cases i; simpa using mem_A0_of_rat 1
  · intro i; fin_cases i; exact ⟨by simpa using mem_A0_of_rat 1, one_ne_zero⟩
  · simp

private lemma one_mem_A1 : (1 : ℝ) ∈ A 1 := by
  refine ⟨2, ![1, -1], ![0, 1], by omega, ?_, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i; fin_cases i
    · simpa using mem_A0_of_rat 0
    · simpa using mem_A0_of_rat 1
  · intro i; fin_cases i
    · exact ⟨by simpa using mem_A0_of_rat 1, one_ne_zero⟩
    · exact ⟨by simpa using mem_A0_of_rat (-1), by norm_num⟩
  · simp [Fin.sum_univ_two]

private lemma half_mem_A1 : ((1 : ℝ) / 2) ∈ A 1 := by
  refine ⟨2, ![1, -2], ![0, 1], by omega, ?_, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i; fin_cases i
    · simpa using mem_A0_of_rat 0
    · simpa using mem_A0_of_rat 1
  · intro i; fin_cases i
    · exact ⟨by simpa using mem_A0_of_rat 1, one_ne_zero⟩
    · exact ⟨by simpa using mem_A0_of_rat (-2), by norm_num⟩
  · simp [Fin.sum_univ_two]

private lemma all_mem_A2 (x : ℝ) : x ∈ A 2 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ⟨1, ![1], ![((1 : ℝ) / 2)], le_rfl, fun i j _ => Subsingleton.elim i j, ?_, ?_, ?_⟩
    · intro i; fin_cases i; exact half_mem_A1
    · intro i; fin_cases i; exact ⟨one_mem_A1, one_ne_zero⟩
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; exact rpow_half_of_neg hx
  · refine ⟨1, ![1], ![1], le_rfl, fun i j _ => Subsingleton.elim i j, ?_, ?_, ?_⟩
    · intro i; fin_cases i; exact one_mem_A1
    · intro i; fin_cases i; exact ⟨one_mem_A1, one_ne_zero⟩
    · simp
  · refine ⟨2, ![-x, 1], ![0, 1], by omega, ?_, ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
    · intro i; fin_cases i
      · exact zero_mem_A1
      · exact one_mem_A1
    · intro i; fin_cases i
      · exact ⟨by simpa using neg_mem_A1 (by linarith : -x < 0), by simp; linarith⟩
      · exact ⟨one_mem_A1, one_ne_zero⟩
    · simp [Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319167.main) := by
  intro h
  have h2 := h 2
  have huniv : A 2 = Set.univ := Set.eq_univ_of_forall all_mem_A2
  rw [huniv] at h2
  exact h2.2 (Set.subset_univ _)
