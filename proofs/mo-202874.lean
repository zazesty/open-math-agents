import OMAStatements.S_mo_202874

open OMA.S_mo_202874

private lemma norm_diag_unitary {N : ℕ} (a : Fin N → ℂ)
    (ha : Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ‖a i‖ = 1 := by
  have h1 : star (Matrix.diagonal a) * Matrix.diagonal a = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp ha)
  have hii := congr_fun (congr_fun h1 i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply_eq] at hii
  rw [Finset.sum_eq_single i] at hii
  · simp only [↓reduceIte, Complex.star_def] at hii
    have hmul : (starRingEnd ℂ) (a i) * a i = (‖a i‖ ^ 2 : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hmul] at hii
    have hsq : ‖a i‖ ^ 2 = 1 := by exact_mod_cast hii
    nlinarith [norm_nonneg (a i)]
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hU) hb, ?_⟩
  intro i j
  have hentry : (Matrix.diagonal a * U * Matrix.diagonal b) i j = a i * U i j * b j := by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  rw [hentry, norm_mul, norm_mul, norm_diag_unitary a ha i, norm_diag_unitary b hb j,
    one_mul, mul_one]
