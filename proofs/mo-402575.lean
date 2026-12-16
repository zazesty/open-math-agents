import OMAStatements.S_mo_402575

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  dsimp only
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1pr : 1 + r ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [h1r2] <;> ring
  · simp [Fin.sum_univ_two]
    field_simp [h1r2, h1pr]
    ring
  · have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) =
        2 / (1 + r) := by
      simp [Fin.sum_univ_two]
      field_simp [h1r2, h1pr]
      ring
    rw [hsum]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + r)]
    linarith
