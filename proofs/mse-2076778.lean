import OMAStatements.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  set rmod : ℤ := (x - 2 * y) % 5
  have hrmod : 0 ≤ rmod ∧ rmod < 5 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have huniq : ∀ r1 r2 : Fin 5, ∀ i1 j1 i2 j2 : ℤ,
      OMA.S_mse_2076778.place r1 i1 j1 = OMA.S_mse_2076778.place r2 i2 j2 →
      r1 = r2 ∧ i1 = i2 ∧ j1 = j2 := by
    intro r1 r2 i1 j1 i2 j2 h
    simp only [OMA.S_mse_2076778.place, Prod.mk.injEq] at h
    fin_cases r1 <;> fin_cases r2 <;> simp [OMA.S_mse_2076778.cell] at h ⊢ <;> omega
  have hex : ∃ z : Fin 5 × ℤ × ℤ, OMA.S_mse_2076778.place z.1 z.2.1 z.2.2 = (x, y) := by
    have hcases : rmod = 0 ∨ rmod = 1 ∨ rmod = 2 ∨ rmod = 3 ∨ rmod = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · refine ⟨(0, (2 * x + y) / 5, (2 * y - x) / 5), ?_⟩
      simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell]; omega
    · refine ⟨(1, (2 * (x - 1) + y) / 5, (2 * y - (x - 1)) / 5), ?_⟩
      simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell]; omega
    · refine ⟨(2, (2 * (x - 2) + y) / 5, (2 * y - (x - 2)) / 5), ?_⟩
      simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell]; omega
    · refine ⟨(3, (2 * x + (y - 1)) / 5, (2 * (y - 1) - x) / 5), ?_⟩
      simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell]; omega
    · refine ⟨(4, (2 * (x - 1) + (y - 1)) / 5, (2 * (y - 1) - (x - 1)) / 5), ?_⟩
      simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell]; omega
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, hz, ?_⟩
  rintro ⟨r', i', j'⟩ h'
  have ⟨hr, hi, hj⟩ := huniq r' z.1 i' j' z.2.1 z.2.2 (h'.trans hz.symm)
  rcases z with ⟨r, i, j⟩
  simp_all
