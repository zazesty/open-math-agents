import OMAStatements.S_mo_400809

open Set

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  have hdiff : OMA.S_mo_400809.A \ OMA.S_mo_400809.B t = Ioc t 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_400809.A, OMA.S_mo_400809.B, mem_diff, mem_prod, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, hy⟩, hnot⟩
      refine ⟨⟨?_, hx1⟩, hy⟩
      by_contra hle
      push Not at hle
      exact hnot ⟨⟨hx0, hle⟩, hy⟩
    · rintro ⟨⟨hxt, hx1⟩, hy⟩
      exact ⟨⟨⟨by linarith, hx1⟩, hy⟩, fun h => by linarith [h.1.2]⟩
  have hcl : closure (Ioc t 1 ×ˢ Icc (0 : ℝ) 1) = Icc t 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioc (ne_of_lt h₁), closure_Icc]
  have hint : interior (Ioc t 1 ×ˢ Icc (0 : ℝ) 1) = Ioo t 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [interior_prod_eq, interior_Ioc, interior_Icc]
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨le_rfl, le_of_lt h₁⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    rintro ⟨⟨h, _⟩, _⟩; linarith
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    rintro ⟨⟨_, h⟩, _⟩; linarith
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨le_rfl, le_of_lt h₁⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rintro ⟨⟨h, _⟩, _⟩; linarith
  · rw [hdiff, frontier, hcl, hint]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rintro ⟨⟨_, h⟩, _⟩; linarith
  · simp only [OMA.S_mo_400809.B, mem_prod, mem_Icc, not_and]
    intro h
    linarith [h.2]
