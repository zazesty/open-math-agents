import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · left; exact h
  · right
    push_neg at h
    obtain ⟨a, b, hab, hnot⟩ := h
    have hex : ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by
      fin_cases a <;> fin_cases b <;> first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨c, hac, hbc⟩ := hex
    exact ⟨a, b, c, hab, hac, hbc, fun ⟨h1, _, _⟩ => hnot h1⟩
