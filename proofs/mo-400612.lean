import OMAStatements.S_mo_400612

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn2 hn25 hm1 hdvd
  by_contra hle
  push Not at hle
  have hcheck : ∀ a ∈ Finset.Icc 2 25, ∀ b ∈ Finset.Icc 1 a, ¬ (2 ^ a - 1) ∣ (3 ^ b - 1) := by
    decide
  exact hcheck n (Finset.mem_Icc.mpr ⟨hn2, hn25⟩) m (Finset.mem_Icc.mpr ⟨hm1, hle⟩) hdvd
