import OMAStatements.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · simp [Nat.card_Icc]
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    refine ⟨by omega, by omega, ?_⟩
    nlinarith
