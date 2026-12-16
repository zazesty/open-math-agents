import OMAStatements.S_mo_408581

open OMA.S_mo_408581

theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  have hall : ∀ k ∈ Finset.Icc 1 7, ∀ x ∈ Finset.Icc 0 8, r k x = D k x := by
    decide +kernel
  intro k x hk1 hk7 hx8
  exact hall k (Finset.mem_Icc.mpr ⟨hk1, hk7⟩) x (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx8⟩)
