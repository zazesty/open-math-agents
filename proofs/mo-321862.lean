import OMAStatements.S_mo_321862

open OMA.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · decide +kernel
  · have hinj : ∀ a ∈ Finset.Icc 1 40, ∀ b ∈ Finset.Icc 1 40,
        a ^ 2 - a + 41 = b ^ 2 - b + 41 → a = b := by
      decide +kernel
    intro a ha b hb hab
    exact hinj a (Finset.mem_Icc.mpr ha) b (Finset.mem_Icc.mpr hb) hab
