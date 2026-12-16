import OMAStatements.S_mo_106892

theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor
  · intro hbc
    exact ⟨by linarith, by linarith, hbc, by linarith⟩
  · rintro ⟨_, _, hbc, _⟩
    exact hbc
