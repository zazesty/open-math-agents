import OMAStatements.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi h1 h2
  constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
