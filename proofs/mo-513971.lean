import OMAStatements.S_mo_513971

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  constructor
  · decide +kernel
  · refine ⟨![![true, false, true], ![true, true, false], ![false, true, false]], ?_⟩
    intro t h1 h3
    interval_cases t <;> decide +kernel
