import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · intro c r hr ⟨h0, h1⟩
    rw [abs_lt] at h0 h1
    linarith
  · intro r hr
    refine ⟨0, 1, ?_, ?_⟩ <;> simp [hr]
