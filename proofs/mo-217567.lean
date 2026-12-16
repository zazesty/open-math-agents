import OMAStatements.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h0 h1
  unfold OMA.S_mo_217567.g
  have hx : x ≠ 0 := h0.ne'
  have h1x : 1 - x ≠ 0 := by linarith
  constructor
  · field_simp [hx, h1x]
    ring
  · field_simp [hx, h1x]
    ring
