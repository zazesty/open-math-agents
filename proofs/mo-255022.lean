import OMAStatements.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  unfold OMA.S_mo_255022.S
  constructor
  · have h2' : p + q * y * x - x ≠ 0 := by
      convert h2 using 1; ring
    field_simp [h1, h2']
  · ring
