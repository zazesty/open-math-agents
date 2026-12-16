import OMAStatements.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  unfold OMA.S_mo_280908.cr
  have h1 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h2 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h3 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  field_simp [h1, h2, h3, h4]
