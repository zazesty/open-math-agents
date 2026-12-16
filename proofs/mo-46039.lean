import OMAStatements.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  unfold OMA.S_mo_46039.onE OMA.S_mo_46039.iMap
  decide +kernel
