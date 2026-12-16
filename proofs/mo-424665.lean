import OMAStatements.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  refine ⟨id, ?_, by decide⟩
  intro x
  simp only [id_eq]
  ring
