import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [Algebra.trace_self_apply]
  constructor
  · rintro ⟨hx, _⟩
    exact hx
  · rintro rfl
    exact ⟨rfl, zero_pow (by omega)⟩
