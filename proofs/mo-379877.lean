import OMAStatements.S_mo_379877

theorem OMA.solution : type_of% @OMA.S_mo_379877.main := by
  intro p q hp hq
  refine ⟨-(p : ℤ), (q : ℤ), ?_, ?_, ?_, ?_⟩
  · right; exact ⟨p, hp, Or.inr rfl⟩
  · right; exact ⟨q, hq, Or.inl rfl⟩
  · exact Nat.cast_ne_zero.mpr hq.ne_zero
  · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    push_cast
    field_simp [hq0]
    ring
