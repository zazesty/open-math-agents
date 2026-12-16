import OMAStatements.S_mo_380192

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hm]
  push_cast
  field_simp [hj0]
