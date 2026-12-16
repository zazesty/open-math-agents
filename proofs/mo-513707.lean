import OMAStatements.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h1 h2 h6 h7
  have hba : b = a := by
    have := congrArg (· + a) h1
    simpa [add_comm, add_left_comm, add_assoc] using this
  subst b
  have hca : c = a := by
    have : a - (2 : ℤ) • a + c = c - a := by module
    rw [this] at h7
    exact sub_eq_zero.mp h7
  subst c
  have ha0 : a = 0 := by
    have : (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a = a := by module
    rw [this] at h6
    exact h6
  subst a
  have hd0 : d = 0 := by simpa using h2
  exact ⟨rfl, rfl, rfl, hd0⟩
