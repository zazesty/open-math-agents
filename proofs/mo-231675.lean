import OMAStatements.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  constructor
  · intro x
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_iff₀ hdpos]
    constructor
    · intro h
      have h' : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h'
    · intro h
      have h' : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
  · simp [Nat.card_Icc]
