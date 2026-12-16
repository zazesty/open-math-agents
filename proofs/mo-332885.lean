import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    simp [Zsqrtd.norm]
  · rintro ⟨a, b⟩ h
    have heq : a * a - 3 * b * b = -1 := by
      simpa [Zsqrtd.norm] using h
    have hcast : ((a * a - 3 * b * b : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) :=
      congrArg (Int.cast : ℤ → ZMod 3) heq
    push_cast at hcast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_mul, sub_zero] at hcast
    have hno : ∀ x : ZMod 3, x * x ≠ -1 := by decide
    exact hno (a : ZMod 3) hcast
