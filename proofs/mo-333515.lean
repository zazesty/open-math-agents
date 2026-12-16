import OMAStatements.S_mo_333515

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  have hstep : ∀ y : R, Irreducible y → Irreducible (φ y) := by
    intro y hy
    refine ⟨fun hu => hy.1 ?_, fun a b hab => ?_⟩
    · have := hu.map φ.symm.toMonoidHom
      simpa using this
    · have hy' : y = φ.symm a * φ.symm b := by
        have := congrArg φ.symm hab
        simpa [map_mul] using this
      rcases hy.2 hy' with hu | hu
      · left; simpa using hu.map φ.toMonoidHom
      · right; simpa using hu.map φ.toMonoidHom
  constructor
  · intro hx n
    induction n with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  · intro h
    simpa using h 0
