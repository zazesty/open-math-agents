import OMAStatements.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
  refine ⟨fun x => by linarith [hf1 x, hg1 x], ?_, fun x y => by linarith [hf3 x y, hg3 x y], ?_⟩
  · intro x
    dsimp only
    constructor
    · intro h
      have hfx : f x = 0 := by linarith [hf1 x, hg1 x]
      exact (hf2 x).mp hfx
    · rintro rfl
      rw [(hf2 0).mpr rfl, (hg2 0).mpr rfl, add_zero]
  · intro x y
    nlinarith [hf1 x, hf1 y, hg1 x, hg1 y, hf4 x y, hg4 x y]
