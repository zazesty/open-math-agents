import OMAStatements.S_mo_389219

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (p.2, 5 * (p.2 ^ 2 - 1 - p.1))
  have hleft : Function.LeftInverse G OMA.S_mo_389219.F := by
    rintro ⟨z, w⟩
    simp only [G, OMA.S_mo_389219.F, Prod.mk.injEq]
    constructor
    · trivial
    · ring
  have hright : Function.RightInverse G OMA.S_mo_389219.F := by
    rintro ⟨u, v⟩
    simp only [G, OMA.S_mo_389219.F, Prod.mk.injEq]
    constructor
    · ring
    · trivial
  have hbij : Function.Bijective OMA.S_mo_389219.F :=
    ⟨hleft.injective, hright.surjective⟩
  intro n
  have hbij_n : Function.Bijective (OMA.S_mo_389219.F^[n]) := hbij.iterate n
  obtain ⟨p, hp⟩ := hbij_n.2 (0, 0)
  exact ⟨p, hp, fun q hq => hbij_n.1 (hq.trans hp.symm)⟩
