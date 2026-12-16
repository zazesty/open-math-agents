import OMAStatements.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hemp : S = ∅
    · subst hemp
      exact ⟨0, 0, Set.empty_subset _⟩
    · obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      set X : Set ℝ := Prod.fst '' S
      set Y : Set ℝ := Prod.snd '' S
      have hXne : X.Nonempty := ⟨x0.1, x0, hx0, rfl⟩
      have hYne : Y.Nonempty := ⟨x0.2, x0, hx0, rfl⟩
      have hXbd : BddBelow X := by
        refine ⟨x0.1 - 1, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have h := hS p hp x0 hx0
        unfold OMA.S_mo_31315.sqDist at h
        nlinarith [sq_nonneg (p.2 - x0.2)]
      have hYbd : BddBelow Y := by
        refine ⟨x0.2 - 1, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have h := hS p hp x0 hx0
        unfold OMA.S_mo_31315.sqDist at h
        nlinarith [sq_nonneg (p.1 - x0.1)]
      refine ⟨sInf X, sInf Y, ?_⟩
      intro p hp
      refine ⟨csInf_le hXbd ⟨p, hp, rfl⟩, ?_, csInf_le hYbd ⟨p, hp, rfl⟩, ?_⟩
      · have hle : p.1 - 1 ≤ sInf X := by
          refine le_csInf hXne ?_
          rintro _ ⟨q, hq, rfl⟩
          have h := hS p hp q hq
          unfold OMA.S_mo_31315.sqDist at h
          nlinarith [sq_nonneg (p.2 - q.2)]
        linarith
      · have hle : p.2 - 1 ≤ sInf Y := by
          refine le_csInf hYne ?_
          rintro _ ⟨q, hq, rfl⟩
          have h := hS p hp q hq
          unfold OMA.S_mo_31315.sqDist at h
          nlinarith [sq_nonneg (p.1 - q.1)]
        linarith
  · intro a b x hx y hy
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    unfold OMA.S_mo_31315.sqDist
    nlinarith
