import OMAStatements.S_mo_90824

open OMA.S_mo_90824

theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  unfold Phi4
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨![(0, 0), (1, 0), (1, 1), (0, 1)], ?_, ?_⟩
    · simp [IsConvexQuad, cross]
    · simp only [maxTri, triArea, area4, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · rintro r ⟨p, hp, rfl⟩
    obtain ⟨h012, h123, h230, h301⟩ := hp
    have hsum : area4 p = (cross (p 0) (p 1) (p 2) + cross (p 2) (p 3) (p 0)) / 2 := by
      unfold area4 cross
      ring
    have hcyc : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by
      unfold cross
      ring
    have harea_pos : 0 < area4 p := by linarith
    have ht1 : triArea (p 0) (p 1) (p 2) = cross (p 0) (p 1) (p 2) / 2 := by
      unfold triArea
      rw [abs_of_pos h012]
    have ht2 : triArea (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) / 2 := by
      unfold triArea
      rw [hcyc, abs_of_pos h230]
    have hle1 : triArea (p 0) (p 1) (p 2) ≤ maxTri p :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hle2 : triArea (p 0) (p 2) (p 3) ≤ maxTri p :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2max : area4 p ≤ 2 * maxTri p := by linarith
    rw [le_div_iff₀ harea_pos]
    linarith
