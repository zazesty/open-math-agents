import OMAStatements.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  dsimp only
  have hsq : Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = 1 - 4 * p * q * s ^ 2 :=
    Real.sq_sqrt hdisc
  have hnn : 0 ≤ Real.sqrt (1 - 4 * p * q * s ^ 2) := Real.sqrt_nonneg _
  have hq0 : q ≠ 0 := by intro h; simp [h] at hqs
  have hs0 : s ≠ 0 := by intro h; simp [h] at hqs
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hq0, hs0]
    nlinarith [hsq]
  · field_simp [hq0, hs0]
    nlinarith [hsq]
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
