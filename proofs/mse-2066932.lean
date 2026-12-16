import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hs11' : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 := Real.sq_sqrt (Real.sqrt_nonneg 11)
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : 1 + Real.sqrt 2 ≠ 0 := by linarith
    field_simp [h1]
    ring_nf
    have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hs2]
    have h6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith [hs2, h4]
    have h8 : Real.sqrt 2 ^ 8 = 16 := by nlinarith [hs2, h6]
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [hs2]
    have h5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by nlinarith [hs2, h3]
    have h7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by nlinarith [hs2, h5]
    linarith
  · have hne : Real.sqrt 2 ≠ 0 := hs2pos.ne'
    field_simp [hne]
    nlinarith [hs2]
  · ring_nf; rw [hs3]; norm_num
  · ring_nf; rw [hs7]; norm_num
  · have h4 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      calc Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 := by ring
        _ = Real.sqrt 11 ^ 2 := by rw [hs11']
        _ = 11 := hs11
    ring_nf; rw [h4]; norm_num
