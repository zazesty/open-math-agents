import OMAStatements.S_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    by_cases h1 : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)
    · by_cases hab : a + b = 0
      · have ha : a = 0 := by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have hb : b = 0 := by linarith
        exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, by rw [ha, hb]; ring⟩
      · set t : ℝ := (a * x + b * y) / (a + b)
        have ht0 : 0 ≤ t := by
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact div_nonneg (by nlinarith) (by linarith)
          · exact div_nonneg_of_nonpos (by nlinarith) (by linarith)
        have ht1 : t ≤ 1 := by
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
            rw [div_le_one hpos]; nlinarith
          · have hneg : a + b < 0 := lt_of_le_of_ne (by linarith) hab
            rw [div_le_iff_of_neg hneg]; nlinarith
        refine ⟨t, t, ht0, ht1, ht0, ht1, Or.inl rfl, ?_⟩
        simp only [t]; field_simp [hab]
    · have h2 : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
        push Not at h1
        rcases lt_or_ge 0 a with ha | ha
        · left; exact ⟨ha, h1.1 ha.le⟩
        · right
          have hb : 0 < b := h1.2 ha
          have ha' : a < 0 := lt_of_le_of_ne ha (fun h0 => by linarith [h1.1 (by linarith : 0 ≤ a)])
          exact ⟨ha', hb⟩
      have hne : a - b ≠ 0 := by rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      set t : ℝ := (a * x + b * y - b) / (a - b)
      have ht0 : 0 ≤ t := by
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact div_nonneg (by nlinarith) (by linarith)
        · exact div_nonneg_of_nonpos (by nlinarith) (by linarith)
      have ht1 : t ≤ 1 := by
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [div_le_one (by linarith)]; nlinarith
        · rw [div_le_iff_of_neg (by linarith)]; nlinarith
      refine ⟨t, 1 - t, ht0, ht1, by linarith, by linarith, Or.inr (by ring), ?_⟩
      simp only [t]; field_simp [hne]; ring
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
