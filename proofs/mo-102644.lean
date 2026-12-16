import OMAStatements.S_mo_102644

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨fun x => by simp [OMA.S_mo_102644.reflectZero],
          fun x => by simp [OMA.S_mo_102644.reflectOne],
          fun x => by simp [OMA.S_mo_102644.reflectZero, OMA.S_mo_102644.reflectOne]; ring, ?_⟩
  intro x
  set k : ℤ := ⌊x / 2⌋
  have hk1 : (k : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
  have hk2 : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
  have hex : ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ OMA.S_mo_102644.orbit x y := by
    by_cases h : x - 2 * (k : ℝ) ≤ 1
    · exact ⟨x - 2 * k, ⟨by linarith, h⟩, k, Or.inl (by ring)⟩
    · refine ⟨2 * ((k : ℝ) + 1) - x, ⟨by linarith, by linarith⟩, k + 1, Or.inr ?_⟩
      push_cast; ring
  obtain ⟨y, ⟨hy0, hy1⟩, horb⟩ := hex
  refine ⟨y, ⟨⟨hy0, hy1⟩, horb⟩, ?_⟩
  rintro y' ⟨⟨hy0', hy1'⟩, horb'⟩
  rcases horb with ⟨k1, h1 | h1⟩ <;> rcases horb' with ⟨k2, h2 | h2⟩
  · have hm : (y' - y) = 2 * ((k1 - k2 : ℤ) : ℝ) := by push_cast; linarith
    have hm0 : k1 - k2 = 0 := by
      have hlt : ((k1 - k2 : ℤ) : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < ((k1 - k2 : ℤ) : ℝ) := by linarith
      have h1' : k1 - k2 < 1 := by exact_mod_cast hlt
      have h2' : -1 < k1 - k2 := by exact_mod_cast hgt
      omega
    rw [hm0] at hm; simp at hm; linarith
  · have hm : (y' + y) = 2 * ((k2 - k1 : ℤ) : ℝ) := by push_cast; linarith
    have hmle : k2 - k1 ≤ 1 := by
      have : ((k2 - k1 : ℤ) : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    have hmge : 0 ≤ k2 - k1 := by
      have : (0 : ℝ) ≤ ((k2 - k1 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hcases : k2 - k1 = 0 ∨ k2 - k1 = 1 := by omega
    rcases hcases with h0 | h1'
    · rw [h0] at hm; simp at hm; linarith
    · rw [h1'] at hm; simp at hm; linarith
  · have hm : (y' + y) = 2 * ((k1 - k2 : ℤ) : ℝ) := by push_cast; linarith
    have hmle : k1 - k2 ≤ 1 := by
      have : ((k1 - k2 : ℤ) : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    have hmge : 0 ≤ k1 - k2 := by
      have : (0 : ℝ) ≤ ((k1 - k2 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hcases : k1 - k2 = 0 ∨ k1 - k2 = 1 := by omega
    rcases hcases with h0 | h1'
    · rw [h0] at hm; simp at hm; linarith
    · rw [h1'] at hm; simp at hm; linarith
  · have hm : (y' - y) = 2 * ((k2 - k1 : ℤ) : ℝ) := by push_cast; linarith
    have hm0 : k2 - k1 = 0 := by
      have hlt : ((k2 - k1 : ℤ) : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < ((k2 - k1 : ℤ) : ℝ) := by linarith
      have h1' : k2 - k1 < 1 := by exact_mod_cast hlt
      have h2' : -1 < k2 - k1 := by exact_mod_cast hgt
      omega
    rw [hm0] at hm; simp at hm; linarith
