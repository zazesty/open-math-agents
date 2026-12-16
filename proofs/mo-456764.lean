import OMAStatements.S_mo_456764

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · have hb2 : bernoulli 2 = 1 / 6 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
      simp [bernoulli'_two]
    have hd12 : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
      have h3 : (3 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
        have : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ZMod 3) = 0 := by
          push_cast
          have h : ∀ x : ZMod 3, x ^ 2 * (x ^ 2 - 1) = 0 := by decide
          exact h (a : ZMod 3)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
      have h4 : (4 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
        have : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ZMod 4) = 0 := by
          push_cast
          have h : ∀ x : ZMod 4, x ^ 2 * (x ^ 2 - 1) = 0 := by decide
          exact h (a : ZMod 4)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
      omega
    obtain ⟨m, hm⟩ := hd12
    refine ⟨m, ?_⟩
    rw [show 2 * 1 = 2 by rfl, hb2]
    have hmq : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * (m : ℚ) := by exact_mod_cast hm
    push_cast
    linarith
  · have hb4 : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
      simp [bernoulli'_four]
    have hd120 : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
      have h8 : (8 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        have : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ZMod 8) = 0 := by
          push_cast
          have h : ∀ x : ZMod 8, x ^ 3 * (x ^ 4 - 1) = 0 := by decide
          exact h (a : ZMod 8)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp this
      have h3 : (3 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        have : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ZMod 3) = 0 := by
          push_cast
          have h : ∀ x : ZMod 3, x ^ 3 * (x ^ 4 - 1) = 0 := by decide
          exact h (a : ZMod 3)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
      have h5 : (5 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
        have : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ZMod 5) = 0 := by
          push_cast
          have h : ∀ x : ZMod 5, x ^ 3 * (x ^ 4 - 1) = 0 := by decide
          exact h (a : ZMod 5)
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
      omega
    obtain ⟨m, hm⟩ := hd120
    refine ⟨-m, ?_⟩
    rw [show 2 * 2 = 4 by rfl, hb4]
    have hmq : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * (m : ℚ) := by exact_mod_cast hm
    push_cast
    linarith
