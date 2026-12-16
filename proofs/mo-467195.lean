import OMAStatements.S_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hle hgt n
  induction n with
  | zero =>
    have hceil : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp [hu0, hceil]
  | succ k ih =>
    have hk_gt : 0 < u k := by
      rw [ih]
      have h1 : (x - k * c) ≤ (⌈x - k * c⌉ : ℝ) := Int.le_ceil _
      have h2 : (⌈x - k * c⌉ : ℝ) - 1 < x - k * c := by
        have := Int.ceil_lt_add_one (x - k * c)
        linarith
      linarith
    have hk_le : u k ≤ 1 := by
      rw [ih]
      have h1 : (x - k * c) ≤ (⌈x - k * c⌉ : ℝ) := Int.le_ceil _
      linarith
    have hstep : x - ((k + 1 : ℕ) : ℝ) * c = (x - (k : ℝ) * c) - c := by
      push_cast; ring
    by_cases h : u k ≤ c
    · rw [hle k h, hstep]
      have hceil : ⌈x - (k : ℝ) * c - c⌉ = ⌈x - (k : ℝ) * c⌉ - 1 := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ih]
      rw [hceil]
      push_cast
      linarith [ih]
    · push Not at h
      rw [hgt k h, hstep]
      have hceil : ⌈x - (k : ℝ) * c - c⌉ = ⌈x - (k : ℝ) * c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor <;> linarith [ih]
      rw [hceil]
      linarith [ih]
