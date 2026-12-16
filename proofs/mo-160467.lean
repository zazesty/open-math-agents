import OMAStatements.S_mo_160467

open OMA.S_mo_160467

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have hid : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  set a : ℂ := α ^ i - 1
  set b : ℂ := β ^ i - 1
  set c : ℂ := α ^ j - 1
  set d : ℂ := β ^ j - 1
  have hiff : ∀ c₁ c₂ : ℂ,
      (c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) ↔
      (c₁ * a + c₂ * b = 0 ∧ c₁ * c + c₂ * d = 0) := by
    intro c₁ c₂
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by dsimp [a, b]; linear_combination h1, by dsimp [c, d]; linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by dsimp [a, b] at h1; linear_combination h1, by dsimp [c, d] at h2; linear_combination h2⟩
  constructor
  · intro hdet
    by_cases h1 : a = 0 ∧ b = 0
    · by_cases h2 : c = 0 ∧ d = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, (hiff 1 0).mpr ⟨by simp [h1.1, h1.2], by simp [h2.1, h2.2]⟩⟩
      · refine ⟨d, -c, ?_, (hiff d (-c)).mpr ⟨by simp [h1.1, h1.2], by ring⟩⟩
        push Not at h2
        by_cases hc : c = 0
        · exact Or.inl (h2 hc)
        · exact Or.inr (neg_ne_zero.mpr hc)
    · refine ⟨b, -a, ?_, (hiff b (-a)).mpr ⟨by ring, by linear_combination -hdet⟩⟩
      push Not at h1
      by_cases ha : a = 0
      · exact Or.inl (h1 ha)
      · exact Or.inr (neg_ne_zero.mpr ha)
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    obtain ⟨e1, e2⟩ := (hiff c₁ c₂).mp ⟨h1, h2⟩
    rcases hne with hc1 | hc2
    · have hmul : c₁ * (a * d - b * c) = 0 := by linear_combination d * e1 - b * e2
      exact (mul_eq_zero.mp hmul).resolve_left hc1
    · have hmul : c₂ * (a * d - b * c) = 0 := by linear_combination a * e2 - c * e1
      exact (mul_eq_zero.mp hmul).resolve_left hc2
