import OMAStatements.S_mo_333475
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  have hb : b = 0 := by
    by_contra hbne
    have hbr : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hbne
    have hsq : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
      push_cast
      field_simp [hbr]
      linarith
    exact irrational_sqrt_two ⟨-a / b, hsq.symm⟩
  subst hb
  simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
  exact ⟨h, rfl⟩
