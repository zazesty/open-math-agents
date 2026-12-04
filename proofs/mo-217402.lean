import OMAStatements.S_mo_217402
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn heq
  have hqn : IsCoprime (q * n) f := hq.mul_left hn
  rw [heq] at hqn
  obtain ⟨a, b, hab⟩ := hqn
  exact isUnit_iff_exists_inv.mpr ⟨a * m + b, by linear_combination hab⟩
