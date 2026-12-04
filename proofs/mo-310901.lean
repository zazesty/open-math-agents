import OMAStatements.S_mo_310901
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
    rw [Int.card_Icc]
    omega
  · intro z
    simp only [Finset.mem_Icc, abs_le]
    omega
