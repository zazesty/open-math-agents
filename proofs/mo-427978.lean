import OMAStatements.S_mo_427978
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open Set

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hex : ∀ i : Fin k, ∃ x ∈ Icc (0 : ℝ) 1, f x = c i := fun i =>
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha_mem ha_eq using hex
  refine ⟨a, fun i => ⟨ha_mem i, ha_eq i⟩, ?_⟩
  intro i j hij
  by_contra hle
  push_neg at hle
  have h1 : f (a j) ≤ f (a i) := hm (ha_mem j) (ha_mem i) hle
  rw [ha_eq j, ha_eq i] at h1
  exact not_lt_of_ge h1 (hc hij)
