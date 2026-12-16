import OMAStatements.S_mo_412023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  constructor
  · intro hx
    have h1 : derivedSeries G 1 = ⊥ := by
      rw [eq_bot_iff, derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
      intro a _ b _
      simp [commutatorElement_def, mul_comm]
    have hle : derivedSeries G k ≤ derivedSeries G 1 := derivedSeries_antitone G hk
    have hxbot : x ∈ (⊥ : Subgroup G) := h1 ▸ hle hx
    exact Subgroup.mem_bot.mp hxbot
  · rintro rfl
    exact Subgroup.one_mem _
