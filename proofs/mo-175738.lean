import OMAStatements.S_mo_175738
import Mathlib

private lemma aux : ∀ a : ZMod 4, ∀ b : ZMod 2,
    (a, b) + (a, b) ≠ (0, 0) → (a, b) + (a, b) = ((1, 0) : ZMod 4 × ZMod 2) + (1, 0) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hne : f (2, 0) ≠ (0, 0) := by
    intro h
    have h0 : f (2, 0) = f (0, 0) := h.trans (map_zero f).symm
    have h1 := f.injective h0
    revert h1
    decide
  have h2 : (2, 0) = ((1, 0) : ZMod 4 × ZMod 2) + (1, 0) := by decide
  rw [h2, map_add] at hne ⊢
  rcases h : f (1, 0) with ⟨a, b⟩
  rw [h] at hne
  exact aux a b hne
