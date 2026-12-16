import OMAStatements.S_mo_188699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨g₁, hg₁⟩ := hf (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨g₂, hg₂⟩ := hf (Equiv.swap (1 : Fin 3) 2)
  have hcomm : f (g₁ * g₂) = f (g₂ * g₁) := by rw [mul_comm]
  rw [map_mul, map_mul, hg₁, hg₂] at hcomm
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  exact hne hcomm
