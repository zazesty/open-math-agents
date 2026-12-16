import OMAStatements.S_mo_220040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have h1 : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h1
  simp only [Module.finrank_pi, Fintype.card_fin] at h1
  omega
