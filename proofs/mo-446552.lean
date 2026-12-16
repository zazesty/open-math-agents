import OMAStatements.S_mo_446552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∀ y : Set.Icc (0 : ℝ) 1, (y : ℝ) - (n : ℝ) * |x - (y : ℝ)| ≤ x := by
    intro y
    have habs : (y : ℝ) - x ≤ |x - (y : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hmul : |x - (y : ℝ)| ≤ (n : ℝ) * |x - (y : ℝ)| := by
      nlinarith [abs_nonneg (x - (y : ℝ))]
    linarith
  have hmem : x ∈ Set.range (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) - (n : ℝ) * |x - (y : ℝ)|) := by
    refine ⟨⟨x, hx⟩, ?_⟩
    simp
  have hbdd : BddAbove (Set.range (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) - (n : ℝ) * |x - (y : ℝ)|)) := by
    refine ⟨x, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hle y
  apply le_antisymm
  · apply csSup_le ⟨x, hmem⟩
    rintro _ ⟨y, rfl⟩
    exact hle y
  · exact le_csSup hbdd hmem
