import OMAStatements.S_mo_139299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
  · have h : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    linarith
  · intro x y hxy
    have h : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hmul : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
      rw [← sq, h]
    nlinarith [sq_nonneg (x - y)]
