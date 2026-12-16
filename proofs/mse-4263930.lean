import OMAStatements.S_mse_4263930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have h2r : (0 : ℤ) < 2 ^ r := by positivity
  by_cases h : (2 : ℤ) ^ r ≤ t
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (by omega)]
    nlinarith
  · push_neg at h
    rw [min_eq_right h.le, max_eq_left h.le] at hm
    rw [min_eq_right h.le, abs_of_nonneg (by omega)]
    nlinarith
