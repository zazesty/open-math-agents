import OMAStatements.S_mse_4157573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hm2 : m ^ 2 % 4 = 1 := by
    have : m = 2 * (m / 2) + 1 := by omega
    rw [this]
    have : (2 * (m / 2) + 1) ^ 2 = 4 * ((m / 2) ^ 2 + m / 2) + 1 := by ring
    rw [this]
    omega
  have hpk : p ^ k % 4 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Int.mul_emod, ih, hp]
      norm_num
  have hmod : (m ^ 2 - p ^ k) % 4 = 0 := by omega
  exact ⟨hmod, by omega⟩
