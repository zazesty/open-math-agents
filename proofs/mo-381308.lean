import OMAStatements.S_mo_381308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h0 : (0 : ℝ) ≤ (n : ℝ) + Real.sqrt n := by positivity
  have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.le_succ n
  have hle : (n : ℝ) + Real.sqrt n + 1 ≤ ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    push_cast at hsq ⊢
    linarith
  have h1 : ⌊(n : ℝ) + Real.sqrt n⌋₊ + 1 = ⌊(n : ℝ) + Real.sqrt n + 1⌋₊ :=
    (Nat.floor_add_one h0).symm
  have h2 : ⌊(n : ℝ) + Real.sqrt n + 1⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊ :=
    Nat.floor_mono hle
  omega
