import OMAStatements.S_mo_336955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336955.main := by
  intro p k hp
  simp [Nat.divisors_prime_pow hp]
