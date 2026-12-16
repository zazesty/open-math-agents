import OMAStatements.S_mo_76941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hlast := h (n - 1) (by omega)
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Nat.mod_self] at hlast
    omega
  · intro hev i hi
    by_cases hlast : i + 1 = n
    · rw [hlast, Nat.mod_self]
      omega
    · have hlt : i + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
