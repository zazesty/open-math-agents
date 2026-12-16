import OMAStatements.S_mo_417212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩
    omega
  · intro hn
    by_cases h : n % 2 = 0
    · exact ⟨n / 2, 0, by omega⟩
    · exact ⟨(n - 3) / 2, 1, by omega⟩
