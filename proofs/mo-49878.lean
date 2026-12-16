import OMAStatements.S_mo_49878

open OMA.S_mo_49878

theorem OMA.solution : type_of% @OMA.S_mo_49878.main := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · ext i; fin_cases i <;> decide +kernel
  · ext i; fin_cases i <;> decide +kernel
