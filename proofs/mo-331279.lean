import OMAStatements.S_mo_331279

open OMA.S_mo_331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  intro k hk a ha
  rw [Finset.mem_Icc] at hk
  rw [Finset.mem_range] at ha
  obtain ⟨hk1, hk4⟩ := hk
  interval_cases k <;> interval_cases a <;> decide +kernel
