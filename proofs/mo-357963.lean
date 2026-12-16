import OMAStatements.S_mo_357963

open OMA.S_mo_357963

theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro n hn1 hn60
  have hn : n ∈ Finset.Icc 1 60 := Finset.mem_Icc.mpr ⟨hn1, hn60⟩
  revert n hn
  decide +kernel
