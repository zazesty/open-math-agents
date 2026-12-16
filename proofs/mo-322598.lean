import OMAStatements.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), ?_⟩
  intro x y
  constructor
  · intro hsub
    have hx : x ∈ Finset.univ.filter (fun z => z ≤ x) := by simp
    have hxy := hsub hx
    simpa using hxy
  · intro hxy z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hxy
