import OMAStatements.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have hsound : ∀ C, OMA.S_mse_3145465.Marked D C →
      ∀ x, OMA.S_mse_3145465.satisfiesClause C x →
        ∃ A ∈ D, OMA.S_mse_3145465.satisfiesClause A x := by
    intro C hM
    induction hM with
    | input hmem =>
      intro x hsat
      exact ⟨_, hmem, hsat⟩
    | child i b _ _ ih =>
      intro x hsat
      exact ih x (fun l hl => hsat l (List.mem_cons_of_mem _ hl))
    | merge i _ _ ihT ihF =>
      intro x hsat
      cases hx : x i
      · apply ihF x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | htail
        · exact hx
        · exact hsat l htail
      · apply ihT x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | htail
        · exact hx
        · exact hsat l htail
  refine ⟨hsound, ?_⟩
  intro hall x
  let C : OMA.S_mse_3145465.Clause n :=
    [(⟨0, by omega⟩, x ⟨0, by omega⟩),
     (⟨1, by omega⟩, x ⟨1, by omega⟩),
     (⟨2, by omega⟩, x ⟨2, by omega⟩)]
  have hlen : C.length = 3 := rfl
  have hnodup : (C.map Prod.fst).Nodup := by
    simp [C, Fin.ext_iff]
  have hsat : OMA.S_mse_3145465.satisfiesClause C x := by
    intro l hl
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl
  exact hsound C (hall C hlen hnodup) x hsat
