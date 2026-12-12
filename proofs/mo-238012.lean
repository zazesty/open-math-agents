import OMAStatements.S_mo_238012

private def sl2List : List (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  [!![1, 0; 0, 1], !![1, 1; 0, 1], !![1, 0; 1, 1],
   !![0, 1; 1, 0], !![0, 1; 1, 1], !![1, 1; 1, 0]]

private lemma mem_sl2List_iff : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
    M ∈ sl2List ↔ M.det = 1 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  have h : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (∃ B ∈ sl2List, ∃ C ∈ sl2List, ∃ D ∈ sl2List,
        B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by
    decide +kernel
  intro A
  rw [← h A]
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, (mem_sl2List_iff B).mpr hB, C, (mem_sl2List_iff C).mpr hC,
      D, (mem_sl2List_iff D).mpr hD, hBC, hBD, hCD, hA⟩
  · rintro ⟨B, hB, C, hC, D, hD, hBC, hBD, hCD, hA⟩
    exact ⟨B, C, D, (mem_sl2List_iff B).mp hB, (mem_sl2List_iff C).mp hC,
      (mem_sl2List_iff D).mp hD, hBC, hBD, hCD, hA⟩
