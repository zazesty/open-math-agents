import OMAStatements.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hBnR hAB
  have hABne : A ≠ B := fun h => hBnR (h ▸ hA)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hX')
  · have hBnE : B ∉ R.erase A := fun h => hBnR (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hBnE, Finset.card_erase_of_mem hA]
    have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · simp [hABne]
  · exact Finset.mem_insert_self B _
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hCR, hxC⟩
    rw [Finset.mem_biUnion]
    by_cases hCA : C = A
    · subst hCA
      exact ⟨B, Finset.mem_insert_self B _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hCR⟩), hxC⟩
