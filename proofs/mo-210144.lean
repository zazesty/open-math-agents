import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  rw [hlcm]
  ext q
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hle : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    have hfin : ∀ d ∈ Finset.Icc 0 12, d ∣ 12 → (1 + d).Prime →
        1 + d = 2 ∨ 1 + d = 3 ∨ 1 + d = 5 ∨ 1 + d = 7 ∨ 1 + d = 13 := by decide
    exact hfin d (Finset.mem_Icc.mpr ⟨Nat.zero_le d, hle⟩) hd hq
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 1, by decide, rfl⟩
    · exact ⟨by decide, 2, by decide, rfl⟩
    · exact ⟨by decide, 4, by decide, rfl⟩
    · exact ⟨by decide, 6, by decide, rfl⟩
    · exact ⟨by decide, 12, by decide, rfl⟩
