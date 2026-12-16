import OMAStatements.S_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    have h0pos : 0 < (L 0).card := by have := hL 0; omega
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp h0pos
    have h1pos : 0 < (L 1 \ {c0}).card := by
      have hsub := Finset.card_sdiff_add_card_inter (L 1) {c0}
      have hinter : (L 1 ∩ {c0}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      have := hL 1; omega
    obtain ⟨c1, hc1⟩ := Finset.card_pos.mp h1pos
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hc1
    have h2pos : 0 < (L 2 \ {c0, c1}).card := by
      have hsub := Finset.card_sdiff_add_card_inter (L 2) {c0, c1}
      have hinter : (L 2 ∩ {c0, c1}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have := hL 2; omega
    obtain ⟨c2, hc2⟩ := Finset.card_pos.mp h2pos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc2
    have h3pos : 0 < (L 3 \ {c0, c1, c2}).card := by
      have hsub := Finset.card_sdiff_add_card_inter (L 3) {c0, c1, c2}
      have hinter : (L 3 ∩ {c0, c1, c2}).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_three
      have := hL 3; omega
    obtain ⟨c3, hc3⟩ := Finset.card_pos.mp h3pos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc3
    refine ⟨![c0, c1, c2, c3], ?_, ?_⟩
    · intro v
      fin_cases v <;> simp [hc0, hc1.1, hc2.1, hc3.1]
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
  · rintro ⟨c, hc⟩
    have hle := Fintype.card_le_of_injective c hc
    simp at hle
