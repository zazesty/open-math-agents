import OMAStatements.S_mo_59432

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  constructor
  · set m := A.min' hA
    set M := A.max' hA
    have hmA : m ∈ A := Finset.min'_mem A hA
    have hMA : M ∈ A := Finset.max'_mem A hA
    set S1 : Finset ℤ := A.image (m + ·)
    set S2 : Finset ℤ := A.image (· + M)
    have hsub : S1 ∪ S2 ⊆ A + A := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        exact Finset.add_mem_add hmA ha
      · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
        exact Finset.add_mem_add ha hMA
    have hinter : S1 ∩ S2 ⊆ {m + M} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
      have haM : a ≤ M := Finset.le_max' A a ha
      have hmb : m ≤ b := Finset.min'_le A b hb
      rw [Finset.mem_singleton]
      omega
    have hc1 : S1.card = A.card := Finset.card_image_of_injective A (add_right_injective m)
    have hc2 : S2.card = A.card := Finset.card_image_of_injective A (add_left_injective M)
    have hci : (S1 ∩ S2).card ≤ 1 := (Finset.card_le_card hinter).trans (by simp)
    have hunion := Finset.card_union_add_card_inter S1 S2
    have hle := Finset.card_le_card hsub
    omega
  · set T : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
    have hsub : A + A ⊆ T.image (fun p => p.1 + p.2) := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [Finset.mem_image]
      by_cases hab : a ≤ b
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by omega⟩, add_comm b a⟩
    have hcard_le : (A + A).card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    set T' : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.2 ≤ p.1)
    have hT' : T'.card = T.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [T', T, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ h
        ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
      · intro p hp
        simp only [T', T, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    have hunion : T ∪ T' = A ×ˢ A := by
      ext ⟨a, b⟩
      simp only [T, T', Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hab : a ≤ b
        · left; exact ⟨h, hab⟩
        · right; exact ⟨h, by omega⟩
    have hinter : T ∩ T' = A.image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [T, T', Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, h1⟩, ⟨_, h2⟩⟩
        have hab : a = b := le_antisymm h1 h2
        exact ⟨a, ha, by simp [hab]⟩
      · rintro ⟨c, hc, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hc, hc⟩, le_rfl⟩, ⟨⟨hc, hc⟩, le_rfl⟩⟩
    have hdiag : (T ∩ T').card = A.card := by
      rw [hinter, Finset.card_image_of_injective A (fun x y h => congrArg Prod.fst h)]
    have hsum := Finset.card_union_add_card_inter T T'
    rw [hunion, Finset.card_product, hT', hdiag] at hsum
    nlinarith
