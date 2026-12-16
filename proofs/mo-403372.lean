import OMAStatements.S_mo_403372

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  let e : ZMod (p * q) ≃ ZMod p × ZMod q := (ZMod.chineseRemainder hpq).toEquiv
  let S1 : Finset (ZMod p) := Finset.univ \ {a, b}
  let S2 : Finset (ZMod q) := Finset.univ \ {c, d}
  have hbij : (OMA.S_mo_403372.survivors p q hpq a b c d).card = (S1 ×ˢ S2).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [OMA.S_mo_403372.survivors, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [S1, S2, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
    · intro x _ y _ h
      exact e.injective h
    · intro r hr
      refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
      simp only [S1, S2, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp only [OMA.S_mo_403372.survivors, Finset.mem_filter, Finset.mem_univ, true_and]
      have he : ZMod.chineseRemainder hpq (e.symm r) = r := e.apply_symm_apply r
      rw [he]
      exact ⟨hr.1.1, hr.1.2, hr.2.1, hr.2.2⟩
  rw [hbij, Finset.card_product]
  have hc1 : S1.card = p - 2 := by
    simp only [S1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_pair hab]
  have hc2 : S2.card = q - 2 := by
    simp only [S2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_pair hcd]
  rw [hc1, hc2]
