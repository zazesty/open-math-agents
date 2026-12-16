import OMAStatements.S_mo_232949

open OMA.S_mo_232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  constructor
  · intro D _ _ a b ha hb hbot
    have hmem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact mul_ne_zero ha hb hmem
  · intro R _ _
    constructor
    · intro h
      refine ⟨not_isMax_iff.mpr ⟨⊤, bot_lt_top⟩, ?_⟩
      intro I J hIJ
      by_contra hne
      push Not at hne
      obtain ⟨hI, hJ⟩ := hne
      have ha : ∃ a ∈ I, a ≠ 0 := by
        by_contra hall; push Not at hall; apply hI; ext x
        simp only [Ideal.mem_bot]; exact ⟨hall x, fun hx => hx ▸ I.zero_mem⟩
      have hb : ∃ b ∈ J, b ≠ 0 := by
        by_contra hall; push Not at hall; apply hJ; ext x
        simp only [Ideal.mem_bot]; exact ⟨hall x, fun hx => hx ▸ J.zero_mem⟩
      obtain ⟨a, haI, ha0⟩ := ha
      obtain ⟨b, hbJ, hb0⟩ := hb
      have hsub : Ideal.span {a} ⊓ Ideal.span {b} ≤ I ⊓ J :=
        inf_le_inf ((Ideal.span_singleton_le_iff_mem I).mpr haI)
          ((Ideal.span_singleton_le_iff_mem J).mpr hbJ)
      rw [hIJ, le_bot_iff] at hsub
      exact h a b ha0 hb0 hsub
    · intro hirr a b ha hb hbot
      rcases hirr.2 hbot with hIa | hIb
      · exact ha (Ideal.mem_bot.mp (hIa ▸ Ideal.subset_span (Set.mem_singleton a)))
      · exact hb (Ideal.mem_bot.mp (hIb ▸ Ideal.subset_span (Set.mem_singleton b)))
