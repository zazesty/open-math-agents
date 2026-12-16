import OMAStatements.S_wp_minimum_overlap_problem

theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  constructor
  · exact ⟨{0, 2, 3, 7}, by decide, by decide⟩
  · intro A hA
    have hcardA : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
    have hcardB : (Finset.univ \ A).card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcardA]
    have hsum : ∑ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k = 16 := by
      unfold OMA.S_wp_minimum_overlap_problem.overlap
      rw [← Finset.card_biUnion]
      · have heq : (Finset.univ : Finset (Fin 15)).biUnion (fun k =>
            (A ×ˢ (Finset.univ \ A)).filter fun p =>
              (p.1.val : ℤ) - (p.2.val : ℤ) + 7 = k.val) = A ×ˢ (Finset.univ \ A) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨_, h, _⟩; exact h
          · intro hab
            have ha : a.val < 8 := a.isLt
            have hb : b.val < 8 := b.isLt
            refine ⟨⟨a.val + 7 - b.val, by omega⟩, hab, ?_⟩
            dsimp only
            omega
        rw [heq, Finset.card_product, hcardA, hcardB]
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        apply hne
        ext
        omega
    by_contra h
    push Not at h
    have hle : ∑ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k ≤ ∑ _k : Fin 15, 1 :=
      Finset.sum_le_sum fun k _ => by have := h k; omega
    simp at hle
    omega
