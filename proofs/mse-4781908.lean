import OMAStatements.S_mse_4781908

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hcard⟩
    let A : Finset (V × Bool) := S.image (fun v => (v, true))
    let B : Finset (V × Bool) := S.image (fun v => (v, false))
    have hA : A.card ≤ S.card := Finset.card_image_le
    have hB : B.card ≤ S.card := Finset.card_image_le
    have hAB : A ∩ B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hp
      obtain ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩ := hp
      have h1 := congr_arg Prod.snd hu
      have h2 := congr_arg Prod.snd hv
      dsimp at h1 h2
      rw [← h1] at h2
      exact absurd h2 (by decide)
    refine ⟨A, B, ?_, ?_, ?_⟩
    · rintro ⟨v, b⟩
      obtain ⟨u, huS, hu⟩ := hS v
      refine ⟨(u, true), Finset.mem_image.mpr ⟨u, huS, rfl⟩, ?_⟩
      rcases hu with rfl | hadj
      · cases b
        · exact Or.inr (Or.inr ⟨rfl, by simp⟩)
        · exact Or.inl rfl
      · exact Or.inr (Or.inl hadj)
    · rintro ⟨v, b⟩
      obtain ⟨u, huS, hu⟩ := hS v
      refine ⟨(u, false), Finset.mem_image.mpr ⟨u, huS, rfl⟩, ?_⟩
      rcases hu with rfl | hadj
      · cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, by simp⟩)
      · exact Or.inr (Or.inl hadj)
    · rw [hAB, Finset.card_empty, add_zero]
      omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have hdom_proj : ∀ (X : Finset (V × Bool)), dominates (doubled G) X →
        dominates G (X.image Prod.fst) := by
      intro X hX v
      obtain ⟨⟨u, b⟩, huX, hu⟩ := hX (v, true)
      refine ⟨u, Finset.mem_image.mpr ⟨(u, b), huX, rfl⟩, ?_⟩
      rcases hu with heq | (hadj | ⟨huv, _⟩)
      · exact Or.inl (congr_arg Prod.fst heq)
      · exact Or.inr hadj
      · exact Or.inl huv
    by_cases hle : A.card ≤ k
    · exact ⟨A.image Prod.fst, hdom_proj A hA, le_trans Finset.card_image_le hle⟩
    · have hBle : B.card ≤ k := by omega
      exact ⟨B.image Prod.fst, hdom_proj B hB, le_trans Finset.card_image_le hBle⟩
