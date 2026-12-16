import OMAStatements.S_mse_69325

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · let g : Option (ZMod 5) → OMA.S_mse_69325.Golfer → ZMod 5 :=
      fun d p => match d with
        | none => p.1
        | some m => p.2 - m * p.1
    refine ⟨g, ?_⟩
    unfold OMA.S_mse_69325.valid
    decide
  · intro D _ g ⟨hcard, huniq⟩
    let p0 : OMA.S_mse_69325.Golfer := (0, 0)
    let S : D → Finset OMA.S_mse_69325.Golfer :=
      fun d => (Finset.univ.filter fun p => g d p = g d p0).erase p0
    have hScard : ∀ d : D, (S d).card = 4 := by
      intro d
      have hp0 : p0 ∈ Finset.univ.filter (fun p => g d p = g d p0) := by simp
      rw [Finset.card_erase_of_mem hp0, hcard d (g d p0)]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset D) S := by
      intro d _ e _ hde
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpd hpe
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hpd hpe
      exact hpd.1 (huniq d e hde p p0 hpd.2 hpe.2)
    have hsub : (Finset.univ : Finset D).biUnion S ⊆ Finset.univ.erase p0 := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨d, _, hpd⟩
      simp only [S, Finset.mem_erase] at hpd
      exact Finset.mem_erase.mpr ⟨hpd.1, Finset.mem_univ p⟩
    have hle : ((Finset.univ : Finset D).biUnion S).card ≤ (Finset.univ.erase p0).card :=
      Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hle
    simp_rw [hScard] at hle
    have h24 : (Finset.univ.erase p0).card = 24 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ]
      decide
    rw [h24, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
