import OMAStatements.S_mo_154939

open OMA.S_mo_154939

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ hc₁ hc₂ heq
    have hsign_eq : Equiv.Perm.sign (c₁ * c₂) = Equiv.Perm.sign σ := congr_arg Equiv.Perm.sign heq
    rw [map_mul, Equiv.Perm.sign_of_cycleType, Equiv.Perm.sign_of_cycleType,
      Equiv.Perm.sign_of_cycleType, hc₁, hc₂, hσ] at hsign_eq
    simp only [Multiset.sum_singleton, Multiset.card_singleton, Multiset.sum_replicate,
      smul_eq_mul, Multiset.card_replicate] at hsign_eq
    have h1 : (-1 : ℤˣ) ^ (2 * k + 1) * (-1 : ℤˣ) ^ (2 * k + 1) = 1 := by
      rw [← pow_add]
      have heven : Even ((2 * k + 1) + (2 * k + 1)) := ⟨2 * k + 1, by ring⟩
      exact heven.neg_one_pow
    have h2 : (-1 : ℤˣ) ^ (k * 2 + k) = -1 := by
      rcases hk with ⟨m, rfl⟩
      have hodd : Odd ((2 * m + 1) * 2 + (2 * m + 1)) := ⟨3 * m + 1, by ring⟩
      exact hodd.neg_one_pow
    rw [h1, h2] at hsign_eq
    exact absurd hsign_eq (by decide)
  · decide +kernel
