import OMAStatements.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ hcard
  haveI : Fintype G := Fintype.ofFinite G
  constructor
  · by_cases hex : ∃ g : G, orderOf g = 4
    · left
      obtain ⟨g, hg⟩ := hex
      exact isCyclic_of_orderOf_eq_card g (hg.trans hcard.symm)
    · right
      push Not at hex
      have hsq : ∀ g : G, g ^ 2 = 1 := by
        intro g
        have hdvd : orderOf g ∣ 4 := hcard ▸ orderOf_dvd_natCard g
        have hpos : 0 < orderOf g := orderOf_pos g
        have hne4 : orderOf g ≠ 4 := hex g
        have hdvd2 : orderOf g ∣ 2 := by
          have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
          interval_cases h : orderOf g <;> simp_all
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
      have hexp : Monoid.exponent G = 2 := by
        have hdvd2 : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
        have hne1 : Monoid.exponent G ≠ 1 := by
          intro h1
          have hsub : ∀ g : G, g = 1 := fun g => by
            simpa [h1] using Monoid.pow_exponent_eq_one g
          have hle1 : Fintype.card G ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hsub a, hsub b]
          rw [Nat.card_eq_fintype_card] at hcard
          omega
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
        · exact absurd h1 hne1
        · exact h2
      exact ⟨hcard, hexp⟩
  · rintro ⟨hcyc, hkf⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    rw [hcard] at hg
    have hdvd : orderOf g ∣ Monoid.exponent G :=
      orderOf_dvd_iff_pow_eq_one.mpr (Monoid.pow_exponent_eq_one g)
    rw [hkf.exponent_two, hg] at hdvd
    norm_num at hdvd
