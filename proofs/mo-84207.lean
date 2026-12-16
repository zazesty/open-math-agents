import OMAStatements.S_mo_84207

open OMA.S_mo_84207

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  let f : ℕ → ℕ := fun x => x / 2 ^ x.factorization 2
  let T : Finset ℕ := (Finset.Icc 1 n).filter Odd
  have hmaps : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    have hxIcc := hS hx
    rw [Finset.mem_Icc] at hxIcc
    have hx0 : x ≠ 0 := by omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hdvd : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
    have hpos : 0 < 2 ^ x.factorization 2 := by positivity
    have hfpos : 1 ≤ f x := by
      have : 0 < f x := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpos
      omega
    have hfle : f x ≤ n := le_trans (Nat.div_le_self x _) hxIcc.2
    have hodd : Odd (f x) := by
      have hnot : ¬ 2 ∣ f x := Nat.not_dvd_ordCompl Nat.prime_two hx0
      rw [Nat.odd_iff]
      omega
    exact ⟨⟨hfpos, hfle⟩, hodd⟩
  have hTcard : T.card ≤ (n + 1) / 2 := by
    have hsub : T ⊆ (Finset.range ((n + 1) / 2)).image (fun k => 2 * k + 1) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      rcases hy.2 with ⟨k, rfl⟩
      rw [Finset.mem_image]
      refine ⟨k, ?_, rfl⟩
      rw [Finset.mem_range]
      omega
    calc
      T.card ≤ ((Finset.range ((n + 1) / 2)).image (fun k => 2 * k + 1)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.range ((n + 1) / 2)).card := Finset.card_image_le
      _ = (n + 1) / 2 := Finset.card_range _
  have hlt : T.card < S.card := lt_of_le_of_lt hTcard hcard
  obtain ⟨a, ha, b, hb, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have ha_eq : 2 ^ a.factorization 2 * f a = a :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)
  have hb_eq : 2 ^ b.factorization 2 * f b = b :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd b 2)
  rcases le_total (a.factorization 2) (b.factorization 2) with hle | hle
  · refine ⟨a, ha, b, hb, hne, ?_⟩
    rw [← ha_eq, ← hb_eq, hfeq]
    exact mul_dvd_mul_right (pow_dvd_pow 2 hle) (f b)
  · refine ⟨b, hb, a, ha, hne.symm, ?_⟩
    rw [← ha_eq, ← hb_eq, hfeq]
    exact mul_dvd_mul_right (pow_dvd_pow 2 hle) (f b)
