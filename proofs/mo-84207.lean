import OMAStatements.S_mo_84207

private def oddPart (x : ℕ) : ℕ :=
  x / 2 ^ (x.factorization 2)

private lemma oddPart_mul_pow (x : ℕ) : oddPart x * 2 ^ (x.factorization 2) = x := by
  unfold oddPart
  exact Nat.div_mul_cancel (Nat.ordProj_dvd x 2)

private lemma oddPart_odd {x : ℕ} (hx : x ≠ 0) : Odd (oddPart x) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ oddPart x := Nat.dvd_of_mod_eq_zero (by omega)
  have hmul : 2 ^ (x.factorization 2 + 1) ∣ x := by
    rcases h2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc x = oddPart x * 2 ^ (x.factorization 2) := (oddPart_mul_pow x).symm
      _ = (2 * k) * 2 ^ (x.factorization 2) := by rw [hk]
      _ = 2 ^ (x.factorization 2 + 1) * k := by ring
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp hmul
  omega

private lemma oddPart_pos {x : ℕ} (hx : 0 < x) : 0 < oddPart x := by
  have h := oddPart_mul_pow x
  by_contra h0
  simp only [not_lt, Nat.le_zero] at h0
  rw [h0, zero_mul] at h
  omega

private lemma oddPart_le (x : ℕ) : oddPart x ≤ x := Nat.div_le_self _ _

private lemma card_odd_Icc (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun k => k % 2 = 1)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp
    rw [hsub, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), ih]
      omega
    · rw [ih]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  let T : Finset ℕ := (Finset.Icc 1 n).filter (fun k => k % 2 = 1)
  have hTcard : T.card = (n + 1) / 2 := card_odd_Icc n
  have hmaps : ∀ x ∈ S, oddPart x ∈ T := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨oddPart_pos (by omega), le_trans (oddPart_le x) hxIcc.2⟩, ?_⟩
    exact Nat.odd_iff.mp (oddPart_odd (by omega))
  have hlt : T.card < S.card := by omega
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  by_cases hle : a.factorization 2 ≤ b.factorization 2
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    refine ⟨2 ^ (b.factorization 2 - a.factorization 2), ?_⟩
    calc b = oddPart b * 2 ^ (b.factorization 2) := (oddPart_mul_pow b).symm
      _ = oddPart a * 2 ^ (a.factorization 2 + (b.factorization 2 - a.factorization 2)) := by
          rw [heq, Nat.add_sub_of_le hle]
      _ = oddPart a * (2 ^ (a.factorization 2) * 2 ^ (b.factorization 2 - a.factorization 2)) := by
          rw [pow_add]
      _ = (oddPart a * 2 ^ (a.factorization 2)) * 2 ^ (b.factorization 2 - a.factorization 2) := by
          ring
      _ = a * 2 ^ (b.factorization 2 - a.factorization 2) := by rw [oddPart_mul_pow a]
  · refine ⟨b, hb, a, ha, hab.symm, ?_⟩
    have hle' : b.factorization 2 ≤ a.factorization 2 := by omega
    refine ⟨2 ^ (a.factorization 2 - b.factorization 2), ?_⟩
    calc a = oddPart a * 2 ^ (a.factorization 2) := (oddPart_mul_pow a).symm
      _ = oddPart b * 2 ^ (b.factorization 2 + (a.factorization 2 - b.factorization 2)) := by
          rw [heq, Nat.add_sub_of_le hle']
      _ = oddPart b * (2 ^ (b.factorization 2) * 2 ^ (a.factorization 2 - b.factorization 2)) := by
          rw [pow_add]
      _ = (oddPart b * 2 ^ (b.factorization 2)) * 2 ^ (a.factorization 2 - b.factorization 2) := by
          ring
      _ = b * 2 ^ (a.factorization 2 - b.factorization 2) := by rw [oddPart_mul_pow b]
