import OMAStatements.S_mo_358583

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  dsimp only
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
    omega
  have hr_cases : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  have hdiv24 : 24 ∣ p ^ 2 - 1 := by
    have hge1 : 1 ≤ p ^ 2 := by nlinarith
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
    have hmod : (p : ZMod 24) = ((p % 24 : ℕ) : ZMod 24) := (ZMod.natCast_mod p 24).symm
    rw [hmod]
    rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] <;> decide
  have h24x : 24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1 = p * (p % 24) := by
    have hm : 24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1 := Nat.mul_div_cancel' hdiv24
    have hq : p = 24 * (p / 24) + p % 24 := (Nat.div_add_mod p 24).symm
    have h1 : 1 ≤ p % 24 := by omega
    have hle : p * (p / 24) ≤ (p ^ 2 - 1) / 24 := by
      have hge1 : 1 ≤ p ^ 2 := by nlinarith
      have : 24 * (p * (p / 24)) ≤ p ^ 2 - 1 := by
        zify [hge1]
        nlinarith
      omega
    zify [hle, show 1 ≤ p ^ 2 by nlinarith] at hm ⊢
    nlinarith
  have hx1 : 1 ≤ (p ^ 2 - 1) / 24 - p * (p / 24) := by
    have h1 : 1 ≤ p % 24 := by omega
    nlinarith
  have hxp : (p ^ 2 - 1) / 24 - p * (p / 24) ≤ p - 1 := by
    have h23 : p % 24 ≤ 23 := by omega
    have hlt : 24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) < 24 * p := by nlinarith
    omega
  refine ⟨hx1, hxp, ⟨p % 24, h24x⟩, ?_⟩
  intro y hy1 hyx hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hdiff : p ∣ 24 * (((p ^ 2 - 1) / 24 - p * (p / 24)) - y) := by
    have hsub : 24 * (((p ^ 2 - 1) / 24 - p * (p / 24)) - y) =
        (24 * ((p ^ 2 - 1) / 24 - p * (p / 24)) + 1) - (24 * y + 1) := by omega
    rw [hsub]
    exact Nat.dvd_sub ⟨p % 24, h24x⟩ ⟨k, hk⟩
  have hcop : p.Coprime 24 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h24 : 24 = 2 ^ 3 * 3 := by norm_num
    rw [h24] at hd
    rcases hp.dvd_mul.mp hd with h8 | h3
    · have := hp.dvd_of_dvd_pow h8
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
      omega
  have hdvd2 : p ∣ ((p ^ 2 - 1) / 24 - p * (p / 24)) - y := hcop.dvd_of_dvd_mul_left hdiff
  have hpos : 0 < ((p ^ 2 - 1) / 24 - p * (p / 24)) - y := by omega
  have hle := Nat.le_of_dvd hpos hdvd2
  omega
