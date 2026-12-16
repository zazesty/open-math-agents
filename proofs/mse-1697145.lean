import OMAStatements.S_mse_1697145

private lemma not_prime_of_dvd_gt {m p : ℕ} (hp : 2 ≤ p) (hdvd : p ∣ m) (hgt : p < m) :
    ¬ m.Prime := by
  intro hm
  rcases hm.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · unfold OMA.S_mse_1697145.coefficient
    refine ⟨39278 + 70050435 * j, ?_⟩
    ring
  · intro n
    have hcoeff_gt : 73 < OMA.S_mse_1697145.coefficient j * 2 ^ n + 1 := by
      unfold OMA.S_mse_1697145.coefficient
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      nlinarith
    have hmod_dvd : ∀ p : ℕ, 2 ≤ p → p ≤ 73 → p ∣ 140100870 →
        (78557 * 2 ^ (n % 36) + 1) % p = 0 →
        (2 ^ 36) % p = 1 →
        ¬ (OMA.S_mse_1697145.coefficient j * 2 ^ n + 1).Prime := by
      intro p hp2 hp73 hpdvd hbase hpow36
      apply not_prime_of_dvd_gt hp2 _ (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      have h2n : 2 ^ n % p = 2 ^ (n % 36) % p := by
        have hsplit : n = 36 * (n / 36) + n % 36 := (Nat.div_add_mod n 36).symm
        conv_lhs => rw [hsplit, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow36, one_pow]
        simp [Nat.mod_mod]
      unfold OMA.S_mse_1697145.coefficient
      have h140 : 140100870 % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hpdvd
      calc (78557 + 140100870 * j) * 2 ^ n + 1 ≡ (78557 + 0 * j) * 2 ^ (n % 36) + 1 [MOD p] := by
            have hc1 : 140100870 ≡ 0 [MOD p] := h140
            have hc2 : 2 ^ n ≡ 2 ^ (n % 36) [MOD p] := h2n
            exact (((hc1.mul_right j).add_left 78557).mul hc2).add_right 1
        _ ≡ 0 [MOD p] := by
            simpa [Nat.ModEq] using hbase
    have hr : n % 36 < 36 := Nat.mod_lt n (by norm_num)
    set r := n % 36 with hr_def
    have hr_cases : r < 36 := hr
    interval_cases r
    all_goals
      first
      | exact hmod_dvd 3 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      | exact hmod_dvd 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      | exact hmod_dvd 7 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      | exact hmod_dvd 13 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      | exact hmod_dvd 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      | exact hmod_dvd 37 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      | exact hmod_dvd 73 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
