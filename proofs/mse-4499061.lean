import OMAStatements.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  dsimp only
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set k : ℕ := (p - 1) / 2
  have hk : 1 ≤ k := by omega
  have h2k : 2 * k = p - 1 := by omega
  set m : ℕ := 2 ^ k
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hpm1 : 2 ^ (p - 1) = m ^ 2 := by
    rw [← h2k, mul_comm 2 k, pow_mul]
  have hp_eq : 2 ^ p = 2 * m ^ 2 := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, hpm1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hp_eq, hpm1]
    have hm4 : 4 ≤ m ^ 2 := by nlinarith
    zify [show 1 ≤ m by omega, show 1 ≤ 2 * m ^ 2 by omega, show m ^ 2 ≤ 2 * m ^ 2 - 1 by omega]
    ring
  · omega
  · have hcop : Nat.Coprime (m + 1) (m - 1) := by
      have hd : (m + 1).gcd (m - 1) ∣ 2 := by
        have h1 := Nat.gcd_dvd_left (m + 1) (m - 1)
        have h2 := Nat.gcd_dvd_right (m + 1) (m - 1)
        have hsub := Nat.dvd_sub h1 h2
        have heq : m + 1 - (m - 1) = 2 := by omega
        rwa [heq] at hsub
      have hodd : (m + 1) % 2 = 1 := by
        have hm_even : 2 ∣ m := dvd_pow_self 2 (by omega)
        omega
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · exact h1
      · exfalso
        have : 2 ∣ m + 1 := h2 ▸ Nat.gcd_dvd_left (m + 1) (m - 1)
        omega
    exact hcop
