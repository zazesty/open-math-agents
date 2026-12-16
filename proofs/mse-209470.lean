import OMAStatements.S_mse_209470

private lemma rad_pow_mul_le (x y z n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hn : 0 < n) :
    OMA.S_mse_209470.rad (x^n * y^n * z^n) ≤ x * y * z := by
  have h1 : x^n * y^n * z^n = (x * y * z)^n := by ring
  rw [h1]
  unfold OMA.S_mse_209470.rad
  rw [Nat.primeFactors_pow (x * y * z) (Nat.ne_of_gt hn)]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd (x * y * z))

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  by_cases hn6 : n ≤ 6
  · omega
  · push Not at hn6
    have habc := abc (x^n) (y^n) (z^n) (by positivity) (by positivity) (hc.pow n n) h
    have hrad : OMA.S_mse_209470.rad (x^n * y^n * z^n) ≤ x * y * z :=
      rad_pow_mul_le x y z n hx hy hz hn
    have hxz : x < z := by
      have : x^n < z^n := by
        have hy_pos : 0 < y^n := by positivity
        omega
      exact lt_of_pow_lt_pow_left₀ n (Nat.zero_le z) this
    have hyz : y < z := by
      have : y^n < z^n := by
        have hx_pos : 0 < x^n := by positivity
        omega
      exact lt_of_pow_lt_pow_left₀ n (Nat.zero_le z) this
    have hz2 : 2 ≤ z := by omega
    have hxyz : x * y * z < z^3 := by
      have h1 : x * y < z * z := Nat.mul_lt_mul_of_lt_of_lt hxz hyz
      calc x * y * z < (z * z) * z := Nat.mul_lt_mul_of_pos_right h1 hz
        _ = z^3 := by ring
    have hrad2 : (OMA.S_mse_209470.rad (x^n * y^n * z^n))^2 < z^6 := by
      have hlt : OMA.S_mse_209470.rad (x^n * y^n * z^n) < z^3 := lt_of_le_of_lt hrad hxyz
      calc (OMA.S_mse_209470.rad (x^n * y^n * z^n))^2 < (z^3)^2 :=
            Nat.pow_lt_pow_left hlt (by norm_num)
        _ = z^6 := by ring
    have hzn : z^n < K * z^6 := lt_of_le_of_lt habc (Nat.mul_lt_mul_of_pos_left hrad2 hK)
    have hsplit : z^n = z^(n - 6) * z^6 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hzn
    have hltK : z^(n - 6) < K := Nat.lt_of_mul_lt_mul_right hzn
    have h2pow : n - 6 < 2^(n - 6) := Nat.lt_two_pow_self
    have h2z : 2^(n - 6) ≤ z^(n - 6) := Nat.pow_le_pow_left hz2 (n - 6)
    omega
