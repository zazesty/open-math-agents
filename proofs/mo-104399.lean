import OMAStatements.S_mo_104399

private lemma pow_div_dvd_factorial (p : ℕ) (hp : 0 < p) :
    ∀ n : ℕ, p ^ (n / p) ∣ n.factorial := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    by_cases hdvd : p ∣ n + 1
    · have hdiv : (n + 1) / p = n / p + 1 := by
        rcases hdvd with ⟨k, hk⟩
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | h
          · omega
          · exact h
        have h1 : (n + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp]
        have h2 : n / p = k - 1 := by
          have : n = p * (k - 1) + (p - 1) := by
            have hle : p ≤ p * k := Nat.le_mul_of_pos_right p hkpos
            have := Nat.mul_sub_left_distrib p k 1
            omega
          rw [this, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul hdvd ih
    · have hdiv : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have h1 : n % p + 1 < p := by
          have hlt := Nat.mod_lt n hp
          by_contra hge
          have heq : n % p + 1 = p := by omega
          have h2 : n + 1 = p * (n / p + 1) := by
            have := Nat.div_add_mod n p
            nlinarith
          exact hdvd ⟨n / p + 1, h2⟩
        have h2 : n + 1 = p * (n / p) + (n % p + 1) := by
          have := Nat.div_add_mod n p
          omega
        rw [h2, Nat.mul_add_div hp, Nat.div_eq_of_lt h1, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih (n + 1)

theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p hp
  have hp_prime : p.Prime := hp.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hnorm_nat : ∀ m : ℕ, ‖(m : ℚ_[p])‖ ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact le_trans (Padic.nonarchimedean _ _) (max_le ih (by simp))
  have hnorm_le : ∀ n : ℕ, ‖(-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])‖ ≤
      ((p : ℝ) ^ (-(1 / (p : ℝ)))) ^ n * (p : ℝ) := by
    intro n
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hdvd : p ^ (n / p) ∣ n.factorial := pow_div_dvd_factorial p hp_pos n
    rcases hdvd with ⟨m, hm⟩
    have hle1 : ‖(n.factorial : ℚ_[p])‖ ≤ ((p : ℝ) ^ (n / p))⁻¹ := by
      rw [hm]
      push_cast
      rw [norm_mul, norm_pow, Padic.norm_p]
      calc ((p : ℝ)⁻¹) ^ (n / p) * ‖(m : ℚ_[p])‖
          ≤ ((p : ℝ)⁻¹) ^ (n / p) * 1 := mul_le_mul_of_nonneg_left (hnorm_nat m) (by positivity)
        _ = ((p : ℝ) ^ (n / p))⁻¹ := by rw [mul_one, inv_pow]
    have hexp : (n : ℝ) / (p : ℝ) - 1 ≤ (n / p : ℕ) := by
      have hdiv : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp_pos
        nlinarith
      have hdivR : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) + 1) := by exact_mod_cast hdiv
      have hpR : (0 : ℝ) < (p : ℝ) := by positivity
      rw [sub_le_iff_le_add, div_le_iff₀ hpR]
      linarith
    have hle2 : ((p : ℝ) ^ (n / p))⁻¹ ≤ ((p : ℝ) ^ (-(1 / (p : ℝ)))) ^ n * (p : ℝ) := by
      have hlhs : ((p : ℝ) ^ (n / p))⁻¹ = (p : ℝ) ^ (-((n / p : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hrhs : ((p : ℝ) ^ (-(1 / (p : ℝ)))) ^ n * (p : ℝ) =
          (p : ℝ) ^ (1 - (n : ℝ) / (p : ℝ)) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
        conv_rhs => rw [show (1 : ℝ) - (n : ℝ) / (p : ℝ) = -(1 / (p : ℝ)) * (n : ℝ) + 1 by ring]
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      rw [hlhs, hrhs]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) (by linarith)
    exact le_trans hle1 hle2
  have hr_lt1 : (p : ℝ) ^ (-(1 / (p : ℝ))) < 1 := by
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow hp_gt1 (by positivity)
  have hsum_maj : Summable (fun n : ℕ => ((p : ℝ) ^ (-(1 / (p : ℝ)))) ^ n * (p : ℝ)) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt1).mul_right (p : ℝ)
  have hsum_norm : Summable (fun n : ℕ => ‖(-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hsum_maj
  exact hsum_norm.of_norm
