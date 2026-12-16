import OMAStatements.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have hdiv3 : ∀ j : ℕ, 3 ∣ 4 ^ j - 1 := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      have hge : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      have heq : 4 ^ (m + 1) - 1 = 4 * (4 ^ m - 1) + 3 := by omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  constructor
  · rintro ⟨k, hk⟩
    have heven : k % 2 = 0 := by
      have hmod : ∀ m : ℕ, 2 ^ m % 3 = if m % 2 = 0 then 1 else 2 := by
        intro m
        induction m with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          split_ifs <;> omega
      have h1 : 2 ^ k % 3 = 1 := by omega
      rw [hmod] at h1
      split_ifs at h1 with h
      · exact h
      · omega
    refine ⟨k / 2, ?_, ?_⟩
    · have hk2 : 2 * (k / 2) = k := by omega
      have h4 : 4 ^ (k / 2) = 2 ^ k := by
        rw [← hk2, pow_mul]
        norm_num
      have hge : 7 ≤ 4 ^ (k / 2) := by omega
      by_contra hle
      have : k / 2 ≤ 1 := by omega
      interval_cases h : k / 2 <;> norm_num at hge
    · have hk2 : 2 * (k / 2) = k := by omega
      have h4 : 4 ^ (k / 2) = 2 ^ k := by
        rw [← hk2, pow_mul]
        norm_num
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have hd : 3 ∣ 4 ^ j - 1 := hdiv3 j
    have hmul : 3 * ((4 ^ j - 1) / 3) = 4 ^ j - 1 := Nat.mul_div_cancel' hd
    have hge : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    have hpow : 4 ^ j = 2 ^ (2 * j) := by
      rw [pow_mul]
      norm_num
    omega
