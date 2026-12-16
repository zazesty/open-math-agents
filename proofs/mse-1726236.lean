import OMAStatements.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have hpos : ∀ n : ℕ, 0 < OMA.S_mse_1726236.product n := by
    intro n
    unfold OMA.S_mse_1726236.product
    refine Finset.prod_pos fun p _ => ?_
    split_ifs with hp
    · have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      have h1 : (0 : ℚ) < 1 - 1 / (p : ℚ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      exact inv_pos.mpr h1
    · norm_num
  refine ⟨hpos, ?_, ?_⟩
  · intro p hp
    have hp1 : 1 ≤ p := hp.one_le
    have hsucc : OMA.S_mse_1726236.product p = OMA.S_mse_1726236.product (p - 1) * (1 - 1 / (p : ℚ))⁻¹ := by
      unfold OMA.S_mse_1726236.product
      rw [show p - 1 + 1 = p by omega, Finset.prod_range_succ, if_pos hp]
    rw [hsucc]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpm1 : (p : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      linarith
    have h1 : (1 - 1 / (p : ℚ)) ≠ 0 := by
      intro h0
      have : (1 : ℚ) / (p : ℚ) = 1 := by linarith
      field_simp [hp0] at this
      exact hpm1 (by linarith)
    field_simp [hp0, hpm1, h1]
    ring
  · intro n hn hnp
    unfold OMA.S_mse_1726236.product
    rw [show n - 1 + 1 = n by omega, Finset.prod_range_succ, if_neg hnp, mul_one]
