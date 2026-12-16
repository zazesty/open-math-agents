import OMAStatements.S_mse_511378

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at h1
    refine h1.congr (fun n => ?_)
    simp [one_div, Real.rpow_natCast]
  have hlow : (6 : ℝ) / 5 < OMA.S_mse_511378.zetaThree := by
    unfold OMA.S_mse_511378.zetaThree
    have hle : ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤
        ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 :=
      hsum.sum_le_tsum (Finset.range 16) (fun n _ => by positivity)
    have hcalc : (6 : ℝ) / 5 < ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hhigh : OMA.S_mse_511378.zetaThree < (11 : ℝ) / 9 := by
    unfold OMA.S_mse_511378.zetaThree
    rw [← hsum.sum_add_tsum_nat_add 3]
    have htele : HasSum (fun n : ℕ =>
        (1 : ℝ) / (2 * ((n : ℝ) + 3) ^ 2) - 1 / (2 * ((n : ℝ) + 4) ^ 2)) (1 / 18) := by
      have hlim : Filter.Tendsto
          (fun N : ℕ => ∑ n ∈ Finset.range N,
            ((1 : ℝ) / (2 * ((n : ℝ) + 3) ^ 2) - 1 / (2 * ((n : ℝ) + 4) ^ 2)))
          Filter.atTop (nhds (1 / 18)) := by
        have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N,
            ((1 : ℝ) / (2 * ((n : ℝ) + 3) ^ 2) - 1 / (2 * ((n : ℝ) + 4) ^ 2)) =
            1 / 18 - 1 / (2 * ((N : ℝ) + 3) ^ 2) := by
          intro N
          induction N with
          | zero => norm_num
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        simp_rw [hsum_eq]
        have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * ((N : ℝ) + 3) ^ 2))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun N : ℕ => (2 : ℝ) * ((N : ℝ) + 3) ^ 2)
              Filter.atTop Filter.atTop := by
            have hadd : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 3) Filter.atTop Filter.atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hsq : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 3) ^ 2) Filter.atTop Filter.atTop :=
              (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd
            exact hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          exact tendsto_const_nhds.div_atTop h1
        simpa using tendsto_const_nhds.sub h0
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr hlim
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (0 : ℝ) < 2 * ((n : ℝ) + 3) ^ 2 := by positivity
      have h2 : 2 * ((n : ℝ) + 3) ^ 2 ≤ 2 * ((n : ℝ) + 4) ^ 2 := by nlinarith
      linarith [one_div_le_one_div_of_le h1 h2]
    have htail_le : ∑' n : ℕ, (1 : ℝ) / ((↑(n + 3) : ℝ) + 1) ^ 3 ≤ 1 / 18 := by
      rw [← htele.tsum_eq]
      refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 3).mpr hsum) htele.summable
      push_cast
      have h1 : (0 : ℝ) < ((n : ℝ) + 4) ^ 3 := by positivity
      have h2 : (0 : ℝ) < 2 * ((n : ℝ) + 3) ^ 2 := by positivity
      have h3 : (0 : ℝ) < 2 * ((n : ℝ) + 4) ^ 2 := by positivity
      have heq : (n : ℝ) + 3 + 1 = (n : ℝ) + 4 := by ring
      rw [heq, div_sub_div _ _ (ne_of_gt h2) (ne_of_gt h3)]
      rw [div_le_div_iff₀ h1 (mul_pos h2 h3)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hhead : ∑ n ∈ Finset.range 3, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 = 251 / 216 := by
      norm_num [Finset.sum_range_succ]
    linarith
  refine ⟨hlow, hhigh, ?_⟩
  intro a b hb0 hb10 heq
  rw [heq] at hlow hhigh
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
  have h1 : (6 : ℝ) * b < 5 * a := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hb_pos).mp hlow
    linarith
  have h2 : (9 : ℝ) * a < 11 * b := by
    have := (div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 9)).mp hhigh
    linarith
  have hi1 : (6 : ℤ) * b < 5 * a := by exact_mod_cast h1
  have hi2 : (9 : ℤ) * a < 11 * b := by exact_mod_cast h2
  omega
