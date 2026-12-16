import OMAStatements.S_mse_4906692

open OMA.S_mse_4906692 Filter

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have hbound : ∀ n : ℕ, 0 < n → term n ≤ (1 / C ^ 2) * ((n : ℝ) ^ (3 + 2 * s))⁻¹ := by
    intro n hn
    unfold term
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsin : C * (n : ℝ) ^ s ≤ |Real.sin n| := h n hn
    have hCns_pos : 0 < C * (n : ℝ) ^ s := mul_pos hC (Real.rpow_pos_of_pos hn_pos s)
    have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
      rw [← sq_abs (Real.sin n)]
      exact pow_le_pow_left₀ (le_of_lt hCns_pos) hsin 2
    have hpow : (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 = C ^ 2 * (n : ℝ) ^ (3 + 2 * s) := by
      rw [mul_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_natCast ((n : ℝ) ^ s) 2,
        ← Real.rpow_mul (le_of_lt hn_pos)]
      push_cast
      rw [mul_comm s 2, ← mul_assoc, mul_comm ((n : ℝ) ^ (3 : ℝ)) (C ^ 2), mul_assoc,
        ← Real.rpow_add hn_pos]
    have hden_pos : 0 < C ^ 2 * (n : ℝ) ^ (3 + 2 * s) :=
      mul_pos (sq_pos_of_pos hC) (Real.rpow_pos_of_pos hn_pos _)
    have hle : C ^ 2 * (n : ℝ) ^ (3 + 2 * s) ≤ (n : ℝ) ^ 3 * (Real.sin n) ^ 2 := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hdiv := one_div_le_one_div_of_le hden_pos hle
    calc
      1 / ((n : ℝ) ^ 3 * (Real.sin n) ^ 2) ≤ 1 / (C ^ 2 * (n : ℝ) ^ (3 + 2 * s)) := hdiv
      _ = (1 / C ^ 2) * ((n : ℝ) ^ (3 + 2 * s))⁻¹ := by
        rw [one_div, mul_inv, one_div]
  constructor
  · intro hs
    have hp : 0 < 3 + 2 * s := by linarith
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold term; positivity)
      (eventually_atTop.mpr ⟨1, fun n hn => hbound n hn⟩) ?_
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) ^ (3 + 2 * s))⁻¹) atTop (nhds 0) :=
      (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
    have h2 := ht.const_mul (1 / C ^ 2)
    rw [mul_zero] at h2
    exact h2
  · intro hs
    have hp : 1 < 3 + 2 * s := by linarith
    have hsum : Summable (fun n : ℕ => (1 / C ^ 2) * ((n : ℝ) ^ (3 + 2 * s))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hp).mul_left (1 / C ^ 2)
    rw [← summable_nat_add_iff 1] at hsum ⊢
    refine Summable.of_nonneg_of_le (fun n => by unfold term; positivity) (fun n => ?_) hsum
    exact hbound (n + 1) (Nat.succ_pos n)
