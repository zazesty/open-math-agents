import OMAStatements.S_mo_251368

open OMA.S_mo_251368

private lemma log_le_harmonic (n : ℕ) : Real.log ((n : ℝ) + 2) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, harmonic_succ, harmonic_zero, Rat.cast_add, Rat.cast_zero,
      Rat.cast_inv, Rat.cast_natCast, inv_one]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  | succ m ih =>
    have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 2) - Real.log ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 := by positivity
      rw [← Real.log_div (ne_of_gt hm3) (ne_of_gt hm2)]
      have hdiv : (((m + 1 : ℕ) : ℝ) + 2) / ((m : ℝ) + 2) = 1 + 1 / ((m : ℝ) + 2) := by
        push_cast; field_simp [ne_of_gt hm2]; ring
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((m : ℝ) + 2) by positivity)
      linarith
    have hharm : ((harmonic (m + 2) : ℚ) : ℝ) = ((harmonic (m + 1) : ℚ) : ℝ) + 1 / ((m : ℝ) + 2) := by
      rw [harmonic_succ]
      push_cast
      rw [one_div]; ring
    rw [hharm]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  constructor
  · intro hsum
    by_contra hge
    push Not at hge
    have hlog_ge : -1 ≤ Real.log z := by
      have := Real.log_le_log (Real.exp_pos (-1)) hge
      rwa [Real.log_exp] at this
    by_cases hz1 : 1 ≤ z
    · have hge1 : ∀ n : ℕ, 1 ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
        intro n
        have hpos : (0 : ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
          have := log_le_harmonic n
          have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
          linarith
        exact Real.one_le_rpow hz1 hpos
      have htend := hsum.tendsto_atTop_zero
      have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge1)
      linarith
    · push Not at hz1
      have hlog_neg : Real.log z < 0 := Real.log_neg hz hz1
      have hlower : ∀ n : ℕ, z * ((n : ℝ) + 1)⁻¹ ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
        intro n
        rw [Real.rpow_def_of_pos hz]
        have h1 : ((harmonic (n + 1) : ℚ) : ℝ) ≤ 1 + Real.log ((n : ℝ) + 1) :=
          by simpa [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (n + 1)
        have h2 : Real.log z * (1 + Real.log ((n : ℝ) + 1)) ≤ Real.log z * ((harmonic (n + 1) : ℚ) : ℝ) :=
          mul_le_mul_of_nonpos_left h1 (le_of_lt hlog_neg)
        have h3 : Real.log z - Real.log ((n : ℝ) + 1) ≤ Real.log z * (1 + Real.log ((n : ℝ) + 1)) := by
          have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
          nlinarith
        have hexp : z * ((n : ℝ) + 1)⁻¹ = Real.exp (Real.log z - Real.log ((n : ℝ) + 1)) := by
          rw [Real.exp_sub, Real.exp_log hz, Real.exp_log (by positivity), div_eq_mul_inv]
        rw [hexp]
        exact Real.exp_le_exp.mpr (le_trans h3 h2)
      have hsum_inv : Summable (fun n : ℕ => z * ((n : ℝ) + 1)⁻¹) :=
        Summable.of_nonneg_of_le (fun n => by positivity) hlower hsum
      have hsum_harm : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
        have := hsum_inv.mul_left z⁻¹
        refine this.congr fun n => ?_
        field_simp [ne_of_gt hz]
      have hshift : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
        rw [← summable_nat_add_iff 1]
        simpa using hsum_harm
      exact Real.not_summable_natCast_inv hshift
  · intro hlt
    have hlog_lt : Real.log z < -1 := by
      have := Real.log_lt_log hz hlt
      rwa [Real.log_exp] at this
    have hp : 1 < -Real.log z := by linarith
    have hupper : ∀ n : ℕ, z ^ (((harmonic (n + 1) : ℚ)) : ℝ) ≤ (((n : ℝ) + 2) ^ (-Real.log z))⁻¹ := by
      intro n
      rw [Real.rpow_def_of_pos hz]
      have h1 : Real.log ((n : ℝ) + 2) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := log_le_harmonic n
      have h2 : Real.log z * ((harmonic (n + 1) : ℚ) : ℝ) ≤ Real.log z * Real.log ((n : ℝ) + 2) :=
        mul_le_mul_of_nonpos_left h1 (by linarith)
      have hrpow : (((n : ℝ) + 2) ^ (-Real.log z))⁻¹ = Real.exp (Real.log z * Real.log ((n : ℝ) + 2)) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
        congr 1; ring
      rw [hrpow]
      exact Real.exp_le_exp.mpr h2
    have hsum_p : Summable (fun n : ℕ => (((n : ℝ) + 2) ^ (-Real.log z))⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr hp
      rw [← summable_nat_add_iff 2] at h
      simpa [Nat.cast_add, Nat.cast_ofNat] using h
    exact Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (le_of_lt hz) _) hupper hsum_p
