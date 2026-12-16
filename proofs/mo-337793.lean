import OMAStatements.S_mo_337793

private lemma even_fib_three_mul (n : ℕ) : Even (Nat.fib (3 * n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    have hstep : Nat.fib (3 * (n + 1)) = 2 * Nat.fib (3 * n + 1) + Nat.fib (3 * n) := by
      have h1 : 3 * (n + 1) = (3 * n + 1) + 2 := by omega
      have h2 : 3 * n + 1 + 1 = 3 * n + 2 := by omega
      rw [h1, Nat.fib_add_two, h2, Nat.fib_add_two]
      ring
    refine ⟨Nat.fib (3 * n + 1) + k, ?_⟩
    rw [hstep, hk]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hcos_eq : ∀ n : ℕ,
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)) := by
    intro n
    have hfib := Real.coe_fib_eq (3 * n)
    rw [sub_div] at hfib
    have hphi : Real.goldenRatio ^ (3 * n) / Real.sqrt 5 =
        (Nat.fib (3 * n) : ℝ) + Real.goldenConj ^ (3 * n) / Real.sqrt 5 := by
      linarith
    rcases even_fib_three_mul n with ⟨k, hk⟩
    have harg : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
        Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℤ) * (2 * Real.pi) := by
      have hfib_cast : (Nat.fib (3 * n) : ℝ) = 2 * (k : ℝ) := by
        rw [hk]
        push_cast
        ring
      calc Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)
          = Real.pi * (Real.goldenRatio ^ (3 * n) / Real.sqrt 5) := by ring
        _ = Real.pi * ((Nat.fib (3 * n) : ℝ) + Real.goldenConj ^ (3 * n) / Real.sqrt 5) := by
              rw [hphi]
        _ = Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℤ) * (2 * Real.pi) := by
              rw [hfib_cast]
              push_cast
              ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  simp_rw [hcos_eq]
  have habs : |Real.goldenConj| < 1 := by
    rw [Real.goldenConj]
    have hsq1 : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq2 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith
  have hpow : Filter.Tendsto (fun n : ℕ => (Real.goldenConj ^ 3) ^ n) Filter.atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) habs (by norm_num)
  have hpow' : Filter.Tendsto (fun n : ℕ => Real.goldenConj ^ (3 * n)) Filter.atTop (nhds 0) := by
    simpa [pow_mul] using hpow
  have hmul : Filter.Tendsto (fun n : ℕ => Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n))
      Filter.atTop (nhds 0) := by
    simpa using hpow'.const_mul (Real.pi / Real.sqrt 5)
  simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hmul
