import OMAStatements.S_mo_134290

open OMA.S_mo_134290

theorem OMA.solution : type_of% @OMA.S_mo_134290.main := by
  intro a ha p hp
  have hsq89 : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)
  have ha_quad : 2 * a ^ 2 - 9 * a - 1 = 0 := by
    have h1 : 4 * a - 9 = -Real.sqrt 89 := by linarith
    have h2 : (4 * a - 9) ^ 2 = (-Real.sqrt 89) ^ 2 := congr_arg (· ^ 2) h1
    nlinarith
  have hsqrt_gt : (9.4 : ℝ) < Real.sqrt 89 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 89 < (9.5 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_neg : a < -1 / 10 := by linarith
  have ha_gt : -1 / 8 < a := by linarith
  have hp1 : p 1 = 1 := by rw [hp 1]; ring
  have hp2 : p 2 = 1 := by rw [hp 2]; ring
  have hp3 : p 3 = 2 := by rw [hp 3]; ring
  have hderiv : ∀ x : ℝ, deriv p x = 3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2) := by
    intro x
    have hfun : p = fun t => a * t ^ 3 + (1 / 2 - 6 * a) * t ^ 2 + (11 * a - 3 / 2) * t + 2 - 6 * a :=
      funext hp
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => a * t ^ 3) (a * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => (1 / 2 - 6 * a) * t ^ 2) ((1 / 2 - 6 * a) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1 / 2 - 6 * a)
    have h3 : HasDerivAt (fun t : ℝ => (11 * a - 3 / 2) * t) (11 * a - 3 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (11 * a - 3 / 2)
    have h4 : HasDerivAt (fun t : ℝ => a * t ^ 3 + (1 / 2 - 6 * a) * t ^ 2 + (11 * a - 3 / 2) * t + 2 - 6 * a)
        (a * (3 * x ^ 2) + (1 / 2 - 6 * a) * (2 * x) + (11 * a - 3 / 2)) x := by
      simpa using (((h1.fun_add h2).fun_add h3).add_const (2 : ℝ)).sub_const (6 * a)
    rw [h4.deriv]
    ring
  refine ⟨hp1, hp2, ?_, ?_, ?_⟩
  · rw [hp1, hp2, hp3]
    have h31 : (3 : ℝ) - 1 = 2 := by norm_num
    rw [h31, hp2]; norm_num
  · rw [hp1, hp2]
    have h31 : (3 : ℝ) - 1 = 2 := by norm_num
    rw [h31, hderiv 3, hderiv 2, hderiv 1]
    nlinarith [ha_quad]
  · intro x hx
    have hfact : p x = a * (x - 1) * (x - 2) * (x - 3) + (x - 1) * (x - 2) / 2 + 1 := by
      rw [hp x]; ring
    rw [hfact]
    by_cases hx1 : x ≤ 1
    · have h1 : (x - 1) * (x - 2) ≥ 0 := by nlinarith
      have h2 : (x - 1) * (x - 2) * (x - 3) ≤ 0 := by nlinarith
      nlinarith
    · by_cases hx2 : x ≤ 2
      · have h1 : (x - 1) * (x - 2) ≥ -1 / 4 := by nlinarith [sq_nonneg (x - 3 / 2)]
        have h2 : (x - 1) * (x - 2) ≤ 0 := by nlinarith
        have h3 : (x - 1) * (x - 2) * (x - 3) ≤ 2 := by nlinarith
        nlinarith
      · have h1 : (x - 1) * (x - 2) ≥ 0 := by nlinarith
        have h2 : (x - 1) * (x - 2) * (x - 3) ≤ 0 := by nlinarith
        nlinarith
