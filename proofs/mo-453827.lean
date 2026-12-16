import OMAStatements.S_mo_453827

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have h1 : 1 - x ^ 2 ≠ 0 := by
    have hlt : x ^ 2 < 1 := by
      rw [abs_lt] at hx
      nlinarith
    linarith
  have heq : OMA.S_mo_453827.mollifier =ᶠ[nhds x] fun t : ℝ => Real.exp (-1 / (1 - t ^ 2)) := by
    have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with t ht
    simp [OMA.S_mo_453827.mollifier, ht]
  have hd1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hpow.const_sub 1
  have hd2 : HasDerivAt (fun t : ℝ => (-1 : ℝ) / (1 - t ^ 2)) ((-2 * x) / (1 - x ^ 2) ^ 2) x := by
    have hinv : HasDerivAt (fun t : ℝ => (1 - t ^ 2)⁻¹) (-(-(2 * x)) / (1 - x ^ 2) ^ 2) x :=
      hd1.inv h1
    have hmul : HasDerivAt (fun t : ℝ => (-1 : ℝ) * (1 - t ^ 2)⁻¹) ((-1 : ℝ) * (-(-(2 * x)) / (1 - x ^ 2) ^ 2)) x :=
      hinv.const_mul (-1 : ℝ)
    convert hmul using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have hd3 : HasDerivAt (fun t : ℝ => Real.exp (-1 / (1 - t ^ 2)))
      (Real.exp (-1 / (1 - x ^ 2)) * ((-2 * x) / (1 - x ^ 2) ^ 2)) x :=
    hd2.exp
  have hd4 : HasDerivAt OMA.S_mo_453827.mollifier
      (Real.exp (-1 / (1 - x ^ 2)) * ((-2 * x) / (1 - x ^ 2) ^ 2)) x :=
    hd3.congr_of_eventuallyEq heq
  convert hd4 using 1
  simp [OMA.S_mo_453827.mollifier, hx]
  ring
