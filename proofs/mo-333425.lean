import OMAStatements.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    simp [OMA.S_mo_333425.flow, AddCircle.coe_period]
  · intro p t ht hfix
    unfold OMA.S_mo_333425.flow at hfix
    have h1 : p.1 + (t : OMA.S_mo_333425.AngleCircle) = p.1 := congrArg Prod.fst hfix
    have h2 : p.2 + ((Real.sqrt 2 * t : ℝ) : OMA.S_mo_333425.AngleCircle) = p.2 := congrArg Prod.snd hfix
    have ht0 : (t : OMA.S_mo_333425.AngleCircle) = 0 := by simpa using h1
    have hst0 : ((Real.sqrt 2 * t : ℝ) : OMA.S_mo_333425.AngleCircle) = 0 := by simpa using h2
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp ht0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hst0
    simp only [zsmul_eq_mul, mul_one] at hm hn
    have hmne : (m : ℝ) ≠ 0 := by linarith
    have hrat : Real.sqrt 2 = ((n : ℚ) / (m : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hmne, hm, hn]
    exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), hrat.symm⟩
