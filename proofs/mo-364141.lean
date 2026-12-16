import OMAStatements.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have hr : ∀ ρ : ℝ, (∫ r : ℝ in (0 : ℝ)..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ
    simp
  have h1 : (∫ r : ℝ in (0 : ℝ)..1, r) = 1 / 2 := by
    rw [hr 1]; norm_num
  have h2 : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    have hfun : (fun ρ : ℝ => (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = (fun ρ : ℝ => ρ ^ 3 / 4) := by
      ext ρ
      rw [hr ρ]
      by_cases hρ : ρ = 0
      · simp [hρ]
      · field_simp [hρ]; ring
    rw [hfun]
    have hpow : (∫ ρ : ℝ in (0 : ℝ)..1, ρ ^ 3) = 1 / 4 := by
      rw [integral_pow]; norm_num
    rw [intervalIntegral.integral_div, hpow]
    norm_num
  rw [h1, h2] at hC
  linarith
