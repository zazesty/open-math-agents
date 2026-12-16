import OMAStatements.S_mse_5102549

open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hper r hr hge
  let f : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t
  have hf_cont : Continuous f :=
    (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hf_pi2 : f (Real.pi / 2) = -f 0 := by
    dsimp [f]
    have h1 : Real.pi / 2 + Real.pi / 2 = 0 + Real.pi := by ring
    rw [h1, hper 0, zero_add]
    ring
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), f t = 0 := by
    rcases le_total (f 0) 0 with h0 | h0
    · have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) := ⟨h0, by linarith⟩
      exact intermediate_value_Icc hpi2 hf_cont.continuousOn hmem
    · have hmem : (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) := ⟨by linarith, h0⟩
      exact intermediate_value_Icc' hpi2 hf_cont.continuousOn hmem
  obtain ⟨t, _, hft⟩ := hex
  have hrho1 : rho (t + Real.pi / 2) = rho t := sub_eq_zero.mp hft
  have hrho2 : rho (t + Real.pi) = rho t := hper t
  have hrho3 : rho (t + 3 * Real.pi / 2) = rho t := by
    have h1 : t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi := by ring
    rw [h1, hper, hrho1]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · unfold point quarterTurn
    rw [hrho1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> dsimp <;> ring
  · unfold point quarterTurn
    rw [hrho2, hrho1, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    ext <;> dsimp <;> ring
  · unfold point quarterTurn
    have h1 : t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi := by ring
    rw [hrho3, hrho2, h1, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
    ext <;> dsimp <;> ring
  · unfold sqDist point
    rw [hrho1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hcalc : (rho t * Real.cos t - rho t * -Real.sin t) ^ 2 +
        (rho t * Real.sin t - rho t * Real.cos t) ^ 2 = 2 * (rho t) ^ 2 := by
      have : (rho t * Real.cos t - rho t * -Real.sin t) ^ 2 +
          (rho t * Real.sin t - rho t * Real.cos t) ^ 2 =
          2 * (rho t) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      rw [this, htrig, mul_one]
    rw [hcalc]
    have hrt := hge t
    nlinarith
