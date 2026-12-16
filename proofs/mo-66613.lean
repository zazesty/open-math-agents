import OMAStatements.S_mo_66613

open OMA.S_mo_66613

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  let k : ℝ := 4 / ε
  let F : ℝ → ℝ := fun x => (ε / 2) * (1 + Real.sin (k * (x - 1 / 2)))
  let P : ℝ → ℝ := fun x => (4 * x * (1 - x)) ^ m
  let H : ℝ → ℝ := fun x => P x * F x
  have hF_smooth : ContDiff ℝ ⊤ F :=
    contDiff_const.mul (contDiff_const.add
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hP_smooth : ContDiff ℝ ⊤ P :=
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).pow m
  refine ⟨H, hP_smooth.mul hF_smooth, ?_, ⟨F, hF_smooth, fun _ => rfl⟩, ?_⟩
  · intro x hx
    have hP_nonneg : 0 ≤ P x := pow_nonneg (by nlinarith [hx.1, hx.2]) m
    have hP_le1 : P x ≤ 1 := pow_le_one₀ (by nlinarith [hx.1, hx.2]) (by nlinarith [sq_nonneg (2 * x - 1)])
    have hsin_ge : -1 ≤ Real.sin (k * (x - 1 / 2)) := Real.neg_one_le_sin _
    have hsin_le : Real.sin (k * (x - 1 / 2)) ≤ 1 := Real.sin_le_one _
    have hF_nonneg : 0 ≤ F x := by dsimp [F]; nlinarith
    have hF_le : F x ≤ ε := by dsimp [F]; nlinarith
    exact ⟨mul_nonneg hP_nonneg hF_nonneg, by nlinarith⟩
  · have hP_deriv : HasDerivAt P 0 (1 / 2) := by
      have hbase : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) 0 (1 / 2) := by
        have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 (1 / 2) := by
          simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 4
        have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
          simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
        have h12 := h1.fun_mul h2
        rw [show (4 : ℝ) * (1 - 1 / 2) + 4 * (1 / 2) * (-1) = 0 by norm_num] at h12
        exact h12
      have hpow := hbase.fun_pow m
      rw [show (m : ℝ) * (4 * (1 / 2 : ℝ) * (1 - 1 / 2)) ^ (m - 1) * 0 = 0 by ring] at hpow
      exact hpow
    have hF_deriv : HasDerivAt F 2 (1 / 2) := by
      have harg : HasDerivAt (fun x : ℝ => k * (x - 1 / 2)) k (1 / 2) := by
        simpa using ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul k
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (k * (x - 1 / 2))) k (1 / 2) := by
        have h := (Real.hasDerivAt_sin (k * ((1 / 2 : ℝ) - 1 / 2))).comp (1 / 2 : ℝ) harg
        rw [show Real.cos (k * ((1 / 2 : ℝ) - 1 / 2)) * k = k by simp] at h
        exact h
      have hmul := (hsin.const_add (1 : ℝ)).const_mul (ε / 2)
      rw [show (ε / 2) * k = 2 by dsimp [k]; field_simp [ne_of_gt hε]; ring] at hmul
      exact hmul
    have hH_deriv : HasDerivAt H 2 (1 / 2) := by
      have h := hP_deriv.fun_mul hF_deriv
      have hPval : P (1 / 2) = 1 := by dsimp [P]; norm_num
      rw [show (0 : ℝ) * F (1 / 2) + P (1 / 2) * 2 = 2 by rw [hPval]; ring] at h
      exact h
    rw [hH_deriv.deriv]
    have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
