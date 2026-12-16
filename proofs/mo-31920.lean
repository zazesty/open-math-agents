import OMAStatements.S_mo_31920

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have hcos_d : ∀ s, HasDerivAt (fun u => r * Real.cos u) (-r * Real.sin s) s := by
    intro s
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos s).const_mul r
  have hsin_d : ∀ s, HasDerivAt (fun u => r * Real.sin u) (r * Real.cos s) s := by
    intro s
    exact (Real.hasDerivAt_sin s).const_mul r
  have hd0 : (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 0) s) =
      fun s => -r * Real.sin s := by
    funext s
    exact (hcos_d s).deriv
  have hd1 : (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 1) s) =
      fun s => r * Real.cos s := by
    funext s
    exact (hsin_d s).deriv
  have hd2 : (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 2) s) =
      fun _ => 0 := by
    funext s
    exact (hasDerivAt_const s h).deriv
  have hdd0 : deriv (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 0) s) t =
      -r * Real.cos t := by
    rw [hd0]
    have := (Real.hasDerivAt_sin t).const_mul (-r)
    exact this.deriv
  have hdd1 : deriv (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 1) s) t =
      -r * Real.sin t := by
    rw [hd1]
    have := (Real.hasDerivAt_cos t).const_mul r
    simpa [mul_neg, neg_mul] using this.deriv
  have hdd2 : deriv (fun s => deriv (fun u => OMA.S_mo_31920.latitude r h u 2) s) t = 0 := by
    rw [hd2]
    exact (hasDerivAt_const t (0 : ℝ)).deriv
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_31920.sqNorm, OMA.S_mo_31920.latitude, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  · ext i
    fin_cases i <;>
      simp [OMA.S_mo_31920.latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [OMA.S_mo_31920.sqNorm]
    have h0 : deriv (fun s => OMA.S_mo_31920.latitude r h s 0) t = -r * Real.sin t :=
      congr_fun hd0 t
    have h1 : deriv (fun s => OMA.S_mo_31920.latitude r h s 1) t = r * Real.cos t :=
      congr_fun hd1 t
    have h2 : deriv (fun s => OMA.S_mo_31920.latitude r h s 2) t = 0 :=
      congr_fun hd2 t
    rw [h0, h1, h2]
    nlinarith
  · simp only [OMA.S_mo_31920.sqNorm, OMA.S_mo_31920.tangentAcceleration]
    rw [hdd0, hdd1, hdd2]
    simp only [OMA.S_mo_31920.latitude, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by linarith
    have hr1 : -1 + r ^ 2 = -h ^ 2 := by linarith
    rw [hcs, hr1]
    linear_combination r ^ 2 * h ^ 2 * hh
