import OMAStatements.S_mo_257494

open OMA.S_mo_257494 Filter

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hneg : ∀ x : ℝ, x < 0 → F x = 0 := by
    intro x hx; unfold F
    have hnx : ¬ (0 ≤ x) := not_le.mpr hx
    simp [hnx]
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → F x = (3 / 4 - x) ^ 2 / 2 := by
    intro x hx0 hx34; unfold F
    have hcond : ∀ v : ℝ, 0 ≤ v + x - v := fun v => by linarith
    simp only [hcond, ↓reduceIte]
    let a : ℝ := 1 / 4 + x
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have hcont : Continuous (fun v : ℝ => max (v - 1 / 4 - x) 0) :=
      ((continuous_id.sub continuous_const).sub continuous_const).max continuous_const
    have hsplit : (∫ v in (0 : ℝ)..1, max (v - 1 / 4 - x) 0) =
        (∫ v in (0 : ℝ)..a, max (v - 1 / 4 - x) 0) +
        (∫ v in a..1, max (v - 1 / 4 - x) 0) :=
      (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)).symm
    rw [hsplit]
    have hleft : (∫ v in (0 : ℝ)..a, max (v - 1 / 4 - x) 0) = 0 := by
      have h0 : ∀ v ∈ Set.uIcc (0 : ℝ) a, max (v - 1 / 4 - x) 0 = 0 := by
        intro v hv; rw [Set.uIcc_of_le ha0] at hv
        exact max_eq_right (by dsimp [a] at hv; linarith [hv.2])
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hright : (∫ v in a..1, max (v - 1 / 4 - x) 0) = (3 / 4 - x) ^ 2 / 2 := by
      have h1 : ∀ v ∈ Set.uIcc a 1, max (v - 1 / 4 - x) 0 = v - a := by
        intro v hv; rw [Set.uIcc_of_le ha1] at hv
        rw [max_eq_left (by dsimp [a] at hv; linarith [hv.1])]; dsimp [a]; ring
      rw [intervalIntegral.integral_congr h1]
      have hprim : ∀ v ∈ Set.uIcc a 1, HasDerivAt (fun t : ℝ => (t - a) ^ 2 / 2) (v - a) v := by
        intro v _
        have h := (((hasDerivAt_id v).sub_const a).pow 2).div_const 2
        have hval : (2 : ℝ) * (v - a) ^ (2 - 1) * 1 / 2 = v - a := by ring
        rw [← hval]; simpa using h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
      dsimp [a]; ring
    rw [hleft, zero_add, hright]
  refine ⟨hneg, hpos, ?_⟩
  intro hcont
  have hF0 : F 0 = 9 / 32 := by rw [hpos 0 le_rfl (by norm_num)]; norm_num
  have htend : Tendsto (fun n : ℕ => F (-(1 / ((n : ℝ) + 1)))) atTop (nhds (F 0)) := by
    have harg : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.neg
    exact hcont.tendsto.comp harg
  have hseq0 : (fun n : ℕ => F (-(1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
    ext n; apply hneg; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [hseq0] at htend
  have heq : (0 : ℝ) = F 0 := tendsto_nhds_unique tendsto_const_nhds htend
  linarith
