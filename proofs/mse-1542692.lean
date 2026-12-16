import OMAStatements.S_mse_1542692

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, OMA.S_mse_1542692.area i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      unfold OMA.S_mse_1542692.area
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
  refine ⟨hsum, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold OMA.S_mse_1542692.area; positivity)]
  simp_rw [hsum]
  have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub h0
