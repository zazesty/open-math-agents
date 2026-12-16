import OMAStatements.S_mo_218884

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i : Fin n, Set.Icc (a i) (b i) := by
    intro x hx
    have hdisk : x ^ 2 + (0 : ℝ) ^ 2 ≤ r ^ 2 := by
      simp only [Set.mem_Icc] at hx
      nlinarith
    obtain ⟨i, hi1, hi2⟩ := hcov x 0 hdisk
    exact Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩
  have hmeas : MeasureTheory.volume (Set.Icc (-r) r) ≤
      ∑ i : Fin n, MeasureTheory.volume (Set.Icc (a i) (b i)) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
  simp only [Real.volume_Icc] at hmeas
  have hr2 : r - -r = 2 * r := by ring
  rw [hr2] at hmeas
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i))).mp hmeas
