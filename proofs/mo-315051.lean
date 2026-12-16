import OMAStatements.S_mo_315051

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  have heq : s = ⋃ i : ℕ, ⋃ m : ℕ, (s ∩ K i ∩ Set.Icc (-(m : ℝ)) m) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      refine ⟨i, m, ⟨hx, hi⟩, ?_⟩
      rw [abs_le] at hm
      exact hm
    · rintro ⟨_, _, ⟨hx, _⟩, _⟩
      exact hx
  rw [heq]
  refine @MeasurableSet.iUnion ℝ ℕ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) _ _ fun i => ?_
  refine @MeasurableSet.iUnion ℝ ℕ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) _ _ fun m => ?_
  refine MeasurableSpace.measurableSet_generateFrom ?_
  refine ⟨?_, ?_⟩
  · exact (Metric.isBounded_Icc (-(m : ℝ)) m).subset Set.inter_subset_right
  · have hsub : frontier (s ∩ K i ∩ Set.Icc (-(m : ℝ)) m) ⊆ K i := by
      calc frontier (s ∩ K i ∩ Set.Icc (-(m : ℝ)) m)
          ⊆ closure (s ∩ K i ∩ Set.Icc (-(m : ℝ)) m) := frontier_subset_closure
        _ ⊆ closure (K i) := closure_mono (Set.inter_subset_left.trans Set.inter_subset_right)
        _ = K i := (hc i).closure_eq
    exact measure_mono_null hsub (hn i)
