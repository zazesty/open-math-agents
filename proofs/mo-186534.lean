import OMAStatements.S_mo_186534

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h2 h3
  have helig : OMA.S_mo_186534.eligible L = Ico 0 (L - 2) ∪ Ioc 1 (L - 1) := by
    ext x
    simp only [OMA.S_mo_186534.eligible, mem_setOf_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxL⟩, y, ⟨hy0, hyL⟩, hlt | hlt⟩
      · right; exact ⟨by linarith, hxL⟩
      · left; exact ⟨hx0, by linarith⟩
    · rintro (⟨hx0, hxL2⟩ | ⟨hx1, hxL1⟩)
      · exact ⟨⟨hx0, by linarith⟩, L - 1, ⟨by linarith, le_rfl⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hxL1⟩, 0, ⟨le_rfl, by linarith⟩, Or.inl (by linarith)⟩
  refine ⟨helig, ?_⟩
  rw [helig]
  have hdisj : Disjoint (Ico (0 : ℝ) (L - 2)) (Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x h1 h2'
    simp only [mem_Ico, mem_Ioc] at h1 h2'
    linarith
  rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring
