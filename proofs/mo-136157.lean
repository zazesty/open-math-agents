import OMAStatements.S_mo_136157

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  intro H _ _ T
  constructor
  · intro hP v hv
    set P : Submodule ℂ H := (OMA.S_mo_136157.orbitSpan T v).topologicalClosure
    have hclosed : IsClosed (P : Set H) := Submodule.isClosed_topologicalClosure _
    have hinv_orb : ∀ x ∈ OMA.S_mo_136157.orbitSpan T v, T x ∈ OMA.S_mo_136157.orbitSpan T v := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ => T y ∈ OMA.S_mo_136157.orbitSpan T v) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨n, rfl⟩
        exact Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' T n v⟩
      · simp
      · intro a b _ _ ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [map_smul]
        exact Submodule.smul_mem _ c ha
    have hinv : ∀ x ∈ P, T x ∈ P := by
      intro x hx
      have hsub : T '' (OMA.S_mo_136157.orbitSpan T v : Set H) ⊆ (P : Set H) := by
        rintro _ ⟨y, hy, rfl⟩
        exact Submodule.le_topologicalClosure _ (hinv_orb y hy)
      have hmem : T x ∈ T '' closure (OMA.S_mo_136157.orbitSpan T v : Set H) := ⟨x, hx, rfl⟩
      have hcl : T '' closure (OMA.S_mo_136157.orbitSpan T v : Set H) ⊆
          closure (T '' (OMA.S_mo_136157.orbitSpan T v : Set H)) :=
        image_closure_subset_closure_image T.continuous
      exact (closure_minimal hsub hclosed) (hcl hmem)
    rcases hP P hclosed hinv with hbot | htop
    · exfalso
      have hvP : v ∈ P := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩)
      rw [hbot, Submodule.mem_bot] at hvP
      exact hv hvP
    · exact htop
  · intro hdense P hclosed hinv
    by_cases hbot : P = ⊥
    · left; exact hbot
    · right
      have hne : ∃ v ∈ P, v ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ P.zero_mem⟩
      obtain ⟨v, hvP, hv0⟩ := hne
      have horb : OMA.S_mo_136157.orbitSpan T v ≤ P := by
        rw [OMA.S_mo_136157.orbitSpan, Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        induction n with
        | zero => simpa using hvP
        | succ k ih =>
          dsimp only at ih ⊢
          rw [Function.iterate_succ_apply']
          exact hinv _ ih
      have hcl : (OMA.S_mo_136157.orbitSpan T v).topologicalClosure ≤ P := by
        intro x hx
        exact closure_minimal horb hclosed hx
      rw [hdense v hv0] at hcl
      exact top_le_iff.mp hcl
