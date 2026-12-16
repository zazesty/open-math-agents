import OMAStatements.S_mo_336103

open OMA.S_mo_336103 Pointwise

private lemma upper_3 : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
  decide +kernel

private lemma s3_cases : ∀ τ : Equiv.Perm (Fin 3),
    τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 ∨
    τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide +kernel

private def X3 : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2}

private lemma X3_card : X3.card = 3 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · exact fun X hcard _ => upper_3 X hcard
  · intro t ht
    by_contra hlt
    push Not at hlt
    have hcard : t < X3.card := by rw [X3_card]; omega
    have hgen : Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff]
      intro σ _
      have hmem : ∀ s ∈ X3, s ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        fun s hs => Subgroup.subset_closure hs
      have h01 : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        hmem _ (by simp [X3])
      have h12 : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        hmem _ (by simp [X3])
      have h02 : Equiv.swap (0 : Fin 3) 2 ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        hmem _ (by simp [X3])
      have h1 : (1 : Equiv.Perm (Fin 3)) ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.one_mem _
      have h012 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.mul_mem _ h01 h12
      have h021 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∈ Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.mul_mem _ h12 h01
      rcases s3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hxxx := ht X3 hcard hgen
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ X3 * X3 * X3 := by
      rw [hxxx]; exact Finset.mem_univ _
    have hodd : ∀ s ∈ X3, Equiv.Perm.sign s = -1 := by
      intro s hs
      simp only [X3, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp
    rw [Finset.mem_mul] at h1
    rcases h1 with ⟨ab, hab, c, hc, habc⟩
    rw [Finset.mem_mul] at hab
    rcases hab with ⟨a, ha, b, hb, rfl⟩
    have hsign := congr_arg Equiv.Perm.sign habc
    simp only [map_mul, map_one, hodd a ha, hodd b hb, hodd c hc] at hsign
    exact absurd hsign (by decide)
