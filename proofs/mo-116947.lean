import OMAStatements.S_mo_116947

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  have hmass_add : ∀ D E : ℝ →₀ ℕ, OMA.S_mo_116947.massOf (D + E) =
      OMA.S_mo_116947.massOf D + OMA.S_mo_116947.massOf E := by
    intro D E
    unfold OMA.S_mo_116947.massOf
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hmom_add : ∀ D E : ℝ →₀ ℕ, OMA.S_mo_116947.momentOf (D + E) =
      OMA.S_mo_116947.momentOf D + OMA.S_mo_116947.momentOf E := by
    intro D E
    unfold OMA.S_mo_116947.momentOf
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  have hmass_comp : ∀ D : ℝ →₀ ℕ, OMA.S_mo_116947.massOf (OMA.S_mo_116947.compress D) =
      OMA.S_mo_116947.massOf D := by
    intro D
    unfold OMA.S_mo_116947.massOf OMA.S_mo_116947.compress
    exact Finsupp.sum_single_index rfl
  have hmom_comp : ∀ D : ℝ →₀ ℕ, OMA.S_mo_116947.momentOf (OMA.S_mo_116947.compress D) =
      OMA.S_mo_116947.momentOf D := by
    intro D
    change (Finsupp.single (OMA.S_mo_116947.center D) (OMA.S_mo_116947.massOf D)).sum (fun x k => (k : ℝ) * x) =
      OMA.S_mo_116947.momentOf D
    rw [Finsupp.sum_single_index (by simp)]
    unfold OMA.S_mo_116947.center
    by_cases h0 : OMA.S_mo_116947.massOf D = 0
    · have hD0 : D = 0 := by
        ext x
        by_contra hx
        have hpos : 0 < D x := Nat.pos_of_ne_zero hx
        have hmem : x ∈ D.support := Finsupp.mem_support_iff.mpr hx
        have hle : D x ≤ OMA.S_mo_116947.massOf D :=
          Finset.single_le_sum (f := fun y => D y) (fun _ _ => Nat.zero_le _) hmem
        omega
      subst hD0
      simp [OMA.S_mo_116947.massOf, OMA.S_mo_116947.momentOf]
    · have hne : (OMA.S_mo_116947.massOf D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hne]
  refine ⟨hmass_comp, ?_, ?_⟩
  · intro D E
    change Finsupp.single (OMA.S_mo_116947.center (D + E)) (OMA.S_mo_116947.massOf (D + E)) =
      Finsupp.single (OMA.S_mo_116947.center (OMA.S_mo_116947.compress D + OMA.S_mo_116947.compress E))
        (OMA.S_mo_116947.massOf (OMA.S_mo_116947.compress D + OMA.S_mo_116947.compress E))
    unfold OMA.S_mo_116947.center
    rw [hmass_add, hmass_add, hmass_comp, hmass_comp, hmom_add, hmom_add, hmom_comp, hmom_comp]
  · intro p q
    unfold OMA.S_mo_116947.compress OMA.S_mo_116947.center
    rw [hmass_add, hmom_add]
    have hm1 : ∀ x : ℝ, OMA.S_mo_116947.massOf (Finsupp.single x 1) = 1 := fun x => by
      unfold OMA.S_mo_116947.massOf; exact Finsupp.sum_single_index rfl
    have hmo1 : ∀ x : ℝ, OMA.S_mo_116947.momentOf (Finsupp.single x 1) = x := fun x => by
      unfold OMA.S_mo_116947.momentOf; rw [Finsupp.sum_single_index (by simp)]; simp
    rw [hm1, hm1, hmo1, hmo1]
    congr 1
    push_cast
    ring
