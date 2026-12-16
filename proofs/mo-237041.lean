import OMAStatements.S_mo_237041

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  let v : Fin n → ℚ := fun i => t ^ i.val
  let A : Matrix (Fin n) (Fin m) ℚ := fun i j => t ^ (i.val + j.val)
  have hle : LinearMap.range (Matrix.mulVecLin A) ≤ Submodule.span ℚ ({v} : Set (Fin n → ℚ)) := by
    rintro _ ⟨x, rfl⟩
    have hmul : Matrix.mulVecLin A x = (∑ j : Fin m, t ^ j.val * x j) • v := by
      ext i
      change (∑ j : Fin m, t ^ (i.val + j.val) * x j) = (∑ j : Fin m, t ^ j.val * x j) * t ^ i.val
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hspan : Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin n → ℚ))) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, Submodule.span_singleton_eq_bot.mpr rfl]
      simp
    · rw [finrank_span_singleton hv]
  calc
    Matrix.rank A = Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin A)) := rfl
    _ ≤ Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin n → ℚ))) := Submodule.finrank_mono hle
    _ ≤ 1 := hspan
