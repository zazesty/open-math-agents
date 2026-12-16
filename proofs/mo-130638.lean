import OMAStatements.S_mo_130638

open OMA.S_mo_130638

private lemma agm_magm_inv (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    0 < (agm β n).1 ∧ 0 < (agm β n).2 ∧
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  induction n with
  | zero =>
    simp only [agm, magm, pow_zero, one_mul, sub_zero, one_pow]
    exact ⟨by linarith, by norm_num, trivial, trivial⟩
  | succ k ih =>
    obtain ⟨hx, hy, hξ, hη⟩ := ih
    simp only [agm, magm]
    have hsqrt_eq : Real.sqrt (((magm β k).1 - (magm β k).2.2) * ((magm β k).2.1 - (magm β k).2.2)) =
        2 ^ k * ((agm β k).1 * (agm β k).2) := by
      rw [hξ, hη]
      have h1 : 2 ^ k * (agm β k).1 ^ 2 * (2 ^ k * (agm β k).2 ^ 2) =
          (2 ^ k * ((agm β k).1 * (agm β k).2)) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have hy_sq : Real.sqrt ((agm β k).1 * (agm β k).2) ^ 2 = (agm β k).1 * (agm β k).2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨by positivity, Real.sqrt_pos.mpr (mul_pos hx hy), ?_, ?_⟩
    · rw [hsqrt_eq, pow_succ]
      linarith
    · rw [hsqrt_eq, hy_sq, pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero => simp [magm]
  | succ k ih =>
    obtain ⟨_, _, hξ, hη⟩ := agm_magm_inv β hβ k
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    simp only [magm]
    linarith
