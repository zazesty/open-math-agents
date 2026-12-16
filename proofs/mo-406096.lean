import OMAStatements.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  constructor
  · intro m n hmn
    unfold OMA.S_mo_406096.bound
    have hc : 0 ≤ 2 * p / (p + 1) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hge1 : 1 ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) := by
      have hab : 1 + p⁻¹ ≤ OMA.S_mo_406096.abundance p k := by
        unfold OMA.S_mo_406096.abundance
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
          rcases hx with rfl | rfl <;> omega
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun (j : ℕ) _ _ => pow_nonneg (inv_nonneg.mpr hp.le) j)
        simpa [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide)] using hsum
      have hp1 : p + 1 ≠ 0 := by linarith
      have hp0 : p ≠ 0 := hp.ne'
      have heq : (1 + p⁻¹) * (p / (p + 1)) = 1 := by
        field_simp [hp0, hp1]
      calc (1 : ℝ) = (1 + p⁻¹) * (p / (p + 1)) := heq.symm
        _ ≤ OMA.S_mo_406096.abundance p k * (p / (p + 1)) :=
          mul_le_mul_of_nonneg_right hab (by positivity)
    exact pow_right_mono₀ hge1 hmn
  · simp [OMA.S_mo_406096.bound]
