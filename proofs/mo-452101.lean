import OMAStatements.S_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have habs : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    have hcore : ∀ u v : ℂ, 1 < ‖u‖ → 1 < ‖v‖ → ‖v‖ < ‖u‖ →
        Summable (fun i : ℕ => ‖1 / (u ^ (i + 1) - v ^ (i + 1))‖) := by
      intro u v hu hv hvu
      have hpos_u : 0 < ‖u‖ := by linarith
      have hr : ‖v‖ / ‖u‖ < 1 := (div_lt_one hpos_u).mpr hvu
      have h1mr : 0 < 1 - ‖v‖ / ‖u‖ := by linarith
      set C : ℝ := 1 / (‖u‖ * (1 - ‖v‖ / ‖u‖))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
        ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hu)).mul_left C)
      intro i
      have htri : ‖u‖ ^ (i + 1) - ‖v‖ ^ (i + 1) ≤ ‖u ^ (i + 1) - v ^ (i + 1)‖ := by
        rw [← norm_pow u (i + 1), ← norm_pow v (i + 1)]
        exact norm_sub_norm_le _ _
      have hpow_le : (‖v‖ / ‖u‖) ^ (i + 1) ≤ ‖v‖ / ‖u‖ := by
        have hnn : 0 ≤ ‖v‖ / ‖u‖ := by positivity
        calc (‖v‖ / ‖u‖) ^ (i + 1) = (‖v‖ / ‖u‖) ^ i * (‖v‖ / ‖u‖) := pow_succ _ _
          _ ≤ 1 * (‖v‖ / ‖u‖) := mul_le_mul_of_nonneg_right (pow_le_one₀ hnn hr.le) hnn
          _ = ‖v‖ / ‖u‖ := one_mul _
      have hlow : ‖u‖ ^ (i + 1) * (1 - ‖v‖ / ‖u‖) ≤ ‖u‖ ^ (i + 1) - ‖v‖ ^ (i + 1) := by
        have heq : ‖u‖ ^ (i + 1) - ‖v‖ ^ (i + 1) = ‖u‖ ^ (i + 1) * (1 - (‖v‖ / ‖u‖) ^ (i + 1)) := by
          rw [div_pow]; field_simp [hpos_u.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hlow_pos : 0 < ‖u‖ ^ (i + 1) * (1 - ‖v‖ / ‖u‖) := by positivity
      rw [norm_div, norm_one, one_div]
      calc ‖u ^ (i + 1) - v ^ (i + 1)‖⁻¹
          ≤ (‖u‖ ^ (i + 1) * (1 - ‖v‖ / ‖u‖))⁻¹ := inv_anti₀ hlow_pos (hlow.trans htri)
        _ = C * ‖u‖⁻¹ ^ i := by
          simp only [C, pow_succ, inv_pow]
          have hupow : ‖u‖ ^ i ≠ 0 := pow_ne_zero i hpos_u.ne'
          field_simp [hpos_u.ne', h1mr.ne', hupow]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hcore y x hy hx hlt
      refine h.congr fun i => ?_
      rw [one_div, one_div, norm_inv, norm_inv, norm_sub_rev]
    · exact hcore x y hx hy hgt
  exact ⟨habs.of_norm, habs⟩
