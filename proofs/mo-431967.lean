import OMAStatements.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hnn x hx
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · exact (continuous_const.mul hf).intervalIntegrable 0 1
  · exact (hf.mul (Real.continuous_exp.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  · intro t ht
    have hft : 0 ≤ f t := hnn t ht
    have hxt : 0 ≤ x * t := mul_nonneg hx ht.1
    have hexp1 : 1 ≤ Real.exp (x * t) := Real.one_le_exp hxt
    have hexp2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr hexp1
    calc Real.exp 1 * f t = f t * Real.exp 1 := mul_comm _ _
      _ ≤ f t * Real.exp (Real.exp (x * t)) := mul_le_mul_of_nonneg_left hexp2 hft
