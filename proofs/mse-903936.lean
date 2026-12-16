import OMAStatements.S_mse_903936

open OMA.S_mse_903936

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V precedence duration deadline v lo hi hlo hhi hbounds delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    obtain ⟨h1, h2⟩ := hbounds s hs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd0, hdhi⟩
    by_cases heq : hi v = lo v
    · have hdzero : delay = 0 := by linarith
      exact ⟨lo, hlo, by linarith⟩
    · have hlo_le_hi : lo v ≤ hi v := (hbounds hi hhi).1
      have hpos : 0 < hi v - lo v := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr heq))
      let t : ℝ := delay / (hi v - lo v)
      have ht0 : 0 ≤ t := div_nonneg hd0 (le_of_lt hpos)
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr hdhi
      have h1t : 0 ≤ 1 - t := by linarith
      let s : V → ℝ := fun u => (1 - t) * lo u + t * hi u
      refine ⟨s, ⟨fun u => ?_, fun u w huw => ?_⟩, ?_⟩
      · have hlo_u := hlo.1 u
        have hhi_u := hhi.1 u
        exact ⟨by nlinarith, by nlinarith⟩
      · have hlo_uw := hlo.2 u w huw
        have hhi_uw := hhi.2 u w huw
        dsimp [s]
        nlinarith
      · dsimp [s, t]
        have hne : hi v - lo v ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
