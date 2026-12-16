import OMAStatements.S_mo_152588

open OMA.S_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc4 : X0_11.c₄ = 496 := by
    simp [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hΔ : X0_11.Δ = -161051 := by
    simp [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hj : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [hc4, hΔ]
    norm_num
  refine ⟨hc4, hΔ, hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hj] at hn
  have h1 : (-122023936 : ℚ) = (n : ℚ) * 161051 := by linarith
  have h2 : (-122023936 : ℤ) = n * 161051 := by exact_mod_cast h1
  omega
