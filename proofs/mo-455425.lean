import OMAStatements.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact (Equiv.addRight (1 : ℝ)).bijective
  · set g : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
    have hmono : StrictMono g := by
      have h101 : StrictMono (fun x : ℝ => x ^ 101) := Odd.strictMono_pow (by decide)
      have h3 : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
      intro a b hab
      have := h101 hab
      have := h3 hab
      dsimp only [g]
      linarith
    refine ⟨hmono.injective, ?_⟩
    intro y
    set M : ℝ := |y| + 18
    have hM1 : 1 ≤ M := by
      have : 0 ≤ |y| := abs_nonneg y
      linarith
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have hM3 : M ≤ M ^ 3 := by nlinarith
    have hge : y ≤ g M := by
      have hM101 : 0 ≤ M ^ 101 := by positivity
      have hy : y ≤ |y| := le_abs_self y
      dsimp only [g]
      linarith
    have hle : g (-M) ≤ y := by
      have hM101 : 0 ≤ M ^ 101 := by positivity
      have h101 : (-M) ^ 101 = -(M ^ 101) := Odd.neg_pow (by decide) M
      have h3 : (-M) ^ 3 = -(M ^ 3) := Odd.neg_pow (by decide) M
      have hy : -|y| ≤ y := neg_abs_le y
      dsimp only [g]
      rw [h101, h3]
      linarith
    have hcont : ContinuousOn g (Set.Icc (-M) M) := by
      unfold g
      fun_prop
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont ⟨hle, hge⟩
    exact ⟨x, hx⟩
