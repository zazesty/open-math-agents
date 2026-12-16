import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have h1 : ∀ n : ℕ, Real.exp (-((n : ℝ) * t)) = (Real.exp (-t)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hne1 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hpos2 : 0 < Real.exp (t / 2) := Real.exp_pos (t / 2)
  have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
    have : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hprod : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff hne1 hne2]
    linear_combination hprod
  refine ⟨?_, h2, ?_⟩
  · simp_rw [h1, one_div]
    exact hasSum_geometric_of_lt_one hnn hlt
  · rw [h2, Real.sinh_eq]
    congr 1; ring
