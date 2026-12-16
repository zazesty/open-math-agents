import OMAStatements.S_mse_100293

theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  constructor
  · intro x y
    unfold OMA.S_mse_100293.inRectangle OMA.S_mse_100293.inL
    omega
  · intro x y
    refine ⟨(x / (3 * n), y / (2 * n)), ?_, ?_⟩
    · unfold OMA.S_mse_100293.inRectangle
      dsimp only
      have hx1 : 0 ≤ x % (3 * n) := Int.emod_nonneg x (by omega)
      have hx2 : x % (3 * n) < 3 * n := Int.emod_lt_of_pos x (by omega)
      have hy1 : 0 ≤ y % (2 * n) := Int.emod_nonneg y (by omega)
      have hy2 : y % (2 * n) < 2 * n := Int.emod_lt_of_pos y (by omega)
      have hx : 3 * n * (x / (3 * n)) + x % (3 * n) = x := Int.mul_ediv_add_emod x (3 * n)
      have hy : 2 * n * (y / (2 * n)) + y % (2 * n) = y := Int.mul_ediv_add_emod y (2 * n)
      omega
    · rintro ⟨q1, q2⟩ hq
      unfold OMA.S_mse_100293.inRectangle at hq
      dsimp only at hq
      have hx : 3 * n * (x / (3 * n)) + x % (3 * n) = x := Int.mul_ediv_add_emod x (3 * n)
      have hy : 2 * n * (y / (2 * n)) + y % (2 * n) = y := Int.mul_ediv_add_emod y (2 * n)
      have hx1 : 0 ≤ x % (3 * n) := Int.emod_nonneg x (by omega)
      have hx2 : x % (3 * n) < 3 * n := Int.emod_lt_of_pos x (by omega)
      have hy1 : 0 ≤ y % (2 * n) := Int.emod_nonneg y (by omega)
      have hy2 : y % (2 * n) < 2 * n := Int.emod_lt_of_pos y (by omega)
      have hq1 : q1 = x / (3 * n) := by nlinarith
      have hq2 : q2 = y / (2 * n) := by nlinarith
      exact Prod.ext hq1 hq2
