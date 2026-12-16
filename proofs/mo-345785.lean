import OMAStatements.S_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R hR
  have hma : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_comm, dist_left_midpoint]
    norm_num
    ring
  have hmb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right]
    norm_num
    ring
  constructor
  · exact ⟨by rw [Metric.mem_closedBall, hma]; linarith,
           by rw [Metric.mem_closedBall, hmb]; linarith⟩
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      calc dist x a ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) a := dist_triangle _ _ _
        _ ≤ (R - dist a b / 2) + dist a b / 2 := by linarith
        _ = R := by ring
    · rw [Metric.mem_closedBall]
      calc dist x b ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) b := dist_triangle _ _ _
        _ ≤ (R - dist a b / 2) + dist a b / 2 := by linarith
        _ = R := by ring
