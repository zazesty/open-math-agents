import OMAStatements.S_mo_96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp1 n
  have h1mp : 0 < 1 - p := by linarith
  have hsum_map : ∀ (c : ℝ) (l : List ℝ), (l.map (c * ·)).sum = c * l.sum := by
    intro c l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  have hent_app : ∀ l1 l2 : List ℝ,
      OMA.S_mo_96347.entropy (l1 ++ l2) = OMA.S_mo_96347.entropy l1 + OMA.S_mo_96347.entropy l2 := by
    intro l1 l2
    induction l1 with
    | nil => simp [OMA.S_mo_96347.entropy]
    | cons x xs ih => simp [OMA.S_mo_96347.entropy, ih, add_assoc]
  have hent_map : ∀ (c : ℝ), 0 < c → ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
      OMA.S_mo_96347.entropy (l.map (c * ·)) =
        c * OMA.S_mo_96347.entropy l - (c * Real.log c) * l.sum := by
    intro c hc l hl
    induction l with
    | nil => simp [OMA.S_mo_96347.entropy]
    | cons x xs ih =>
      have hx : 0 < x := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, OMA.S_mo_96347.entropy, List.sum_cons, ih hxs]
      rw [Real.log_mul hc.ne' hx.ne']
      ring
  have hpos : ∀ m : ℕ, ∀ x ∈ OMA.S_mo_96347.weights p m, 0 < x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simp [OMA.S_mo_96347.weights] at hx
      linarith
    | succ k ih =>
      intro x hx
      simp only [OMA.S_mo_96347.weights, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mul_pos h1mp (ih y hy)
      · exact mul_pos hp (ih y hy)
  induction n with
  | zero =>
    simp [OMA.S_mo_96347.weights, OMA.S_mo_96347.entropy]
  | succ k ih =>
    rcases ih with ⟨hsum, hent⟩
    simp only [OMA.S_mo_96347.weights, List.sum_append, hsum_map, hent_app,
      hent_map (1 - p) h1mp _ (hpos k), hent_map p hp _ (hpos k), hsum, hent]
    constructor
    · ring
    · push_cast; ring
