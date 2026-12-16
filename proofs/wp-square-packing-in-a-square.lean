import OMAStatements.S_wp_square_packing_in_a_square

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hbox, hsep⟩
    by_contra ha
    push Not at ha
    let f : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨⌊(p i).1⌋₊, by
        have h1 := (hbox i).1
        have h2 := (hbox i).2.1
        have hlt : (p i).1 < 3 := by linarith
        exact Nat.floor_lt h1 |>.mpr (by exact_mod_cast hlt)⟩,
       ⟨⌊(p i).2⌋₊, by
        have h1 := (hbox i).2.2.1
        have h2 := (hbox i).2.2.2
        have hlt : (p i).2 < 3 := by linarith
        exact Nat.floor_lt h1 |>.mpr (by exact_mod_cast hlt)⟩)
    have hcard : Fintype.card (Fin 3 × Fin 3) < Fintype.card (Fin 12) := by simp
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hx : ⌊(p i).1⌋₊ = ⌊(p j).1⌋₊ := congrArg (fun q => q.1.val) hfeq
    have hy : ⌊(p i).2⌋₊ = ⌊(p j).2⌋₊ := congrArg (fun q => q.2.val) hfeq
    have hxi1 := Nat.floor_le (hbox i).1
    have hxi2 := Nat.lt_floor_add_one (p i).1
    have hxj1 := Nat.floor_le (hbox j).1
    have hxj2 := Nat.lt_floor_add_one (p j).1
    have hyi1 := Nat.floor_le (hbox i).2.2.1
    have hyi2 := Nat.lt_floor_add_one (p i).2
    have hyj1 := Nat.floor_le (hbox j).2.2.1
    have hyj2 := Nat.lt_floor_add_one (p j).2
    have hdx : |(p i).1 - (p j).1| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (⌊(p i).1⌋₊ : ℝ) = ⌊(p j).1⌋₊ by exact_mod_cast hx]
    have hdy : |(p i).2 - (p j).2| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (⌊(p i).2⌋₊ : ℝ) = ⌊(p j).2⌋₊ by exact_mod_cast hy]
    rcases hsep i j hij with h | h <;> linarith
  · intro ha
    refine ⟨fun i => (((i.val % 4 : ℕ) : ℝ), ((i.val / 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have hi : i.val < 12 := i.isLt
      have h1 : (i.val % 4 : ℕ) ≤ 3 := by omega
      have h2 : (i.val / 4 : ℕ) ≤ 2 := by omega
      refine ⟨by positivity, ?_, by positivity, ?_⟩
      · have : ((i.val % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast h1
        linarith
      · have : ((i.val / 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
        linarith
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hmod : i.val % 4 = j.val % 4
      · right
        have hdiv : i.val / 4 ≠ j.val / 4 := by omega
        rcases lt_or_gt_of_ne hdiv with hlt | hgt
        · have : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ ((j.val / 4 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((j.val / 4 : ℕ) : ℝ) + 1 ≤ ((i.val / 4 : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      · left
        rcases lt_or_gt_of_ne hmod with hlt | hgt
        · have : ((i.val % 4 : ℕ) : ℝ) + 1 ≤ ((j.val % 4 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((j.val % 4 : ℕ) : ℝ) + 1 ≤ ((i.val % 4 : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
