import OMAStatements.S_mo_224341

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hform : ∀ v : Bool × Bool, OMA.S_mo_224341.form a b v = if v.1 = v.2 then 2 * b else -(2 * b) := by
    rintro ⟨u, v⟩
    cases u <;> cases v <;> simp [OMA.S_mo_224341.form, OMA.S_mo_224341.sign] <;> ring
  have hcount :
      OMA.S_mo_224341.count a b =
      (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ if v.1 = v.2 then 2 * b else -(2 * b))).card := by
    unfold OMA.S_mo_224341.count
    congr 1; ext v; simp [hform]
  rw [hcount]
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have heq : (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ if v.1 = v.2 then 2 * b else -(2 * b))) =
        {(true, false), (false, true)} := by
      ext ⟨u, v⟩
      cases u <;> cases v <;> simp <;> linarith
    rw [heq]
    have hcard : ({(true, false), (false, true)} : Finset (Bool × Bool)).card = 2 := by decide
    rw [hcard]
    exact ⟨le_rfl, fun _ => rfl⟩
  · have heq : (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ if v.1 = v.2 then (2 : ℝ) * 0 else -(2 * 0))) =
        Finset.univ := by
      ext ⟨u, v⟩; cases u <;> cases v <;> simp
    rw [heq]
    have hcard : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [hcard]
    exact ⟨by norm_num, fun h => absurd rfl h⟩
  · have heq : (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ if v.1 = v.2 then 2 * b else -(2 * b))) =
        {(true, true), (false, false)} := by
      ext ⟨u, v⟩
      cases u <;> cases v <;> simp <;> linarith
    rw [heq]
    have hcard : ({(true, true), (false, false)} : Finset (Bool × Bool)).card = 2 := by decide
    rw [hcard]
    exact ⟨le_rfl, fun _ => rfl⟩
