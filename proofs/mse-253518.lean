import OMAStatements.S_mse_253518

open OMA.S_mse_253518

theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_union, lower, upper, square, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h : x + y ≤ 1
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, by linarith⟩
  · ext ⟨x, y⟩
    simp only [upper, lower, halfTurn, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      ext <;> dsimp <;> ring
    · rintro ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, heq⟩
      have hx : 1 - a = x := congr_arg Prod.fst heq
      have hy : 1 - b = y := congr_arg Prod.snd heq
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨x, y⟩
    simp only [diamond, lower, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro h
      by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
      · refine ⟨0, (x, y), ⟨hx, hy, ?_⟩, rfl⟩
        rw [abs_of_nonneg hx, abs_of_nonneg hy] at h; exact h
      · refine ⟨3, (-y, x), ⟨by linarith, hx, ?_⟩, ?_⟩
        · rw [abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hy)] at h; linarith
        · simp [rotate]
      · refine ⟨1, (y, -x), ⟨hy, by linarith, ?_⟩, ?_⟩
        · rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hy] at h; linarith
        · simp [rotate]
      · refine ⟨2, (-x, -y), ⟨by linarith, by linarith, ?_⟩, ?_⟩
        · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hy)] at h; linarith
        · simp [rotate]
    · rintro ⟨i, ⟨a, b⟩, ⟨ha, hb, hab⟩, heq⟩
      fin_cases i <;> dsimp only [rotate] at heq
      · have hx : a = x := congr_arg Prod.fst heq
        have hy : b = y := congr_arg Prod.snd heq
        rw [← hx, ← hy, abs_of_nonneg ha, abs_of_nonneg hb]; exact hab
      · have hx : -b = x := congr_arg Prod.fst heq
        have hy : a = y := congr_arg Prod.snd heq
        rw [← hx, ← hy, abs_neg, abs_of_nonneg hb, abs_of_nonneg ha]; linarith
      · have hx : -a = x := congr_arg Prod.fst heq
        have hy : -b = y := congr_arg Prod.snd heq
        rw [← hx, ← hy, abs_neg, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]; exact hab
      · have hx : b = x := congr_arg Prod.fst heq
        have hy : -a = y := congr_arg Prod.snd heq
        rw [← hx, ← hy, abs_neg, abs_of_nonneg hb, abs_of_nonneg ha]; linarith
  · rintro ⟨x, y⟩ i j hx hy ⟨⟨a, b⟩, ⟨ha, hb, _⟩, hi⟩ ⟨⟨c, d⟩, ⟨hc, hd, _⟩, hj⟩
    dsimp at hx hy
    have hquad : ∀ k : Fin 4, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → rotate k (u, v) = (x, y) →
        (k = 0 ∧ 0 ≤ x ∧ 0 ≤ y) ∨ (k = 1 ∧ x ≤ 0 ∧ 0 ≤ y) ∨
        (k = 2 ∧ x ≤ 0 ∧ y ≤ 0) ∨ (k = 3 ∧ 0 ≤ x ∧ y ≤ 0) := by
      intro k u v hu hv hk
      fin_cases k <;> dsimp only [rotate] at hk
      · have h1 := congr_arg Prod.fst hk; have h2 := congr_arg Prod.snd hk
        dsimp at h1 h2; exact Or.inl ⟨rfl, by linarith, by linarith⟩
      · have h1 := congr_arg Prod.fst hk; have h2 := congr_arg Prod.snd hk
        dsimp at h1 h2; exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
      · have h1 := congr_arg Prod.fst hk; have h2 := congr_arg Prod.snd hk
        dsimp at h1 h2; exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
      · have h1 := congr_arg Prod.fst hk; have h2 := congr_arg Prod.snd hk
        dsimp at h1 h2; exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩))
    rcases hquad i a b ha hb hi with ⟨rfl, hix, hiy⟩ | ⟨rfl, hix, hiy⟩ | ⟨rfl, hix, hiy⟩ | ⟨rfl, hix, hiy⟩ <;>
    rcases hquad j c d hc hd hj with ⟨rfl, hjx, hjy⟩ | ⟨rfl, hjx, hjy⟩ | ⟨rfl, hjx, hjy⟩ | ⟨rfl, hjx, hjy⟩ <;>
    first | rfl | (exfalso; apply hx; linarith) | (exfalso; apply hy; linarith)
