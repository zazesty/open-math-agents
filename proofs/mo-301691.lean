import OMAStatements.S_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  constructor
  · intro x
    ext k
    rfl
  · have hiter : ∀ (n : ℕ) (x : ℕ → R) (k : ℕ),
        (OMA.S_mo_301691.backward^[n]) x k = x (k + n) := by
      intro n
      induction n with
      | zero => intro x k; simp
      | succ m ih =>
        intro x k
        rw [Function.iterate_succ_apply', OMA.S_mo_301691.backward, ih]
        congr 1; omega
    refine ⟨s.sup id + 1, by omega, ?_⟩
    intro n hn x
    ext k
    rw [hiter, OMA.S_mo_301691.projection]
    have hnot : k + n ∉ s := by
      intro hmem
      have hle : k + n ≤ s.sup id := Finset.le_sup (f := id) hmem
      omega
    simp [hnot]
