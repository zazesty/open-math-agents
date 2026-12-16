import OMAStatements.S_mo_338173

private lemma P_eq (x y z : ℤ) : ∀ k : ℕ,
    OMA.S_mo_338173.P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
    x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1)
  | 0 => by simp [OMA.S_mo_338173.P]
  | 1 => by simp [OMA.S_mo_338173.P]; ring
  | 2 => by simp [OMA.S_mo_338173.P]; ring
  | k + 3 => by
    simp only [OMA.S_mo_338173.P]
    rw [P_eq x y z (k + 2), P_eq x y z (k + 1), P_eq x y z k]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  have h := P_eq x y z (n - 1)
  have h1 : n - 1 + 1 = n := by omega
  rwa [h1] at h
