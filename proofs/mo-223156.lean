import OMAStatements.S_mo_223156

open OMA.S_mo_223156

private lemma pow_emod_eq (t : ℤ) (k : ℕ) (M : ℤ) : (t % M) ^ k % M = t ^ k % M := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

private lemma avoids_of_finset (k M : ℕ) (hM : 0 < M) (bad : List ℤ)
    (h : let P := (Finset.range M).image (fun x : ℕ => ((x : ℤ) ^ k) % (M : ℤ))
         ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P,
         ∀ a ∈ ({1, -1} : Finset ℤ), ∀ b ∈ ({1, -1} : Finset ℤ), ∀ c ∈ ({1, -1} : Finset ℤ),
           (a * u + b * v + c * w) % (M : ℤ) ∉ bad) :
    Avoids k M bad := by
  rintro n ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩
  have hM' : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hmem : ∀ t : ℤ, (t ^ k) % (M : ℤ) ∈
      (Finset.range M).image (fun r : ℕ => ((r : ℤ) ^ k) % (M : ℤ)) := by
    intro t
    have h0 : 0 ≤ t % (M : ℤ) := Int.emod_nonneg t (ne_of_gt hM')
    have hlt : t % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos t hM'
    rw [Finset.mem_image]
    refine ⟨(t % (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : ((t % (M : ℤ)).toNat : ℤ) = t % (M : ℤ) := Int.toNat_of_nonneg h0
    rw [hcast, pow_emod_eq]
  have hmod : (a * x ^ k + b * y ^ k + c * z ^ k) % (M : ℤ) =
      (a * ((x ^ k) % (M : ℤ)) + b * ((y ^ k) % (M : ℤ)) + c * ((z ^ k) % (M : ℤ))) % (M : ℤ) := by
    simp [Int.add_emod, Int.mul_emod]
  rw [hmod]
  exact h _ (hmem x) _ (hmem y) _ (hmem z)
    a (by simp [ha]) b (by simp [hb]) c (by simp [hc])

theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_univ, iff_true]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m + 1, m, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by ring⟩
    · refine ⟨m + 3, m + 2, 2, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by ring⟩
  · exact avoids_of_finset 3 9 (by norm_num) [4, 5] (by decide +kernel)
  · exact avoids_of_finset 4 8 (by norm_num) [4] (by decide +kernel)
  · exact avoids_of_finset 5 11 (by norm_num) [4, 5, 6, 7] (by decide +kernel)
  · exact avoids_of_finset 6 9 (by norm_num) [4, 5] (by decide +kernel)
  · exact avoids_of_finset 6 13 (by norm_num) [4, 5, 6, 7, 8, 9] (by decide +kernel)
  · exact avoids_of_finset 7 29 (by norm_num) [8, 9, 20, 21] (by decide +kernel)
  · exact avoids_of_finset 7 43 (by norm_num) [10, 16, 17, 26, 27, 33] (by decide +kernel)
  · exact avoids_of_finset 7 49 (by norm_num) [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] (by decide +kernel)
