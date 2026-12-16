import OMAStatements.S_mo_179424

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_179424.points
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h), Finset.card_range]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hdet
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    rw [Finset.mem_range] at hx hy hz
    have hxy : x ≠ y := fun h => hab (by simp [h])
    have hyz : y ≠ z := fun h => hbc (by simp [h])
    have hzx : z ≠ x := fun h => hca (by simp [h])
    have hcast : (((x : ℤ) * ((y ^ 2 % p : ℕ) - (z ^ 2 % p : ℕ)) +
                   (y : ℤ) * ((z ^ 2 % p : ℕ) - (x ^ 2 % p : ℕ)) +
                   (z : ℤ) * ((x ^ 2 % p : ℕ) - (y ^ 2 % p : ℕ)) : ℤ) : ZMod p) = 0 := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hdet
    push_cast at hcast
    have hfac : -(((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x)) = 0 := by
      linear_combination -hcast
    have hne : ∀ u v : ℕ, u < p → v < p → u ≠ v → (u : ZMod p) ≠ (v : ZMod p) := by
      intro u v hu hv huv heq
      have h1 : u % p = v % p := (ZMod.natCast_eq_natCast_iff' u v p).mp heq
      rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
      exact huv h1
    have h1 : (x : ZMod p) - y ≠ 0 := sub_ne_zero.mpr (hne x y hx hy hxy)
    have h2 : (y : ZMod p) - z ≠ 0 := sub_ne_zero.mpr (hne y z hy hz hyz)
    have h3 : (z : ZMod p) - x ≠ 0 := sub_ne_zero.mpr (hne z x hz hx hzx)
    have hprod : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 h2) h3
    exact hprod (neg_eq_zero.mp hfac)
