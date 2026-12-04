import OMAStatements.S_mo_264814
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have himg : (((Finset.range (n + 1)).product (Finset.range (n + 1))).image
      (fun ij => (a + d * ij.1) + (a + d * ij.2))) =
      (Finset.range (2 * n + 1)).image (fun k : ℕ => 2 * a + d * (k : ℤ)) := by
    ext x
    rw [Finset.product_eq_sprod]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast; ring
    · rintro ⟨k, hk, rfl⟩
      refine ⟨min k n, k - min k n, ⟨by omega, by omega⟩, ?_⟩
      have hsum : ((min k n : ℕ) : ℤ) + ((k - min k n : ℕ) : ℤ) = (k : ℤ) := by
        exact_mod_cast Nat.add_sub_of_le (Nat.min_le_left k n)
      calc (a + d * ((min k n : ℕ) : ℤ)) + (a + d * ((k - min k n : ℕ) : ℤ))
          = 2 * a + d * (((min k n : ℕ) : ℤ) + ((k - min k n : ℕ) : ℤ)) := by ring
        _ = 2 * a + d * (k : ℤ) := by rw [hsum]
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have hdne : d ≠ 0 := by omega
    have : (x : ℤ) = (y : ℤ) := mul_left_cancel₀ hdne (by linarith)
    exact_mod_cast this
