import OMAStatements.S_mo_213076

open OMA.S_mo_213076 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n _
  have hfactor :
      (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n - k + 1),
          C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * ((n - k).choose r : ℂ)) * X ^ (2 * i) * X ^ r :
          Polynomial ℂ) =
      (∑ i ∈ Finset.range (k + 1),
          C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) *
      (∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul]
    ring
  have hnk : (∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r : Polynomial ℂ) =
      (1 + X) ^ (n - k) := by
    rw [add_comm (1 : Polynomial ℂ) X, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [mul_comm]
  rw [hfactor, hnk]
  congr 1
  have hbin1 : (1 + C Complex.I * X : Polynomial ℂ) ^ k =
      ∑ m ∈ Finset.range (k + 1), C (Complex.I ^ m * (k.choose m : ℂ)) * X ^ m := by
    rw [add_comm (1 : Polynomial ℂ), add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow]
    simp only [map_mul, map_natCast]
    ring
  have hbin2 : (1 - C Complex.I * X : Polynomial ℂ) ^ k =
      ∑ m ∈ Finset.range (k + 1), C ((-Complex.I) ^ m * (k.choose m : ℂ)) * X ^ m := by
    rw [sub_eq_add_neg, show -(C Complex.I * X) = C (-Complex.I) * X by simp,
      add_comm (1 : Polynomial ℂ), add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow]
    simp only [map_mul, map_natCast]
    ring
  rw [hbin1, hbin2, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hterm : ∀ m : ℕ,
      C (1 / 2 : ℂ) * (C (Complex.I ^ m * (k.choose m : ℂ)) * X ^ m +
        C ((-Complex.I) ^ m * (k.choose m : ℂ)) * X ^ m) =
      if Even m then C ((-1 : ℂ) ^ (m / 2) * (k.choose m : ℂ)) * X ^ m else 0 := by
    intro m
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hev : Even (j + j) := ⟨j, rfl⟩
      rw [if_pos hev]
      have hdiv : (j + j) / 2 = j := by omega
      have hI : Complex.I ^ (j + j) = (-1 : ℂ) ^ j := by
        rw [← two_mul, pow_mul, Complex.I_sq]
      have hnI : (-Complex.I) ^ (j + j) = (-1 : ℂ) ^ j := by
        rw [← two_mul, pow_mul, neg_sq, Complex.I_sq]
      rw [hdiv, hI, hnI, ← add_mul, ← map_add, ← mul_assoc, ← map_mul]
      congr 2; ring
    · have hnot : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
      rw [if_neg hnot]
      have hneg : (-Complex.I) ^ (2 * j + 1) = -(Complex.I ^ (2 * j + 1)) :=
        Odd.neg_pow ⟨j, rfl⟩ _
      rw [hneg]
      simp only [neg_mul, ← add_mul, ← map_add, add_neg_cancel, map_zero, zero_mul, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hshrink : ∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) =
      ∑ i ∈ Finset.range (k / 2 + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    have hgt : k < 2 * i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp
  rw [hshrink]
  refine Finset.sum_nbij' (fun i => 2 * i) (fun m => m / 2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, by omega⟩⟩
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact Finset.mem_range.mpr (by omega)
  · intro i _; omega
  · intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with ⟨j, rfl⟩
    omega
  · intro i _
    have : 2 * i / 2 = i := by omega
    rw [this]
