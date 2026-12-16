import OMAStatements.S_mo_485549

open OMA.S_mo_485549 Filter

private lemma dig_eq_zero_or_seven (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig; split_ifs <;> simp

private lemma dig_le_seven (j : ℕ) : dig j ≤ 7 := by
  rcases dig_eq_zero_or_seven j with h | h <;> omega

private lemma summable_dig : Summable (fun j : ℕ => (dig j : ℝ) / 10 ^ (j + 1)) := by
  have hgeom0 : Summable (fun j : ℕ => (1 / 10 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom : Summable (fun j : ℕ => (7 : ℝ) * ((1 / 10 : ℝ) ^ (j + 1))) := by
    have h1 := (hgeom0.mul_left (1 / 10 : ℝ)).mul_left 7
    refine h1.congr fun j => ?_
    rw [pow_succ']
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hgeom
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  gcongr
  exact_mod_cast dig_le_seven j

private lemma floor_x_mul_ten_pow (m : ℕ) :
    ⌊x * (10 : ℝ) ^ m⌋ = ∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j) := by
  have hx_split : x = (∑ j ∈ Finset.range m, (dig j : ℝ) / 10 ^ (j + 1)) +
      ∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + m + 1) :=
    (summable_dig.sum_add_tsum_nat_add m).symm
  have hmul : x * (10 : ℝ) ^ m =
      (∑ j ∈ Finset.range m, (dig j : ℝ) * 10 ^ (m - 1 - j)) +
      (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) := by
    rw [hx_split, add_mul, Finset.sum_mul, ← tsum_mul_right]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpow : (10 : ℝ) ^ m = 10 ^ (j + 1) * 10 ^ (m - 1 - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_mul_div, mul_comm ((dig j : ℝ)), mul_assoc,
        mul_div_cancel_left₀ _ (by positivity)]
      ring
    · refine tsum_congr fun j => ?_
      have hpow : (10 : ℝ) ^ (j + m + 1) = 10 ^ (j + 1) * 10 ^ m := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
  have htail_nonneg : 0 ≤ ∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1) :=
    tsum_nonneg fun j => by positivity
  have htail_lt_one : (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) < 1 := by
    have hsum_tail : Summable (fun j : ℕ => (dig (j + m) : ℝ) / 10 ^ (j + 1)) := by
      have h1 := ((summable_nat_add_iff m).mpr summable_dig).mul_right ((10 : ℝ) ^ m)
      refine h1.congr fun j => ?_
      have hpow : (10 : ℝ) ^ (j + m + 1) = 10 ^ (j + 1) * 10 ^ m := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
    have hgeom : Summable (fun j : ℕ => (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (7 / 10 : ℝ)
    have hle : (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) ≤
        ∑' j : ℕ, (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ j := by
      refine hsum_tail.tsum_le_tsum (fun j => ?_) hgeom
      rw [pow_succ', one_div, inv_pow]
      have h7 : (dig (j + m) : ℝ) ≤ 7 := by exact_mod_cast dig_le_seven (j + m)
      calc
        (dig (j + m) : ℝ) / (10 * 10 ^ j) ≤ 7 / (10 * 10 ^ j) := by gcongr
        _ = 7 / 10 * (10 ^ j)⁻¹ := by ring
    have htsum_eq : (∑' j : ℕ, (7 / 10 : ℝ) * (1 / 10 : ℝ) ^ j) = 7 / 9 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [Int.floor_eq_iff]
  have hcast : ((∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j) : ℤ) : ℝ) =
      ∑ j ∈ Finset.range m, (dig j : ℝ) * 10 ^ (m - 1 - j) := by push_cast; rfl
  rw [hmul, hcast]
  constructor <;> linarith

private lemma digit_ne_one (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    digit (10 ^ n) x i ≠ 1 := by
  unfold digit
  have hm : 1 ≤ n * (i + 1) := by nlinarith
  have hpow : ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = (10 : ℝ) ^ (n * (i + 1)) := by
    push_cast; rw [← pow_mul]
  rw [hpow, floor_x_mul_ten_pow (n * (i + 1))]
  set m := n * (i + 1)
  have hnonneg : (0 : ℤ) ≤ ∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j) :=
    Finset.sum_nonneg fun j _ => by positivity
  have htoNat : (∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j)).toNat =
      ∑ j ∈ Finset.range m, dig j * 10 ^ (m - 1 - j) := by
    have h1 : (((∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j)).toNat : ℕ) : ℤ) =
        ∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j) := Int.toNat_of_nonneg hnonneg
    have h2 : ((∑ j ∈ Finset.range m, dig j * 10 ^ (m - 1 - j) : ℕ) : ℤ) =
        ∑ j ∈ Finset.range m, (dig j : ℤ) * 10 ^ (m - 1 - j) := by push_cast; rfl
    exact_mod_cast h1.trans h2.symm
  rw [htoNat]
  intro heq
  have hdvd : 10 ∣ 10 ^ n := dvd_pow_self 10 (by omega)
  have hmod10 : (∑ j ∈ Finset.range m, dig j * 10 ^ (m - 1 - j)) % 10 = 1 := by
    have h1 := congr_arg (· % 10) heq
    rw [Nat.mod_mod_of_dvd _ hdvd] at h1
    simpa using h1
  have hsplit : ∑ j ∈ Finset.range m, dig j * 10 ^ (m - 1 - j) =
      (∑ j ∈ Finset.range (m - 1), dig j * 10 ^ (m - 1 - j)) + dig (m - 1) := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm1, Finset.sum_range_succ]; simp
  have hdvd_init : 10 ∣ ∑ j ∈ Finset.range (m - 1), dig j * 10 ^ (m - 1 - j) := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    exact dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) _
  rw [hsplit, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd_init, zero_add, Nat.mod_mod] at hmod10
  rcases dig_eq_zero_or_seven (m - 1) with h | h <;> rw [h] at hmod10 <;> norm_num at hmod10

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn hnorm
  have h1lt : 1 < 10 ^ n := by
    calc 1 < 10 ^ 1 := by norm_num
    _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have ht := hnorm 1 (fun _ => 1) (fun _ => h1lt)
  have hzero : (fun N : ℕ => (((Finset.range N).filter fun i =>
      ∀ t : Fin 1, digit (10 ^ n) x (i + t) = 1).card : ℝ) / N) = fun _ => 0 := by
    ext N
    have hempty : ((Finset.range N).filter fun i =>
        ∀ t : Fin 1, digit (10 ^ n) x (i + t) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      exact digit_ne_one n hn i (by simpa using h 0)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero] at ht
  have h0eq : (0 : ℝ) = 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := tendsto_nhds_unique tendsto_const_nhds ht
  have hpos : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith
