import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

namespace Erdos470Boxes

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega



namespace Box461x463

private lemma tail3_ab_bound {e0 e1 p2 a2 p3 a3 p4 a4 b2 b3 b4 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) :
    (624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (460 * 462 * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315 <
    (315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 461 * 463 * b2 * b3 * b4) := by
  have hA := sigmaPE_mul_sub_lt_of_le (b := 461) (by decide) le_rfl e0
  have hB := sigmaPE_mul_sub_lt_of_le (b := 463) (by decide) le_rfl e1
  have h2 := sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 := sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have h4 := sigmaPE_mul_sub_lt_of_le hb4 hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3) h4
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (460 * 462 * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315
      = (624 * 315) * (((((sigmaPE 461 e0 * 460) * (sigmaPE 463 e1 * 462)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((461 ^ e0 * 461) * (463 ^ e1 * 463)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hmul
    _ = (315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 461 * 463 * b2 * b3 * b4) := by ring

private lemma p2_lt_572 {e0 e1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 572 := by
  by_contra hge
  have hlt := tail3_ab_bound (e0 := e0) (e1 := e1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (p4 := p4) (a4 := a4) (b2 := 572) (b3 := 574) (b4 := 576) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hconst : 624 * 461 * 463 * 572 * 574 * 576 ≤
      2 * (460 * 462 * 571 * 573 * 575) * 315 := by norm_num
  set n := 315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((460 * 462 * 571 * 573 * 575) * 315) < (2 * n) * ((460 * 462 * 571 * 573 * 575) * 315) := by
    calc s * ((460 * 462 * 571 * 573 * 575) * 315)
        = s * (460 * 462 * 571 * 573 * 575) * 315 := by ring
      _ < n * (624 * 461 * 463 * 572 * 574 * 576) := hlt
      _ ≤ n * (2 * (460 * 462 * 571 * 573 * 575) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((460 * 462 * 571 * 573 * 575) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_772_of_p2_ge_467 {e0 e1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp2 : 467 ≤ p2) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p3 < 772 := by
  by_contra hge
  have hlt := tail3_ab_bound (e0 := e0) (e1 := e1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (p4 := p4) (a4 := a4) (b2 := 467) (b3 := 772) (b4 := 774) (by decide) (by decide) (by decide)
    hp2 (by omega) (by omega)
  have hconst : 624 * 461 * 463 * 467 * 772 * 774 ≤
      2 * (460 * 462 * 466 * 771 * 773) * 315 := by norm_num
  set n := 315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((460 * 462 * 466 * 771 * 773) * 315) < (2 * n) * ((460 * 462 * 466 * 771 * 773) * 315) := by
    calc s * ((460 * 462 * 466 * 771 * 773) * 315)
        = s * (460 * 462 * 466 * 771 * 773) * 315 := by ring
      _ < n * (624 * 461 * 463 * 467 * 772 * 774) := hlt
      _ ≤ n * (2 * (460 * 462 * 466 * 771 * 773) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((460 * 462 * 466 * 771 * 773) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail3_lt_two {p2 a2 p3 a3 p4 a4 : ℕ}
    (hp2 : 465 ≤ p2) (hp3 : 465 ≤ p3) (hp4 : 465 ≤ p4) :
    sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hq2 := sigmaPE_mul_sub_lt_of_le (b := 465) (by decide) hp2 a2
  have hq3 := sigmaPE_mul_sub_lt_of_le (b := 465) (by decide) hp3 a3
  have hq4 := sigmaPE_mul_sub_lt_of_le (b := 465) (by decide) hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq2 hq3) hq4
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (464 * 464 * 464) <
      (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (465 * 465 * 465) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (464 * 464 * 464)
        = ((sigmaPE p2 a2 * 464) * (sigmaPE p3 a3 * 464)) * (sigmaPE p4 a4 * 464) := by ring
      _ < ((p2 ^ a2 * 465) * (p3 ^ a3 * 465)) * (p4 ^ a4 * 465) := hm
      _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (465 * 465 * 465) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (465 * 465 * 465) ≤
      (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (464 * 464 * 464) := by
    calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (465 * 465 * 465)
        ≤ (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * (464 * 464 * 464)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (464 * 464 * 464) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def base11 : List ℕ := [
   22411515, 13446909, 9604935, 7470505, 4482303, 3201645, 1920987, 1494101,
   1067215, 640329, 213443, 145845, 145215, 48615, 48405, 29169,
   29043, 20835, 20745, 16205, 16135, 9723, 9681, 6945,
   6915, 4167, 4149, 3241, 3227, 2315, 2305, 1389,
   1383, 463, 461, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]
private def base21 : List ℕ := [
   10331708415, 6199025049, 4427875035, 3443902805, 2066341683, 1475958345, 885575007, 688780561,
   491986115, 295191669, 98397223, 67234545, 66944115, 22411515, 22314705, 13446909,
   13388823, 9604935, 9563445, 7470505, 7438235, 4482303, 4462941, 3201645,
   3187815, 1920987, 1912689, 1494101, 1487647, 1067215, 1062605, 640329,
   637563, 213443, 212521, 145845, 145215, 48615, 48405, 29169,
   29043, 20835, 20745, 16205, 16135, 9723, 9681, 6945,
   6915, 4167, 4149, 3241, 3227, 2315, 2305, 1389,
   1383, 463, 461, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]
private def base12 : List ℕ := [
   10376531445, 6225918867, 4447084905, 3458843815, 2075306289, 1482361635, 889416981, 691768763,
   494120545, 296472327, 98824109, 67526235, 67234545, 22508745, 22411515, 13505247,
   13446909, 9646605, 9604935, 7502915, 7470505, 4501749, 4482303, 3215535,
   3201645, 1929321, 1920987, 1500583, 1494101, 1071845, 1067215, 643107,
   640329, 214369, 213443, 145845, 145215, 48615, 48405, 29169,
   29043, 20835, 20745, 16205, 16135, 9723, 9681, 6945,
   6915, 4167, 4149, 3241, 3227, 2315, 2305, 1389,
   1383, 463, 461, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → List ℕ
  | 2, _ => base21
  | _, 2 => base12
  | _, _ => base11

private def checkPair (e0 e1 : ℕ) : Bool :=
  let L := baseOf e0 e1
  let S := L.sum
  let d1 := 315 * 461 ^ e0 * 463 ^ e1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 624 * sigmaPE 461 e0 * sigmaPE 463 e1) &&
  decide (1701 ≤ d1) &&
  decide (66531087 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1701) && decide (S - 1701 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (306 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 318) && decide (762 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 786) && decide (1230 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1242) && decide (1686 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1698) && decide (1698 ≤ iv.2))

private lemma ok11 : checkPair 1 1 = true := by decide +kernel
private lemma ok21 : checkPair 2 1 = true := by decide +kernel
private lemma ok12 : checkPair 1 2 = true := by decide +kernel

private lemma all_ok : [(1, 1), (2, 1), (1, 2)].all (fun q => checkPair q.1 q.2) = true := by
  simp only [List.all_cons, List.all_nil, ok11, ok21, ok12, Bool.and_self]

lemma box : Closes [(3,2,true),(5,1,true),(7,1,true),(461,1,false),(463,1,false)] 465 3 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p0', e0⟩, xs4, h0, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p1', e1⟩, xs5, h1, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h0 with ⟨_, rfl, he0_lo, _⟩
  rcases h1 with ⟨_, rfl, he1_lo, _⟩
  change 1 ≤ e0 at he0_lo
  change 1 ≤ e1 at he1_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3; subst he5; subst he7
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hp2_467 : 467 ≤ p2 := by
    by_contra hlt
    have h1 : 465 ≤ p2 := hp2_lo
    have h2 : p2 ≤ 466 := by omega
    clear * - hp2_p h1 h2; interval_cases p2 <;> norm_num at hp2_p
  have hp3_lo : 469 ≤ p3 := by omega
  have hp4_lo : 471 ≤ p4 := by omega
  have hn_eq : n = 315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]; rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1 = 624 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 461 e0 *
          (sigmaPE 463 e1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1)))))))
        = (sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1) *
          sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have := pow_pos (by decide : 0 < 461) e0
    have := pow_pos (by decide : 0 < 463) e1
    have := pow_pos hp2_p.pos a2
    have := pow_pos hp3_p.pos a3
    have := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (315 * 461 ^ e0 * 463 ^ e1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 461 e0 * sigmaPE 463 e1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 572 := p2_lt_572 hp23 hp34 hAb_raw
  have hp3_lt : p3 < 772 := p3_lt_772_of_p2_ge_467 hp2_467 hp34 hAb_raw
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have h0_le_pow : 461 ≤ 461 ^ e0 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 461) he0_lo
  have h1_le_pow : 463 ≤ 463 ^ e1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 463) he1_lo
  have hp4_lt : p4 < 69000000 := by
    by_contra hge
    have ha : 315 * 461 * 463 * 467 * 469 * 69000000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h0_le_pow)
        h1_le_pow) (le_trans hp2_467 hp2_le_pow)) (le_trans hp3_lo hp3_le_pow))
        (le_trans (by omega : 69000000 ≤ p4) hp4_le_pow)
    have hb : LIMIT ≤ 315 * 461 * 463 * 467 * 469 * 69000000 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    sigma_tail3_lt_two hp2_lo (by omega) (by omega)
  have hsum_le3 : e0 + e1 ≤ 3 := by
    by_contra hgt
    have hpow_ge : 461 ^ 4 ≤ 461 ^ e0 * 463 ^ e1 := by
      have h1 : 461 ^ e1 ≤ 463 ^ e1 := Nat.pow_le_pow_left (by decide) e1
      have h2 : 461 ^ (e0 + e1) ≤ 461 ^ e0 * 463 ^ e1 := by rw [pow_add]; exact Nat.mul_le_mul_left _ h1
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2
    have ha : 315 * 461 ^ 4 * 467 * 469 * 471 ≤ n := by
      rw [hn_eq]
      have hbase : 315 * 461 ^ 4 ≤ 315 * 461 ^ e0 * 463 ^ e1 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left 315 hpow_ge
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase
        (le_trans hp2_467 hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)) (le_trans hp4_lo hp4_le_pow)
    have hb : LIMIT ≤ 315 * 461 ^ 4 * 467 * 469 * 471 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have hpair : (e0, e1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e0 = 1 ∧ e1 = 1) ∨ (e0 = 2 ∧ e1 = 1) ∨ (e0 = 1 ∧ e1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 461))).mul
        (Odd.pow (by decide : Odd 463))).mul (Odd.pow hp2_odd)).mul
        (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 12 ∣ 624) _) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp all_ok (e0, e1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf e0 e1
  set S0 := L0.sum
  set d1 := 315 * 461 ^ e0 * 463 ^ e1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hsm1⟩, hsm2⟩, hsm3⟩, hsm4⟩, hsm5⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    simp only [A0, List.sum_toFinset _ hnd, List.map_id', S0]
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have h1 := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at h1
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true h1.1), of_decide_eq_true h1.2⟩
  have hS0_sig : S0 + d1 = 624 * sigmaPE 461 e0 * sigmaPE 463 e1 := of_decide_eq_true hsig_b
  have hd1_ge : 1701 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 66531087 ≤ S0 := of_decide_eq_true hS0_b
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_cov_main : ∀ t, 1701 ≤ t → t ≤ (∑ d ∈ A0, d) - 1701 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans (of_decide_eq_true hcond.1) ht1) (le_trans ht2 (of_decide_eq_true hcond.2))
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by rw [hn_eq, hd1_def]; ring
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)) (pow_pos hp4_p.pos a4)
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
    have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → 465 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h315 | hA
      · have hfac : p ∣ 3 * 3 * 5 * 7 := h315
        rcases hp.dvd_mul.mp hfac with hfac | h7
        · rcases hp.dvd_mul.mp hfac with hfac | h5
          · rcases hp.dvd_mul.mp hfac with h3 | h3 <;> (have := Nat.le_of_dvd (by decide) h3; omega)
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hndvd_d1_p4 : ¬ p4 ∣ d1 := hndvd_d1 p4 hp4_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1701 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1701 + p2 * 1701 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hsig2_ge : 468 ≤ sigmaPE p2 a2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by clear * - ha2_pos; omega : a2 ≠ 0)
        rw [sigmaPE_succ_eq]
        have hmul : p2 ≤ p2 * sigmaPE p2 k := Nat.le_mul_of_pos_right p2 (sigmaPE_pos p2 k)
        clear * - hp2_467 hmul; omega
      have hS1_ge : 66531087 * 468 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]; exact Nat.mul_le_mul hS0_ge hsig2_ge
      have hstep3 : 2 * 1701 + p3 * 1701 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hndvd_A2_p4 : ∀ d ∈ A2, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨y, hy, k, _, rfl⟩ := hA2_el d hd
        rcases hp4_p.dvd_mul.mp hdiv with hyd | hp3d
        · obtain ⟨x, hx, j, _, rfl⟩ := hA1_el y hy
          rcases hp4_p.dvd_mul.mp hyd with hxd | hp2d
          · exact hndvd_d1_p4 (dvd_trans hxd (hA0_div x hx).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hsig3_ge : 470 ≤ sigmaPE p3 a3 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by clear * - ha3_pos; omega : a3 ≠ 0)
        rw [sigmaPE_succ_eq]
        have hmul : p3 ≤ p3 * sigmaPE p3 k := Nat.le_mul_of_pos_right p3 (sigmaPE_pos p3 k)
        clear * - hp3_lo hmul; omega
      have hS2_ge : 66531087 * 468 * 470 ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]; exact Nat.mul_le_mul hS1_ge hsig3_ge
      have hstep4 : 2 * 1701 + p4 * 1701 ≤ (∑ d ∈ A2, d) + 1 := by
        clear * - hp4_lt hS2_ge; omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp4_lo; omega) hndvd_A2_p4 hstep4
          (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a4
      have hA3_sub_n : A3 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨z, hz, l, hl, rfl⟩ := hA3_el d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el z hz
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj))
            (Nat.pow_dvd_pow p3 hk)) (Nat.pow_dvd_pow p4 hl)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j))
              (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj))
          have h2 : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ a3 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp4_p.pos l))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hl))
      have hDel_le : Δ ≤ (∑ d ∈ A3, d) - 1701 := by
        have htot : ∑ d ∈ n.divisors, d = (∑ d ∈ A3, d) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by
          rw [hA3_sum, hA2_sum, hA1_sum, hA0_sum, hsig_eq, ← hS0_sig]; ring
        have hq_le : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) + 1701 ≤ 2 * n := by
          have hstep : sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
            clear * - hsq; omega
          have hm := Nat.mul_le_mul_left d1 hstep
          have h1 : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) + d1 ≤ 2 * n := by
            rw [hn_d1]; clear * - hm; linarith
          clear * - h1 hd1_ge; omega
        dsimp only [Δ]; clear * - htot hq_le; omega
      obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big (by rw [← hA3_sum]; exact hDel_le)
      exact ⟨T, Finset.Subset.trans hT hA3_sub_n, hs⟩
    · have hcases : (6 ≤ Δ ∧ Δ ≤ 306) ∨ (318 ≤ Δ ∧ Δ ≤ 762) ∨ (Δ = 774) ∨
          (786 ≤ Δ ∧ Δ ≤ 1230) ∨ (1242 ≤ Δ ∧ Δ ≤ 1686) ∨ (1698 ≤ Δ ∧ Δ ≤ 1698) := by
        clear * - hDel_big hDel_mod12; omega
      rcases hcases with hc | hc | hD | hc | hc | hc
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsm1
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) (by omega)) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsm2
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsm1
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
        have hhi : 306 ≤ iv.2 := of_decide_eq_true hcond.2
        by_cases hp2_big : 479 ≤ p2
        · obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo (by clear * - hp2_lt hD; omega)) (le_trans (by clear * - hp2_big hD; omega) hhi)
          have hp2_notMem : p2 ∉ T := fun hmem => hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
          have hp2_prop : p2 ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors]
            have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _
            refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
            have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              le_trans hp2_le_pow (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3)) (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4)))
            have h2 : 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) ≤ d1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
              Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
            rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
          refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
          rw [Finset.sum_insert hp2_notMem, hs]; clear * - hp2_lt hD; omega
        · have hp3_479 : 479 ≤ p3 := by
            by_contra hlt
            have h1 : 469 ≤ p3 := hp3_lo
            have h2 : p3 ≤ 478 := by omega
            clear * - hp3_p h1 h2; interval_cases p3 <;> norm_num at hp3_p
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3) (le_trans hlo (by clear * - hp3_lt hD; omega)) (le_trans (by clear * - hp3_479 hD; omega) hhi)
          have hp3_notMem : p3 ∉ T := fun hmem => hndvd_d1_p3 (hA0_div p3 (hT hmem)).1
          have hp3_prop : p3 ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors]
            have hp3_dvd : p3 ∣ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p3 (by clear * - ha3_pos; omega)) _) _
            refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp3_dvd d1), ?_⟩
            have hq_ge : p3 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              le_trans hp3_le_pow (le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp2_p.pos a2))
                (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4)))
            have h2 : 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) ≤ d1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
              Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
            rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
          refine ⟨insert p3 T, Finset.insert_subset hp3_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
          rw [Finset.sum_insert hp3_notMem, hs]; clear * - hp3_lt hD; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsm3
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsm4
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsm5
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans (of_decide_eq_true hcond.1) hc.1) (le_trans hc.2 (of_decide_eq_true hcond.2))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hs⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Box461x463

end Erdos470Boxes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 :=
  Erdos470Boxes.Box461x463.box
