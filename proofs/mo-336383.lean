import OMAStatements.S_mo_336383

open OMA.S_mo_336383

private def blocks (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.Icc 1 k).filter (fun p => p.1 < p.2)

private lemma card_blocks (k : ℕ) : (blocks k).card = k * (k + 1) / 2 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hsplit : blocks (m + 1) = blocks m ∪ (Finset.range (m + 1)).image (fun i => (i, m + 1)) := by
      ext ⟨i, j⟩
      simp only [blocks, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj1, hjm⟩, hij⟩
        by_cases h : j = m + 1
        · right; exact ⟨i, hi, rfl, h.symm⟩
        · left; exact ⟨⟨by omega, hj1, by omega⟩, hij⟩
      · rintro (⟨⟨hi, hj1, hjm⟩, hij⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, hj1, by omega⟩, hij⟩
        · exact ⟨⟨hi', by omega, le_rfl⟩, hi'⟩
    have hdisj : Disjoint (blocks m) ((Finset.range (m + 1)).image (fun i => (i, m + 1))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      obtain ⟨_, _, _, rfl⟩ := h2
      omega
    have himg : ((Finset.range (m + 1)).image (fun i => (i, m + 1))).card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, himg]
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma good_le_blocks {k n : ℕ} {A : List ℕ} (hlen : A.length = k) (hgood : Good n A) :
    n ≤ k * (k + 1) / 2 := by
  have hsub : Finset.Icc 1 n ⊆ (blocks k).image (fun p => ((A.drop p.1).take (p.2 - p.1)).sum) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨i, j, hij, hjk, hsum⟩ := hgood m hm.1 hm.2
    rw [Finset.mem_image]
    refine ⟨(i, j), ?_, hsum⟩
    simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hle := le_trans hcard Finset.card_image_le
  rw [card_blocks] at hle
  omega

private lemma not_achievable_4_10 : ¬ Achievable 4 10 := by
  rintro ⟨A, hlen, hpos, hgood⟩
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hc : 0 < c := hpos c (by simp)
  have hd : 0 < d := hpos d (by simp)
  let f : ℕ × ℕ → ℕ := fun p => (([a, b, c, d].drop p.1).take (p.2 - p.1)).sum
  have hsub : Finset.Icc 1 10 ⊆ (blocks 4).image f := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨i, j, hij, hj4, hsum⟩ := hgood m hm.1 hm.2
    rw [Finset.mem_image]
    refine ⟨(i, j), ?_, hsum⟩
    simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    simp at hj4
    omega
  have hcard_eq : ((blocks 4).image f).card = (Finset.Icc 1 10).card := by
    have h1 := Finset.card_le_card hsub
    have h2 : ((blocks 4).image f).card ≤ (blocks 4).card := Finset.card_image_le
    rw [card_blocks] at h2
    have h10 : (Finset.Icc 1 10).card = 10 := by decide
    omega
  have himg_eq : (blocks 4).image f = Finset.Icc 1 10 :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum_mem : a + b + c + d ∈ Finset.Icc 1 10 := by
    rw [← himg_eq, Finset.mem_image]
    refine ⟨(0, 4), by decide, ?_⟩
    simp [f]; omega
  rw [Finset.mem_Icc] at hsum_mem
  have hno : ∀ a ∈ Finset.Icc 1 7, ∀ b ∈ Finset.Icc 1 7, ∀ c ∈ Finset.Icc 1 7, ∀ d ∈ Finset.Icc 1 7,
      a + b + c + d ≤ 10 →
      ((blocks 4).image (fun p => (([a, b, c, d].drop p.1).take (p.2 - p.1)).sum)) ≠ Finset.Icc 1 10 := by
    decide +kernel
  exact hno a (Finset.mem_Icc.mpr ⟨ha, by omega⟩) b (Finset.mem_Icc.mpr ⟨hb, by omega⟩)
    c (Finset.mem_Icc.mpr ⟨hc, by omega⟩) d (Finset.mem_Icc.mpr ⟨hd, by omega⟩) hsum_mem.2 himg_eq

theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨[1], rfl, by decide, fun m hm1 hm2 => by
      have : m = 1 := by omega
      subst this; exact ⟨0, 1, by omega, by simp, rfl⟩⟩
  · rintro n ⟨A, hlen, _, hgood⟩; exact good_le_blocks hlen hgood
  · exact ⟨[1, 2], rfl, by decide, fun m hm1 hm2 => by
      interval_cases m
      · exact ⟨0, 1, by omega, by simp, rfl⟩
      · exact ⟨1, 2, by omega, by simp, rfl⟩
      · exact ⟨0, 2, by omega, by simp, rfl⟩⟩
  · rintro n ⟨A, hlen, _, hgood⟩; exact good_le_blocks hlen hgood
  · exact ⟨[1, 3, 2], rfl, by decide, fun m hm1 hm2 => by
      interval_cases m
      · exact ⟨0, 1, by omega, by simp, rfl⟩
      · exact ⟨2, 3, by omega, by simp, rfl⟩
      · exact ⟨1, 2, by omega, by simp, rfl⟩
      · exact ⟨0, 2, by omega, by simp, rfl⟩
      · exact ⟨1, 3, by omega, by simp, rfl⟩
      · exact ⟨0, 3, by omega, by simp, rfl⟩⟩
  · rintro n ⟨A, hlen, _, hgood⟩; exact good_le_blocks hlen hgood
  · exact ⟨[1, 1, 4, 3], rfl, by decide, fun m hm1 hm2 => by
      interval_cases m
      · exact ⟨0, 1, by omega, by simp, rfl⟩
      · exact ⟨0, 2, by omega, by simp, rfl⟩
      · exact ⟨3, 4, by omega, by simp, rfl⟩
      · exact ⟨2, 3, by omega, by simp, rfl⟩
      · exact ⟨1, 3, by omega, by simp, rfl⟩
      · exact ⟨0, 3, by omega, by simp, rfl⟩
      · exact ⟨2, 4, by omega, by simp, rfl⟩
      · exact ⟨1, 4, by omega, by simp, rfl⟩
      · exact ⟨0, 4, by omega, by simp, rfl⟩⟩
  · rintro n ⟨A, hlen, hpos, hgood⟩
    by_contra hgt; push Not at hgt
    exact not_achievable_4_10 ⟨A, hlen, hpos, fun m hm1 hm10 => hgood m hm1 (by omega)⟩
