import OMAStatements.S_mo_236203

open OMA.S_mo_236203

private def occ (f : ℕ → ℕ) (m v : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun x => f x = v)).card

private lemma pos_eq_occ (f : ℕ → ℕ) (n : ℕ) : Pos f n = occ f n (f n) := rfl

private lemma occ_mono (f : ℕ → ℕ) {m1 m2 : ℕ} (h : m1 ≤ m2) (v : ℕ) :
    occ f m1 v ≤ occ f m2 v := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, le_trans hx.1.2 h⟩, hx.2⟩

private lemma pos_pos_of_ge_one (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Pos f n := by
  apply Finset.card_pos.mpr
  refine ⟨n, ?_⟩
  simp [hn]

private lemma pos_lt_of_lt_of_eq (f : ℕ → ℕ) {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (heq : f x = f y) : Pos f x < Pos f y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, by omega⟩, hz.2.trans heq⟩
  · intro hEq
    have hy : y ∈ (Finset.Icc 1 y).filter (fun z => f z = f y) := by
      simp [(by omega : 1 ≤ y)]
    rw [← hEq] at hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy
    omega

private lemma exists_pos_eq (f : ℕ → ℕ) (n v k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ occ f n v) :
    ∃ x ∈ Finset.Icc 1 n, f x = v ∧ Pos f x = k := by
  induction n with
  | zero =>
    simp [occ] at hkle
    omega
  | succ n ih =>
    by_cases hfn : f (n + 1) = v
    · have hocc : occ f (n + 1) v = occ f n v + 1 := by
        unfold occ
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.filter_insert, if_pos hfn,
          Finset.card_insert_of_notMem (by simp)]
      by_cases hkeq : k = occ f (n + 1) v
      · refine ⟨n + 1, by simp, hfn, ?_⟩
        rw [pos_eq_occ, hfn, hkeq]
      · obtain ⟨x, hx, hfx, hpx⟩ := ih (by omega)
        exact ⟨x, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩, hfx, hpx⟩
    · have hocc : occ f (n + 1) v = occ f n v := by
        unfold occ
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.filter_insert, if_neg hfn]
      obtain ⟨x, hx, hfx, hpx⟩ := ih (by omega)
      exact ⟨x, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩, hfx, hpx⟩

private def atLeast (f : ℕ → ℕ) (m k : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 m).image f).filter (fun v => k ≤ occ f m v)

private lemma occ_pos_eq_card_atLeast (f : ℕ → ℕ) (m k : ℕ) (hk : 1 ≤ k) :
    occ (Pos f) m k = (atLeast f m k).card := by
  unfold occ
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [atLeast, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rw [← hx.2, pos_eq_occ]
    exact occ_mono f hx.1.2 (f x)
  · intro x hx y hy hfeq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pos_lt_of_lt_of_eq f hx.1.1 hlt hfeq
      omega
    · have := pos_lt_of_lt_of_eq f hy.1.1 hgt hfeq.symm
      omega
  · intro v hv
    simp only [atLeast, Finset.mem_filter] at hv
    obtain ⟨x, hx, hfx, hpx⟩ := exists_pos_eq f m v k hk hv.2
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩, hfx⟩

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  let g := Pos f
  let h := Pos g
  change ((Finset.Icc 1 n).filter (fun x => h x = h n)).card = g n
  have hgn_pos : 1 ≤ g n := pos_pos_of_ge_one f hn
  have hcard_Icc : (Finset.Icc 1 (g n)).card = g n := by simp
  rw [← hcard_Icc]
  refine Finset.card_bij (fun x _ => g x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    refine ⟨pos_pos_of_ge_one f hx.1.1, ?_⟩
    by_contra hgt
    push Not at hgt
    have hx_eq : h x = (atLeast f x (g x)).card :=
      occ_pos_eq_card_atLeast f x (g x) (pos_pos_of_ge_one f hx.1.1)
    have hn_eq : h n = (atLeast f n (g n)).card :=
      occ_pos_eq_card_atLeast f n (g n) hgn_pos
    have hssub : atLeast f x (g x) ⊂ atLeast f n (g n) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [atLeast, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hv ⊢
        rcases hv.1 with ⟨y, hy, rfl⟩
        refine ⟨⟨y, ⟨hy.1, le_trans hy.2 hx.1.2⟩, rfl⟩, ?_⟩
        exact le_trans (by omega) (le_trans hv.2 (occ_mono f hx.1.2 (f y)))
      · intro heq
        have hfn_mem : f n ∈ atLeast f n (g n) := by
          simp only [atLeast, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
          exact ⟨⟨n, ⟨hn, le_rfl⟩, rfl⟩, le_rfl⟩
        rw [← heq] at hfn_mem
        simp only [atLeast, Finset.mem_filter] at hfn_mem
        have hle : occ f x (f n) ≤ occ f n (f n) := occ_mono f hx.1.2 (f n)
        have : occ f n (f n) = g n := rfl
        omega
    have hlt := Finset.card_lt_card hssub
    omega
  · intro x hx y hy hgxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pos_lt_of_lt_of_eq g hx.1.1 hlt hgxy
      change h x < h y at this
      omega
    · have := pos_lt_of_lt_of_eq g hy.1.1 hgt hgxy.symm
      change h y < h x at this
      omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hhn_pos : 1 ≤ h n := pos_pos_of_ge_one g hn
    have hsub : atLeast f n (g n) ⊆ atLeast f n k := by
      intro v hv
      simp only [atLeast, Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, le_trans hk.2 hv.2⟩
    have hle : h n ≤ occ g n k := by
      change Pos g n ≤ occ g n k
      rw [pos_eq_occ, occ_pos_eq_card_atLeast f n (g n) hgn_pos,
        occ_pos_eq_card_atLeast f n k hk.1]
      exact Finset.card_le_card hsub
    obtain ⟨x, hx, hgx, hpx⟩ := exists_pos_eq g n k (h n) hhn_pos hle
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩, hgx⟩
