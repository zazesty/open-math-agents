import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R4.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R3.H2.R1
-- Credit: @zazesty

namespace OMA_Erdos101_R4_H2_R3_H2_R1_H1

open scoped Classical Finset

private noncomputable def takeBlock (w : ℝ → ℕ) (τ : ℝ) : ℕ → List ℝ → List ℝ × List ℝ
  | _, [] => ([], [])
  | acc, y :: ys =>
    if ((acc + w y : ℕ) : ℝ) ≤ τ then
      let p := takeBlock w τ (acc + w y) ys
      (y :: p.1, p.2)
    else
      ([], y :: ys)

private lemma takeBlock_append (w : ℝ → ℕ) (τ : ℝ) :
    ∀ (acc : ℕ) (xs : List ℝ), (takeBlock w τ acc xs).1 ++ (takeBlock w τ acc xs).2 = xs := by
  intro acc xs
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih =>
    simp only [takeBlock]
    split_ifs
    · simp only [List.cons_append]
      exact congrArg (List.cons y) (ih (acc + w y))
    · rfl

private lemma takeBlock_snd_length_le (w : ℝ → ℕ) (τ : ℝ) (acc : ℕ) (xs : List ℝ) :
    (takeBlock w τ acc xs).2.length ≤ xs.length := by
  have h := congrArg List.length (takeBlock_append w τ acc xs)
  rw [List.length_append] at h
  omega

private lemma takeBlock_sum_le (w : ℝ → ℕ) (τ : ℝ) :
    ∀ (acc : ℕ) (xs : List ℝ), (takeBlock w τ acc xs).1 ≠ [] →
      ((acc + ((takeBlock w τ acc xs).1.map w).sum : ℕ) : ℝ) ≤ τ := by
  intro acc xs
  induction xs generalizing acc with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
    simp only [takeBlock]
    split_ifs with hle
    · intro _
      by_cases h1 : (takeBlock w τ (acc + w y) ys).1 = []
      · simp [h1, hle]
      · have ih1 := ih (acc + w y) h1
        simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using ih1
    · intro h; exact absurd rfl h

private lemma takeBlock_gt_of_rem_cons (w : ℝ → ℕ) (τ : ℝ) :
    ∀ (acc : ℕ) (xs : List ℝ) (y : ℝ) (ys : List ℝ),
      (takeBlock w τ acc xs).2 = y :: ys →
      τ < ((acc + ((takeBlock w τ acc xs).1.map w).sum + w y : ℕ) : ℝ) := by
  intro acc xs
  induction xs generalizing acc with
  | nil =>
    intro y ys h
    simp [takeBlock] at h
  | cons z zs ih =>
    intro y ys h
    simp only [takeBlock] at h ⊢
    split_ifs with hle
    · rw [if_pos hle] at h
      have ih1 := ih (acc + w z) y ys h
      simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using ih1
    · rw [if_neg hle] at h
      injection h with hzy _
      subst hzy
      push Not at hle
      simpa using hle

private noncomputable def greedyBlocks (w : ℝ → ℕ) (τ : ℝ) : List ℝ → List (List ℝ)
  | [] => []
  | r :: rest =>
    let p := takeBlock w τ (w r) rest
    (r :: p.1) :: greedyBlocks w τ p.2
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (takeBlock_snd_length_le w τ (w r) rest)

private lemma greedyBlocks_flatten (w : ℝ → ℕ) (τ : ℝ) :
    ∀ xs : List ℝ, (greedyBlocks w τ xs).flatten = xs := by
  intro xs
  induction xs using greedyBlocks.induct w τ with
  | case1 => simp [greedyBlocks]
  | case2 r rest ih =>
    rw [greedyBlocks, List.flatten_cons]
    dsimp only
    rw [ih, List.cons_append, takeBlock_append]

private lemma greedyBlocks_mem_ne_nil (w : ℝ → ℕ) (τ : ℝ) :
    ∀ (xs : List ℝ) (B : List ℝ), B ∈ greedyBlocks w τ xs → B ≠ [] := by
  intro xs
  induction xs using greedyBlocks.induct w τ with
  | case1 => intro B hB; simp [greedyBlocks] at hB
  | case2 r rest ih =>
    intro B hB
    rw [greedyBlocks] at hB
    simp only [List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact List.cons_ne_nil _ _
    · exact ih B hB

private lemma greedyBlocks_nonsingleton_weight_le (w : ℝ → ℕ) (τ : ℝ) :
    ∀ (xs : List ℝ) (B : List ℝ), B ∈ greedyBlocks w τ xs → 2 ≤ B.length →
      (((B.map w).sum : ℕ) : ℝ) ≤ τ := by
  intro xs
  induction xs using greedyBlocks.induct w τ with
  | case1 => intro B hB; simp [greedyBlocks] at hB
  | case2 r rest ih =>
    intro B hB hlen
    rw [greedyBlocks] at hB
    simp only [List.mem_cons] at hB
    rcases hB with rfl | hB
    · have hne : (takeBlock w τ (w r) rest).1 ≠ [] := by
        intro h0
        simp [h0] at hlen
      have hle := takeBlock_sum_le w τ (w r) rest hne
      simpa [List.map_cons, List.sum_cons] using hle
    · exact ih B hB hlen

private lemma greedyBlocks_pair_weight_gt (w : ℝ → ℕ) (τ : ℝ) :
    ∀ (xs : List ℝ) (i : ℕ) (hi : i + 1 < (greedyBlocks w τ xs).length),
      τ < ((((greedyBlocks w τ xs)[i]'(by omega)).map w).sum +
        (((greedyBlocks w τ xs)[i + 1]'hi).map w).sum : ℕ) := by
  intro xs
  induction xs using greedyBlocks.induct w τ with
  | case1 => intro i hi; simp [greedyBlocks] at hi
  | case2 r rest ih =>
    intro i hi
    cases i with
    | zero =>
      have hrem_ne : (takeBlock w τ (w r) rest).2 ≠ [] := by
        intro h0
        rw [greedyBlocks] at hi
        dsimp only at hi
        rw [h0, greedyBlocks] at hi
        simp at hi
      obtain ⟨y, ys, hrem⟩ := List.exists_cons_of_ne_nil hrem_ne
      have hgt := takeBlock_gt_of_rem_cons w τ (w r) rest y ys hrem
      have h0eq : (greedyBlocks w τ (r :: rest))[0]'(by omega) =
          r :: (takeBlock w τ (w r) rest).1 := by
        simp [greedyBlocks]
      have h1eq : (greedyBlocks w τ (r :: rest))[1]'hi =
          y :: (takeBlock w τ (w y) ys).1 := by
        rw [greedyBlocks]
        dsimp only
        rw [hrem, greedyBlocks]
        rfl
      rw [h0eq, h1eq]
      simp only [List.map_cons, List.sum_cons]
      have hle_nat : w r + ((takeBlock w τ (w r) rest).1.map w).sum + w y ≤
          w r + ((takeBlock w τ (w r) rest).1.map w).sum +
            (w y + ((takeBlock w τ (w y) ys).1.map w).sum) := by omega
      have hle_r : ((w r + ((takeBlock w τ (w r) rest).1.map w).sum + w y : ℕ) : ℝ) ≤
          ((w r + ((takeBlock w τ (w r) rest).1.map w).sum +
            (w y + ((takeBlock w τ (w y) ys).1.map w).sum) : ℕ) : ℝ) := by exact_mod_cast hle_nat
      exact lt_of_lt_of_le hgt hle_r
    | succ k =>
      have hi' : k + 1 < (greedyBlocks w τ (takeBlock w τ (w r) rest).2).length := by
        rw [greedyBlocks] at hi
        simpa using hi
      have h1 := ih k hi'
      have heq1 : (greedyBlocks w τ (r :: rest))[k + 1]'(by omega) =
          (greedyBlocks w τ (takeBlock w τ (w r) rest).2)[k]'(by omega) := by
        rw [greedyBlocks]; rfl
      have heq2 : (greedyBlocks w τ (r :: rest))[k + 2]'hi =
          (greedyBlocks w τ (takeBlock w τ (w r) rest).2)[k + 1]'hi' := by
        rw [greedyBlocks]; rfl
      rw [heq1, heq2]
      exact h1

private lemma blocks_len_bound (τ : ℝ) (hτ : 0 < τ) :
    ∀ (L : List ℕ), (∀ i (hi : i + 1 < L.length), τ < ((L[i]'(by omega) + L[i + 1]'hi : ℕ) : ℝ)) →
      ((L.length / 2 : ℕ) : ℝ) * τ ≤ (L.sum : ℝ) := by
  intro L
  match L with
  | [] => intro _; simp
  | [a] => intro _; simp
  | a :: b :: rest =>
    intro hpair
    have h0 := hpair 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    have hrest : ∀ i (hi : i + 1 < rest.length),
        τ < ((rest[i]'(by omega) + rest[i + 1]'hi : ℕ) : ℝ) := by
      intro i hi
      have h := hpair (i + 2) (by simp; omega)
      simpa using h
    have ih := blocks_len_bound τ hτ rest hrest
    have hlen : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by
      simp only [List.length_cons]
      omega
    rw [hlen, List.sum_cons, List.sum_cons]
    push_cast
    push_cast at h0
    linarith

private lemma pairwise_flatten_lt :
    ∀ (Bs : List (List ℝ)), Bs.flatten.Pairwise (· < ·) →
      ∀ (i j : ℕ) (hi : i < Bs.length) (hj : j < Bs.length), i < j →
        ∀ a ∈ Bs[i], ∀ b ∈ Bs[j], a < b := by
  intro Bs
  induction Bs with
  | nil => intro _ i j hi; simp at hi
  | cons B rest ih =>
    intro hpw i j hi hj hij a ha b hb
    rw [List.flatten_cons, List.pairwise_append] at hpw
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have haB : a ∈ B := by simpa using ha
        have hbR : b ∈ rest.flatten := by
          rw [List.mem_flatten]
          exact ⟨rest[j']'(by simpa using hj), List.getElem_mem _, by simpa using hb⟩
        exact hpw.2.2 a haB b hbR
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih hpw.2.1 i' j' (by simpa using hi) (by simpa using hj) (by omega)
          a (by simpa using ha) b (by simpa using hb)

private lemma pairwise_in_block :
    ∀ (Bs : List (List ℝ)), Bs.flatten.Pairwise (· < ·) →
      ∀ (i : ℕ) (hi : i < Bs.length), Bs[i].Pairwise (· < ·) := by
  intro Bs
  induction Bs with
  | nil => intro _ i hi; simp at hi
  | cons B rest ih =>
    intro hpw i hi
    rw [List.flatten_cons, List.pairwise_append] at hpw
    cases i with
    | zero => simpa using hpw.1
    | succ i' => simpa using ih hpw.2.1 i' (by simpa using hi)

private lemma head_le_of_pairwise_lt :
    ∀ (B : List ℝ) (hB : B ≠ []), B.Pairwise (· < ·) →
      ∀ y ∈ B, B.head hB ≤ y := by
  intro B hB hpw y hy
  cases B with
  | nil => exact absurd rfl hB
  | cons a rest =>
    rw [List.pairwise_cons] at hpw
    simp only [List.head_cons]
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · exact (hpw.1 y hy).le

private lemma le_getLast_of_pairwise_lt :
    ∀ (B : List ℝ) (hB : B ≠ []), B.Pairwise (· < ·) →
      ∀ y ∈ B, y ≤ B.getLast hB := by
  intro B
  induction B with
  | nil => intro hB; exact absurd rfl hB
  | cons a rest ih =>
    intro hB hpw y hy
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hy
      subst hy
      simp
    | cons b rest' =>
      rw [List.pairwise_cons] at hpw
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne]
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact (hpw.1 (b :: rest').getLast (List.getLast_mem hne)).le
      · exact ih hne hpw.2 y hy

private lemma card_filter_pair_le {α : Type} {V : Finset α} {Q : Finset (α × α × α × α)}
    {f : α × α × α × α → α × α} (hinj : Set.InjOn f (Q : Set _))
    {W : Finset α} (hsub : ∀ q ∈ Q, (q ∈ Q.filter (fun q => (f q).1 ∈ W ∧ (f q).2 ∈ W)) →
      f q ∈ W ×ˢ W) :
    (Q.filter (fun q => (f q).1 ∈ W ∧ (f q).2 ∈ W)).card ≤ W.card * W.card := by
  let S := Q.filter (fun q => (f q).1 ∈ W ∧ (f q).2 ∈ W)
  have hinjS : Set.InjOn f (S : Set _) := hinj.mono (by
    intro q hq; exact (Finset.mem_filter.mp hq).1)
  rw [← Finset.card_image_of_injOn hinjS]
  have himg : S.image f ⊆ W ×ˢ W := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hsub q (Finset.mem_filter.mp hq).1 hq
  exact (Finset.card_le_card himg).trans (by rw [Finset.card_product])

private lemma sum_fibers_eq_card {α : Type} (x : α → ℝ) (V : Finset α)
    (L : List ℝ) (hLnodup : L.Nodup) :
    (L.map (fun r => (V.filter (fun v => x v = r)).card)).sum =
      (V.filter (fun v => x v ∈ L)).card := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hLnodup
    rw [List.map_cons, List.sum_cons, ih hLnodup.2]
    have hdisj : Disjoint (V.filter (fun v => x v = a)) (V.filter (fun v => x v ∈ rest)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      rw [h1] at h2
      exact hLnodup.1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
    tauto

private lemma sum_blocks_weight_eq {α : Type} (x : α → ℝ) (V : Finset α)
    (Bs : List (List ℝ)) :
    (Bs.map (fun B => (B.map (fun r => (V.filter (fun v => x v = r)).card)).sum)).sum =
      (Bs.flatten.map (fun r => (V.filter (fun v => x v = r)).card)).sum := by
  induction Bs with
  | nil => simp
  | cons B rest ih =>
    simp [List.flatten_cons, List.map_append, List.sum_append, ih]

private lemma sum_fin_getElem {β : Type*} (l : List β) (f : β → ℕ) :
    (∑ i : Fin l.length, f l[i.val]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

end OMA_Erdos101_R4_H2_R3_H2_R1_H1

open scoped Classical Finset
open OMA_Erdos101_R4_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1.H1 := by
  intro c hc
  let Mbound : ℕ := 2 * (Nat.ceil (6 / c) + 1) + 1
  have hMpos : 0 < Mbound := by positivity
  let δ : ℝ := c / (2 * ((Mbound : ℝ) ^ 4))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, 1, ?_⟩
  intro α x V Q hV1 hQcard hQprop hinj1 hinj2 hinj3
  have hVpos_nat : 0 < V.card := by omega
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos_nat
  let τ : ℝ := (c / 6) * (V.card : ℝ)
  have hτ : 0 < τ := by positivity
  let w : ℝ → ℕ := fun r => (V.filter (fun v => x v = r)).card
  let Xfin : Finset ℝ := V.image x
  let L : List ℝ := Xfin.sort (· ≤ ·)
  have hLnodup : L.Nodup := Finset.sort_nodup Xfin (· ≤ ·)
  have hLpw : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Xfin (· ≤ ·)).and hLnodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hLmem : ∀ r : ℝ, r ∈ L ↔ r ∈ Xfin := fun r => Finset.mem_sort (· ≤ ·)
  let Bs : List (List ℝ) := greedyBlocks w τ L
  have hflat : Bs.flatten = L := greedyBlocks_flatten w τ L
  have hBs_pw : Bs.flatten.Pairwise (· < ·) := hflat ▸ hLpw
  have hBs_nodup : Bs.flatten.Nodup := hflat ▸ hLnodup
  have hsum_all : (Bs.map (fun B => (B.map w).sum)).sum = V.card := by
    rw [sum_blocks_weight_eq, hflat, sum_fibers_eq_card x V L hLnodup]
    have hflt : V.filter (fun v => x v ∈ L) = V := by
      ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hv
      exact (hLmem (x v)).mpr (Finset.mem_image_of_mem x hv)
    rw [hflt]
  have hBs_len_le : Bs.length ≤ Mbound := by
    have hpair : ∀ i (hi : i + 1 < (Bs.map (fun B => (B.map w).sum)).length),
        τ < (((Bs.map (fun B => (B.map w).sum))[i]'(by omega) +
              (Bs.map (fun B => (B.map w).sum))[i + 1]'hi : ℕ) : ℝ) := by
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact greedyBlocks_pair_weight_gt w τ L i hi
    have hlb := blocks_len_bound τ hτ (Bs.map (fun B => (B.map w).sum)) hpair
    simp only [List.length_map] at hlb
    rw [hsum_all] at hlb
    have hdiv : ((Bs.length / 2 : ℕ) : ℝ) ≤ 6 / c := by
      have h1 : ((Bs.length / 2 : ℕ) : ℝ) * ((c / 6) * (V.card : ℝ)) ≤ (V.card : ℝ) := hlb
      have h2 : ((Bs.length / 2 : ℕ) : ℝ) * (c / 6) ≤ 1 := by
        nlinarith
      rw [le_div_iff₀ hc]
      linarith
    have hceil : Bs.length / 2 ≤ Nat.ceil (6 / c) := by
      exact_mod_cast hdiv.trans (Nat.le_ceil (6 / c))
    omega
  have hblk_exists : ∀ v ∈ V, ∃ i : Fin Bs.length, x v ∈ Bs[i.val] := by
    intro v hv
    have hxL : x v ∈ Bs.flatten := hflat.symm ▸ (hLmem (x v)).mpr (Finset.mem_image_of_mem x hv)
    obtain ⟨B, hBmem, hxB⟩ := List.mem_flatten.mp hxL
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hBmem
    exact ⟨i, by simpa [← hi] using hxB⟩
  have hBs_pos : 0 < Bs.length := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hVpos_nat
    obtain ⟨i, _⟩ := hblk_exists v hv
    exact i.pos.trans_le' (Nat.zero_le _)
  let idx : α → Fin Bs.length := fun v =>
    if hv : v ∈ V then (hblk_exists v hv).choose else ⟨0, hBs_pos⟩
  have hidx_mem : ∀ v ∈ V, x v ∈ Bs[(idx v).val] := by
    intro v hv
    simpa [idx, hv] using (hblk_exists v hv).choose_spec
  have hidx_mono : ∀ u ∈ V, ∀ v ∈ V, x u < x v → (idx u).val ≤ (idx v).val := by
    intro u hu v hv hlt
    by_contra hgt
    push Not at hgt
    have hrev := pairwise_flatten_lt Bs hBs_pw (idx v).val (idx u).val (idx v).isLt (idx u).isLt
      hgt (x v) (hidx_mem v hv) (x u) (hidx_mem u hu)
    linarith
  have hidx_eq_nonsingleton : ∀ u ∈ V, ∀ v ∈ V, x u < x v → idx u = idx v →
      2 ≤ (Bs[(idx u).val]).length := by
    intro u hu v hv hlt heq
    have h1 : x u ∈ Bs[(idx u).val] := hidx_mem u hu
    have h2 : x v ∈ Bs[(idx u).val] := heq ▸ hidx_mem v hv
    have hne : x u ≠ x v := hlt.ne
    cases hB : Bs[(idx u).val] with
    | nil => simp [hB] at h1
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hB] at h1 h2
        simp only [List.mem_singleton] at h1 h2
        exact absurd (h1.trans h2.symm) hne
      | cons b rest' => simp
  let Vblk : Fin Bs.length → Finset α := fun i => V.filter (fun v => x v ∈ Bs[i.val])
  have hVblk_card : ∀ i : Fin Bs.length, (Vblk i).card = (Bs[i.val].map w).sum := by
    intro i
    have hnodup_i : Bs[i.val].Nodup :=
      (pairwise_in_block Bs hBs_pw i.val i.isLt).imp (fun h => h.ne)
    exact (sum_fibers_eq_card x V Bs[i.val] hnodup_i).symm
  let LightIdx : Finset (Fin Bs.length) := Finset.univ.filter (fun i => 2 ≤ Bs[i.val].length)
  let Qbad : Finset (α × α × α × α) :=
    Q.filter (fun q => idx q.1 = idx q.2.1 ∨ idx q.2.1 = idx q.2.2.1 ∨ idx q.2.2.1 = idx q.2.2.2)
  let Q1 (i : Fin Bs.length) : Finset (α × α × α × α) :=
    Q.filter (fun q => q.1 ∈ Vblk i ∧ q.2.1 ∈ Vblk i)
  let Q2 (i : Fin Bs.length) : Finset (α × α × α × α) :=
    Q.filter (fun q => q.2.1 ∈ Vblk i ∧ q.2.2.1 ∈ Vblk i)
  let Q3 (i : Fin Bs.length) : Finset (α × α × α × α) :=
    Q.filter (fun q => q.2.2.1 ∈ Vblk i ∧ q.2.2.2 ∈ Vblk i)
  have hQbad_sub : Qbad ⊆ LightIdx.biUnion (fun i => Q1 i ∪ Q2 i ∪ Q3 i) := by
    intro q hq
    obtain ⟨hqQ, hdisj⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1V, h2V, h3V, h4V, h12, h23, h34⟩ := hQprop q hqQ
    rcases hdisj with heq12 | heq23 | heq34
    · have hlen := hidx_eq_nonsingleton q.1 h1V q.2.1 h2V h12 heq12
      refine Finset.mem_biUnion.mpr ⟨idx q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlen⟩, ?_⟩
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_filter.mpr ⟨hqQ,
        Finset.mem_filter.mpr ⟨h1V, hidx_mem q.1 h1V⟩,
        Finset.mem_filter.mpr ⟨h2V, heq12 ▸ hidx_mem q.2.1 h2V⟩⟩
    · have hlen := hidx_eq_nonsingleton q.2.1 h2V q.2.2.1 h3V h23 heq23
      refine Finset.mem_biUnion.mpr ⟨idx q.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlen⟩, ?_⟩
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_filter.mpr ⟨hqQ,
        Finset.mem_filter.mpr ⟨h2V, hidx_mem q.2.1 h2V⟩,
        Finset.mem_filter.mpr ⟨h3V, heq23 ▸ hidx_mem q.2.2.1 h3V⟩⟩
    · have hlen := hidx_eq_nonsingleton q.2.2.1 h3V q.2.2.2 h4V h34 heq34
      refine Finset.mem_biUnion.mpr ⟨idx q.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlen⟩, ?_⟩
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_filter.mpr ⟨hqQ,
        Finset.mem_filter.mpr ⟨h3V, hidx_mem q.2.2.1 h3V⟩,
        Finset.mem_filter.mpr ⟨h4V, heq34 ▸ hidx_mem q.2.2.2 h4V⟩⟩
  have hQbad_card_nat : Qbad.card ≤ ∑ i ∈ LightIdx, 3 * ((Vblk i).card * (Vblk i).card) := by
    calc Qbad.card
        ≤ (LightIdx.biUnion (fun i => Q1 i ∪ Q2 i ∪ Q3 i)).card := Finset.card_le_card hQbad_sub
      _ ≤ ∑ i ∈ LightIdx, (Q1 i ∪ Q2 i ∪ Q3 i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ LightIdx, 3 * ((Vblk i).card * (Vblk i).card) := by
          apply Finset.sum_le_sum
          intro i _
          have c1 : (Q1 i).card ≤ (Vblk i).card * (Vblk i).card :=
            card_filter_pair_le hinj1 (fun q _ hq => Finset.mem_product.mpr (Finset.mem_filter.mp hq).2)
          have c2 : (Q2 i).card ≤ (Vblk i).card * (Vblk i).card :=
            card_filter_pair_le hinj2 (fun q _ hq => Finset.mem_product.mpr (Finset.mem_filter.mp hq).2)
          have c3 : (Q3 i).card ≤ (Vblk i).card * (Vblk i).card :=
            card_filter_pair_le hinj3 (fun q _ hq => Finset.mem_product.mpr (Finset.mem_filter.mp hq).2)
          have cu1 := Finset.card_union_le (Q1 i ∪ Q2 i) (Q3 i)
          have cu2 := Finset.card_union_le (Q1 i) (Q2 i)
          omega
  have hsum_Vblk_le : ∑ i ∈ LightIdx, (Vblk i).card ≤ V.card := by
    calc ∑ i ∈ LightIdx, (Vblk i).card
        ≤ ∑ i : Fin Bs.length, (Vblk i).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ i : Fin Bs.length, (Bs[i.val].map w).sum := by
          apply Finset.sum_congr rfl; intro i _; exact hVblk_card i
      _ = (Bs.map (fun B => (B.map w).sum)).sum :=
          sum_fin_getElem Bs (fun B => (B.map w).sum)
      _ = V.card := hsum_all
  have hQbad_real : (Qbad.card : ℝ) ≤ (c / 2) * (V.card : ℝ) ^ 2 := by
    have h1 : (Qbad.card : ℝ) ≤ ∑ i ∈ LightIdx, (3 : ℝ) * ((Vblk i).card : ℝ) * ((Vblk i).card : ℝ) := by
      have hcast : (Qbad.card : ℝ) ≤ ((∑ i ∈ LightIdx, 3 * ((Vblk i).card * (Vblk i).card) : ℕ) : ℝ) := by
        exact_mod_cast hQbad_card_nat
      simpa [Nat.cast_sum, Nat.cast_mul, mul_assoc] using hcast
    have h2 : ∑ i ∈ LightIdx, (3 : ℝ) * ((Vblk i).card : ℝ) * ((Vblk i).card : ℝ) ≤
        ∑ i ∈ LightIdx, (3 * τ) * ((Vblk i).card : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlen : 2 ≤ Bs[i.val].length := (Finset.mem_filter.mp hi).2
      have hwt : ((Vblk i).card : ℝ) ≤ τ := by
        rw [hVblk_card i]
        exact greedyBlocks_nonsingleton_weight_le w τ L Bs[i.val] (List.getElem_mem _) hlen
      have hnn : (0 : ℝ) ≤ ((Vblk i).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : ∑ i ∈ LightIdx, (3 * τ) * ((Vblk i).card : ℝ) ≤ (3 * τ) * (V.card : ℝ) := by
      rw [← Finset.mul_sum]
      have hsum_r : (∑ i ∈ LightIdx, ((Vblk i).card : ℝ)) ≤ (V.card : ℝ) := by
        exact_mod_cast hsum_Vblk_le
      nlinarith
    have h4 : (3 * τ) * (V.card : ℝ) = (c / 2) * (V.card : ℝ) ^ 2 := by
      dsimp only [τ]; ring
    linarith
  let Qgood : Finset (α × α × α × α) := Q \ Qbad
  have hQgood_real : (c / 2) * (V.card : ℝ) ^ 2 ≤ (Qgood.card : ℝ) := by
    have hdiff : Qgood.card + Qbad.card = Q.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hdiff_r : (Qgood.card : ℝ) + (Qbad.card : ℝ) = (Q.card : ℝ) := by exact_mod_cast hdiff
    linarith
  have hQgood_nonempty : Qgood.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hQgood_real
    have hpos : (0 : ℝ) < (c / 2) * (V.card : ℝ) ^ 2 := by positivity
    linarith
  let pat : (α × α × α × α) → (Fin Bs.length × Fin Bs.length × Fin Bs.length × Fin Bs.length) :=
    fun q => (idx q.1, idx q.2.1, idx q.2.2.1, idx q.2.2.2)
  let Pset : Finset (Fin Bs.length × Fin Bs.length × Fin Bs.length × Fin Bs.length) := Finset.univ
  have hPnonempty : Pset.Nonempty := by
    refine ⟨(⟨0, hBs_pos⟩, ⟨0, hBs_pos⟩, ⟨0, hBs_pos⟩, ⟨0, hBs_pos⟩), Finset.mem_univ _⟩
  have hPcard : Pset.card ≤ Mbound ^ 4 := by
    have h1 : Pset.card = Bs.length ^ 4 := by
      simp [Pset, pow_succ, mul_assoc]
    rw [h1]
    exact Nat.pow_le_pow_left hBs_len_le 4
  have hsum_fib : ∑ p ∈ Pset, (Qgood.filter (fun q => pat q = p)).card = Qgood.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hf : Qgood.filter (fun q => pat q ∈ Pset) = Qgood := by
      ext q; simp [Pset]
    rw [hf]
  obtain ⟨p0, _, hp0_max⟩ := Finset.exists_max_image Pset
    (fun p => (Qgood.filter (fun q => pat q = p)).card) hPnonempty
  let Q' : Finset (α × α × α × α) := Qgood.filter (fun q => pat q = p0)
  have hQgood_le : Qgood.card ≤ Mbound ^ 4 * Q'.card := by
    calc Qgood.card
        = ∑ p ∈ Pset, (Qgood.filter (fun q => pat q = p)).card := hsum_fib.symm
      _ ≤ ∑ _p ∈ Pset, Q'.card := Finset.sum_le_sum (fun p hp => hp0_max p hp)
      _ = Pset.card * Q'.card := by simp
      _ ≤ Mbound ^ 4 * Q'.card := Nat.mul_le_mul_right Q'.card hPcard
  have hQ'_real : δ * (V.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hM4pos : (0 : ℝ) < (Mbound : ℝ) ^ 4 := by positivity
    have hle : (Qgood.card : ℝ) ≤ ((Mbound : ℝ) ^ 4) * (Q'.card : ℝ) := by
      exact_mod_cast hQgood_le
    have h1 : (c / 2) * (V.card : ℝ) ^ 2 ≤ ((Mbound : ℝ) ^ 4) * (Q'.card : ℝ) :=
      hQgood_real.trans hle
    have h2 : δ * (V.card : ℝ) ^ 2 = ((c / 2) * (V.card : ℝ) ^ 2) / ((Mbound : ℝ) ^ 4) := by
      dsimp only [δ]; ring
    rw [h2, div_le_iff₀ hM4pos]
    linarith
  have hQ'_nonempty : Q'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hQ'_real
    have hpos : (0 : ℝ) < δ * (V.card : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨q0, hq0⟩ := hQ'_nonempty
  obtain ⟨hq0_good, hq0_pat⟩ := Finset.mem_filter.mp hq0
  obtain ⟨hq0_Q, hq0_nbad⟩ := Finset.mem_sdiff.mp hq0_good
  obtain ⟨h1V0, h2V0, h3V0, h4V0, h12_0, h23_0, h34_0⟩ := hQprop q0 hq0_Q
  have hne12 : idx q0.1 ≠ idx q0.2.1 := fun h =>
    hq0_nbad (Finset.mem_filter.mpr ⟨hq0_Q, Or.inl h⟩)
  have hne23 : idx q0.2.1 ≠ idx q0.2.2.1 := fun h =>
    hq0_nbad (Finset.mem_filter.mpr ⟨hq0_Q, Or.inr (Or.inl h)⟩)
  have hne34 : idx q0.2.2.1 ≠ idx q0.2.2.2 := fun h =>
    hq0_nbad (Finset.mem_filter.mpr ⟨hq0_Q, Or.inr (Or.inr h)⟩)
  have hlt12 : p0.1.val < p0.2.1.val := by
    have hle := hidx_mono q0.1 h1V0 q0.2.1 h2V0 h12_0
    have hne : (idx q0.1).val ≠ (idx q0.2.1).val := fun h => hne12 (Fin.ext h)
    have h1 : idx q0.1 = p0.1 := congrArg Prod.fst hq0_pat
    have h2 : idx q0.2.1 = p0.2.1 := congrArg (fun z => z.2.1) hq0_pat
    rw [← h1, ← h2]; omega
  have hlt23 : p0.2.1.val < p0.2.2.1.val := by
    have hle := hidx_mono q0.2.1 h2V0 q0.2.2.1 h3V0 h23_0
    have hne : (idx q0.2.1).val ≠ (idx q0.2.2.1).val := fun h => hne23 (Fin.ext h)
    have h1 : idx q0.2.1 = p0.2.1 := congrArg (fun z => z.2.1) hq0_pat
    have h2 : idx q0.2.2.1 = p0.2.2.1 := congrArg (fun z => z.2.2.1) hq0_pat
    rw [← h1, ← h2]; omega
  have hlt34 : p0.2.2.1.val < p0.2.2.2.val := by
    have hle := hidx_mono q0.2.2.1 h3V0 q0.2.2.2 h4V0 h34_0
    have hne : (idx q0.2.2.1).val ≠ (idx q0.2.2.2).val := fun h => hne34 (Fin.ext h)
    have h1 : idx q0.2.2.1 = p0.2.2.1 := congrArg (fun z => z.2.2.1) hq0_pat
    have h2 : idx q0.2.2.2 = p0.2.2.2 := congrArg (fun z => z.2.2.2) hq0_pat
    rw [← h1, ← h2]; omega
  let B0 := Bs[p0.1.val]
  let B1 := Bs[p0.2.1.val]
  let B2 := Bs[p0.2.2.1.val]
  let B3 := Bs[p0.2.2.2.val]
  have hB0_ne : B0 ≠ [] := greedyBlocks_mem_ne_nil w τ L B0 (List.getElem_mem _)
  have hB1_ne : B1 ≠ [] := greedyBlocks_mem_ne_nil w τ L B1 (List.getElem_mem _)
  have hB2_ne : B2 ≠ [] := greedyBlocks_mem_ne_nil w τ L B2 (List.getElem_mem _)
  have hB3_ne : B3 ≠ [] := greedyBlocks_mem_ne_nil w τ L B3 (List.getElem_mem _)
  have h01_lt : B0.getLast hB0_ne < B1.head hB1_ne :=
    pairwise_flatten_lt Bs hBs_pw p0.1.val p0.2.1.val p0.1.isLt p0.2.1.isLt hlt12
      _ (List.getLast_mem hB0_ne) _ (List.head_mem hB1_ne)
  have h1_le : B1.head hB1_ne ≤ B1.getLast hB1_ne :=
    head_le_of_pairwise_lt B1 hB1_ne (pairwise_in_block Bs hBs_pw p0.2.1.val p0.2.1.isLt)
      _ (List.getLast_mem hB1_ne)
  have h12_lt : B1.getLast hB1_ne < B2.head hB2_ne :=
    pairwise_flatten_lt Bs hBs_pw p0.2.1.val p0.2.2.1.val p0.2.1.isLt p0.2.2.1.isLt hlt23
      _ (List.getLast_mem hB1_ne) _ (List.head_mem hB2_ne)
  have h2_le : B2.head hB2_ne ≤ B2.getLast hB2_ne :=
    head_le_of_pairwise_lt B2 hB2_ne (pairwise_in_block Bs hBs_pw p0.2.2.1.val p0.2.2.1.isLt)
      _ (List.getLast_mem hB2_ne)
  have h23_lt : B2.getLast hB2_ne < B3.head hB3_ne :=
    pairwise_flatten_lt Bs hBs_pw p0.2.2.1.val p0.2.2.2.val p0.2.2.1.isLt p0.2.2.2.isLt hlt34
      _ (List.getLast_mem hB2_ne) _ (List.head_mem hB3_ne)
  let s : ℝ := (B0.getLast hB0_ne + B1.head hB1_ne) / 2
  let t : ℝ := (B1.getLast hB1_ne + B2.head hB2_ne) / 2
  let u : ℝ := (B2.getLast hB2_ne + B3.head hB3_ne) / 2
  refine ⟨s, t, u, by linarith, by linarith, ?_⟩
  have hQ'_sub : Q' ⊆ Q.filter (fun q =>
      x q.1 < s ∧ s < x q.2.1 ∧ x q.2.1 < t ∧ t < x q.2.2.1 ∧
      x q.2.2.1 < u ∧ u < x q.2.2.2) := by
    intro q hq
    obtain ⟨hq_good, hq_pat⟩ := Finset.mem_filter.mp hq
    have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq_good).1
    obtain ⟨h1V, h2V, h3V, h4V, _, _, _⟩ := hQprop q hqQ
    have h1 : idx q.1 = p0.1 := congrArg Prod.fst hq_pat
    have h2 : idx q.2.1 = p0.2.1 := congrArg (fun z => z.2.1) hq_pat
    have h3 : idx q.2.2.1 = p0.2.2.1 := congrArg (fun z => z.2.2.1) hq_pat
    have h4 : idx q.2.2.2 = p0.2.2.2 := congrArg (fun z => z.2.2.2) hq_pat
    have hm0 : x q.1 ∈ B0 := h1 ▸ hidx_mem q.1 h1V
    have hm1 : x q.2.1 ∈ B1 := h2 ▸ hidx_mem q.2.1 h2V
    have hm2 : x q.2.2.1 ∈ B2 := h3 ▸ hidx_mem q.2.2.1 h3V
    have hm3 : x q.2.2.2 ∈ B3 := h4 ▸ hidx_mem q.2.2.2 h4V
    have hb0_hi := le_getLast_of_pairwise_lt B0 hB0_ne
      (pairwise_in_block Bs hBs_pw p0.1.val p0.1.isLt) (x q.1) hm0
    have hb1_lo := head_le_of_pairwise_lt B1 hB1_ne
      (pairwise_in_block Bs hBs_pw p0.2.1.val p0.2.1.isLt) (x q.2.1) hm1
    have hb1_hi := le_getLast_of_pairwise_lt B1 hB1_ne
      (pairwise_in_block Bs hBs_pw p0.2.1.val p0.2.1.isLt) (x q.2.1) hm1
    have hb2_lo := head_le_of_pairwise_lt B2 hB2_ne
      (pairwise_in_block Bs hBs_pw p0.2.2.1.val p0.2.2.1.isLt) (x q.2.2.1) hm2
    have hb2_hi := le_getLast_of_pairwise_lt B2 hB2_ne
      (pairwise_in_block Bs hBs_pw p0.2.2.1.val p0.2.2.1.isLt) (x q.2.2.1) hm2
    have hb3_lo := head_le_of_pairwise_lt B3 hB3_ne
      (pairwise_in_block Bs hBs_pw p0.2.2.2.val p0.2.2.2.isLt) (x q.2.2.2) hm3
    refine Finset.mem_filter.mpr ⟨hqQ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hcard_le : (Q'.card : ℝ) ≤ ((Q.filter (fun q =>
      x q.1 < s ∧ s < x q.2.1 ∧ x q.2.1 < t ∧ t < x q.2.2.1 ∧
      x q.2.2.1 < u ∧ u < x q.2.2.2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hQ'_sub
  exact hQ'_real.trans hcard_le
