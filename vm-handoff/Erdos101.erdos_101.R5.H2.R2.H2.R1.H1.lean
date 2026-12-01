import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

-- Step Erdos101.erdos_101.R5.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R2.H2.R1
-- Credit: @zazesty

namespace OMA_Erdos101_R5_H2_R2_H2_R1_H1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points line_through)

private lemma deg_finsupp_fin2 (s : Fin 2 →₀ ℕ) :
    s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma totalDegree_eq_zero_iff_C (f : MvPolynomial (Fin 2) ℝ) :
    f.totalDegree = 0 ↔ f = C (f.coeff 0) := by
  constructor
  · intro h
    ext s
    by_cases hs : s = 0
    · subst hs; simp
    · rw [coeff_C, if_neg (Ne.symm hs)]
      by_contra hne
      have hmem : s ∈ f.support := mem_support_iff.mpr hne
      have hle : s.sum (fun _ e => e) ≤ f.totalDegree := le_totalDegree hmem
      rw [h, deg_finsupp_fin2] at hle
      apply hs
      ext i
      fin_cases i <;> simp <;> omega
  · intro h
    rw [h]
    exact totalDegree_C _

private lemma isUnit_of_totalDegree_eq_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f ≠ 0) (hd : f.totalDegree = 0) : IsUnit f := by
  rw [(totalDegree_eq_zero_iff_C f).mp hd]
  have hc : f.coeff 0 ≠ 0 := by
    intro h0
    apply hf
    rw [(totalDegree_eq_zero_iff_C f).mp hd, h0, map_zero]
  exact (isUnit_iff_ne_zero.mpr hc).map C

private lemma exists_mem_support_deg_eq {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    ∃ s ∈ f.support, s.sum (fun _ e => e) = f.totalDegree := by
  have hne : f.support.Nonempty := support_nonempty.mpr hf
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image f.support (fun d => d.sum (fun _ e => e)) hne
  refine ⟨s, hs, le_antisymm (le_totalDegree hs) ?_⟩
  rw [totalDegree]
  exact Finset.sup_le (fun b hb => hmax b hb)

private lemma totalDegree_mul_eq {f g : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree :=
  totalDegree_mul_of_isDomain hf hg

private lemma totalDegree_le_of_dvd {g f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hdvd : g ∣ f) :
    g.totalDegree ≤ f.totalDegree :=
  totalDegree_le_of_dvd_of_isDomain hdvd hf

private lemma totalDegree_eq_zero_of_isUnit {f : MvPolynomial (Fin 2) ℝ} (hu : IsUnit f) :
    f.totalDegree = 0 := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : ((u : MvPolynomial (Fin 2) ℝ) * (↑u⁻¹ : MvPolynomial (Fin 2) ℝ)).totalDegree = 0 := by
    rw [Units.mul_inv]
    exact totalDegree_one
  rw [totalDegree_mul_eq u.ne_zero (Units.ne_zero u⁻¹)] at h1
  omega

private lemma exists_irreducible_factors_aux :
    ∀ n : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ n →
      ∃ fs : List (MvPolynomial (Fin 2) ℝ),
        fs.length ≤ F.totalDegree ∧
        (∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree ∧ g ∣ F) ∧
        (∀ p : ℝ², eval (fun k => p k) F = 0 → ∃ g ∈ fs, eval (fun k => p k) g = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hF hdeg
    by_cases hd0 : F.totalDegree = 0
    · refine ⟨[], by omega, by simp, ?_⟩
      intro p hp
      exfalso
      have hFC := (totalDegree_eq_zero_iff_C F).mp hd0
      have hc0 : F.coeff 0 ≠ 0 := by
        intro h0
        apply hF
        rw [hFC, h0, map_zero]
      rw [hFC, eval_C] at hp
      exact hc0 hp
    · have hpos : 1 ≤ F.totalDegree := by omega
      by_cases hirr : Irreducible F
      · refine ⟨[F], by simp [hpos], ?_, ?_⟩
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst hg
          exact ⟨hirr, hpos, dvd_refl F⟩
        · intro p hp
          exact ⟨F, by simp, hp⟩
      · have hnotu : ¬ IsUnit F := fun hu => hd0 (totalDegree_eq_zero_of_isUnit hu)
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨a, b, hFab, ha_nu, hb_nu⟩ := hirr hnotu
        have ha0 : a ≠ 0 := by
          intro h0; apply hF; rw [hFab, h0, zero_mul]
        have hb0 : b ≠ 0 := by
          intro h0; apply hF; rw [hFab, h0, mul_zero]
        have ha_pos : 1 ≤ a.totalDegree := by
          by_contra h0
          exact ha_nu (isUnit_of_totalDegree_eq_zero ha0 (by omega))
        have hb_pos : 1 ≤ b.totalDegree := by
          by_contra h0
          exact hb_nu (isUnit_of_totalDegree_eq_zero hb0 (by omega))
        have hsum : F.totalDegree = a.totalDegree + b.totalDegree := by
          rw [hFab, totalDegree_mul_eq ha0 hb0]
        obtain ⟨fsa, hlena, hfa, hevala⟩ := ih a.totalDegree (by omega) a ha0 le_rfl
        obtain ⟨fsb, hlenb, hfb, hevalb⟩ := ih b.totalDegree (by omega) b hb0 le_rfl
        refine ⟨fsa ++ fsb, ?_, ?_, ?_⟩
        · simp only [List.length_append]
          omega
        · intro g hg
          rw [List.mem_append] at hg
          rcases hg with hga | hgb
          · obtain ⟨gi, gd, gda⟩ := hfa g hga
            exact ⟨gi, gd, gda.trans (hFab ▸ dvd_mul_right a b)⟩
          · obtain ⟨gi, gd, gdb⟩ := hfb g hgb
            exact ⟨gi, gd, gdb.trans (hFab ▸ dvd_mul_left b a)⟩
        · intro p hp
          rw [hFab, map_mul, mul_eq_zero] at hp
          rcases hp with hpa | hpb
          · obtain ⟨g, hg, hgp⟩ := hevala p hpa
            exact ⟨g, List.mem_append_left _ hg, hgp⟩
          · obtain ⟨g, hg, hgp⟩ := hevalb p hpb
            exact ⟨g, List.mem_append_right _ hg, hgp⟩

private lemma eval_linear_poly (g : MvPolynomial (Fin 2) ℝ) (hg : g.totalDegree = 1) (p : ℝ²) :
    eval (fun k => p k) g =
      g.coeff (Finsupp.single 0 1) * p 0 + g.coeff (Finsupp.single 1 1) * p 1 + g.coeff 0 := by
  let s0 : Fin 2 →₀ ℕ := 0
  let s1 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let s2 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hsub : g.support ⊆ ({s0, s1, s2} : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd
    have hle : d.sum (fun _ e => e) ≤ 1 := hg ▸ le_totalDegree hd
    rw [deg_finsupp_fin2] at hle
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · left; ext i; fin_cases i <;> simp [s0, h0, h1]
      · right; right; ext i; fin_cases i <;> simp [s2, h0] <;> omega
    · right; left; ext i; fin_cases i <;> simp [s1] <;> omega
  have h01 : s0 ≠ s1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp [s0, s1] at this
  have h02 : s0 ≠ s2 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp [s0, s2] at this
  have h12 : s1 ≠ s2 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp [s1, s2] at this
  rw [eval_eq']
  rw [Finset.sum_subset hsub]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have hp0 : (∏ i : Fin 2, p i ^ s0 i) = 1 := by simp [s0]
    have hp1 : (∏ i : Fin 2, p i ^ s1 i) = p 0 := by
      rw [Fin.prod_univ_two]; simp [s1]
    have hp2 : (∏ i : Fin 2, p i ^ s2 i) = p 1 := by
      rw [Fin.prod_univ_two]; simp [s2]
    rw [hp0, hp1, hp2]
    ring
  · intro d _ hnd
    rw [notMem_support_iff.mp hnd, zero_mul]

private lemma linear_coeff_ne_zero (g : MvPolynomial (Fin 2) ℝ) (hg : g.totalDegree = 1) :
    g.coeff (Finsupp.single 0 1) ≠ 0 ∨ g.coeff (Finsupp.single 1 1) ≠ 0 := by
  have hne : g ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hg; omega
  obtain ⟨s, hs, hdeg⟩ := exists_mem_support_deg_eq hne
  rw [hg, deg_finsupp_fin2] at hdeg
  have hcoeff : g.coeff s ≠ 0 := mem_support_iff.mp hs
  by_cases h0 : s 0 = 1
  · left
    have hseq : s = Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [h0] <;> omega
    rwa [← hseq]
  · right
    have hseq : s = Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp <;> omega
    rwa [← hseq]

private lemma collinear_zero_set_linear (g : MvPolynomial (Fin 2) ℝ) (hg : g.totalDegree = 1) :
    Collinear ℝ {p : ℝ² | eval (fun k => p k) g = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hemp : ({p : ℝ² | eval (fun k => p k) g = 0}).Nonempty
  · obtain ⟨p0, hp0⟩ := hemp
    set a := g.coeff (Finsupp.single 0 1)
    set b := g.coeff (Finsupp.single 1 1)
    set c := g.coeff 0
    have hab : a ≠ 0 ∨ b ≠ 0 := linear_coeff_ne_zero g hg
    let v : ℝ² := EuclideanSpace.single (0 : Fin 2) (-b) + EuclideanSpace.single (1 : Fin 2) a
    have hv0 : v 0 = -b := by simp [v]
    have hv1 : v 1 = a := by simp [v]
    refine ⟨p0, v, ?_⟩
    intro p hp
    have he0 : a * p0 0 + b * p0 1 + c = 0 := by
      simpa [eval_linear_poly g hg p0, a, b, c] using hp0
    have he1 : a * p 0 + b * p 1 + c = 0 := by
      simpa [eval_linear_poly g hg p, a, b, c] using hp
    rcases hab with ha | hb
    · refine ⟨(p 1 - p0 1) / a, ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0]
        field_simp [ha]
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1]
        field_simp [ha]
        linarith
    · refine ⟨-(p 0 - p0 0) / b, ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0]
        field_simp [hb]
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1]
        field_simp [hb]
        linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact ⟨0, 0, by simp [hemp]⟩

private lemma card_linear_roots_le_four {S : Finset ℝ²}
    (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree = 1) :
    (S.filter (fun p => eval (fun k => p k) g = 0)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
  have hTcol : Collinear ℝ (T : Set ℝ²) := by
    apply (collinear_zero_set_linear g hg).subset
    intro p hp
    exact (Finset.mem_filter.mp (hTsub hp)).2
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := by
    intro p hp
    exact (Finset.mem_filter.mp (hTsub hp)).1
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset, hTcard]) hTcol

private lemma card_lines_through_point_le {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) :
    (A.filter (fun L => p ∈ L)).card ≤ S.card := by
  have hsub : A.filter (fun L => p ∈ L) ⊆ S.image (fun q => line[ℝ, p, q]) := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have h4 : (S.filter (fun q => q ∈ L)).card = 4 := four_points (hA L hLA)
    have hgt : 1 < (S.filter (fun q => q ∈ L)).card := by omega
    obtain ⟨q1, hq1, q2, hq2, hne12⟩ := Finset.one_lt_card.mp hgt
    by_cases h1 : p = q1
    · refine Finset.mem_image.mpr ⟨q2, (Finset.mem_filter.mp hq2).1, ?_⟩
      exact line_through (hA L hLA) hpL (Finset.mem_filter.mp hq2).2 (h1 ▸ hne12)
    · refine Finset.mem_image.mpr ⟨q1, (Finset.mem_filter.mp hq1).1, ?_⟩
      exact line_through (hA L hLA) hpL (Finset.mem_filter.mp hq1).2 h1
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end OMA_Erdos101_R5_H2_R2_H2_R1_H1

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_points)
open OMA_Erdos101_R5_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1.H1 := by
  intro d c hc
  let D : ℕ := (d + 1) ^ 4
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  let δ : ℝ := c / (2 * (D : ℝ))
  have hδ : 0 < δ := by positivity
  let N : ℕ := max (Nat.ceil (8 * (d : ℝ) / c) + 1) (Nat.ceil (4 / δ) + 1)
  refine ⟨δ, hδ, N, ?_⟩
  intro S hNS hnc F hF hFd hFzero A hA hAcard
  obtain ⟨fs, hfs_len, hfs_prop, hfs_eval⟩ :=
    exists_irreducible_factors_aux d F hF hFd
  let lin : List (MvPolynomial (Fin 2) ℝ) := fs.filter (fun g => decide (g.totalDegree = 1))
  let nonlin : List (MvPolynomial (Fin 2) ℝ) := fs.filter (fun g => decide (2 ≤ g.totalDegree))
  have hlin_len : lin.length ≤ d :=
    (List.length_filter_le _ fs).trans (hfs_len.trans hFd)
  have hnonlin_len : nonlin.length ≤ d :=
    (List.length_filter_le _ fs).trans (hfs_len.trans hFd)
  let Slin : Finset ℝ² := S.filter (fun p => ∃ g ∈ lin, eval (fun k => p k) g = 0)
  have hSlin_sub : Slin ⊆ lin.toFinset.biUnion (fun g => S.filter (fun p => eval (fun k => p k) g = 0)) := by
    intro p hp
    obtain ⟨hpS, g, hglin, hgp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hglin, Finset.mem_filter.mpr ⟨hpS, hgp⟩⟩
  have hSlin_card : Slin.card ≤ 4 * d := by
    calc Slin.card
        ≤ (lin.toFinset.biUnion (fun g => S.filter (fun p => eval (fun k => p k) g = 0))).card :=
          Finset.card_le_card hSlin_sub
      _ ≤ ∑ g ∈ lin.toFinset, (S.filter (fun p => eval (fun k => p k) g = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ lin.toFinset, 4 := by
          apply Finset.sum_le_sum
          intro g hg
          have hglin := List.mem_toFinset.mp hg
          have hgd : g.totalDegree = 1 := of_decide_eq_true (List.mem_filter.mp hglin).2
          exact card_linear_roots_le_four hnc hgd
      _ = lin.toFinset.card * 4 := by simp
      _ ≤ lin.length * 4 := Nat.mul_le_mul_right 4 (List.toFinset_card_le lin)
      _ ≤ 4 * d := by omega
  let Abad : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ∃ p ∈ Slin, p ∈ L)
  have hAbad_sub : Abad ⊆ Slin.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLA, p, hpSlin, hpL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨p, hpSlin, Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
  have hAbad_card : Abad.card ≤ 4 * d * S.card := by
    calc Abad.card
        ≤ (Slin.biUnion (fun p => A.filter (fun L => p ∈ L))).card := Finset.card_le_card hAbad_sub
      _ ≤ ∑ p ∈ Slin, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Slin, S.card := Finset.sum_le_sum (fun p _ => card_lines_through_point_le hA p)
      _ = Slin.card * S.card := by simp
      _ ≤ 4 * d * S.card := Nat.mul_le_mul_right S.card hSlin_card
  let Agood : Finset (AffineSubspace ℝ ℝ²) := A \ Abad
  have hS_ge_1 : 1 ≤ S.card := by
    have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
    omega
  have hS_real_ge1 : (8 * (d : ℝ) / c) ≤ (S.card : ℝ) := by
    have h1 : Nat.ceil (8 * (d : ℝ) / c) ≤ S.card := by
      have h2 : Nat.ceil (8 * (d : ℝ) / c) + 1 ≤ N := le_max_left _ _
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hS_real_ge2 : 4 / δ ≤ (S.card : ℝ) := by
    have h1 : Nat.ceil (4 / δ) ≤ S.card := by
      have h2 : Nat.ceil (4 / δ) + 1 ≤ N := le_max_right _ _
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hbad_le_half : (4 * d * S.card : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 2 := by
    have hmul : 8 * (d : ℝ) ≤ c * (S.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hS_real_ge1 hc.le
      have heq : c * (8 * (d : ℝ) / c) = 8 * (d : ℝ) := by field_simp [hc.ne']
      linarith
    have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hAgood_card_real : (c / 2) * (S.card : ℝ) ^ 2 ≤ (Agood.card : ℝ) := by
    have hsub : Abad ⊆ A := Finset.filter_subset _ _
    have hdiff : Agood.card + Abad.card = A.card := by
      rw [Finset.card_sdiff_add_card_eq_card hsub]
    have hdiff_r : (Agood.card : ℝ) + (Abad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hdiff
    have hAbad_r : (Abad.card : ℝ) ≤ (4 * d * S.card : ℝ) := by exact_mod_cast hAbad_card
    linarith
  have hAgood_nonempty : Agood.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hAgood_card_real
    have hpos : (0 : ℝ) < (c / 2) * (S.card : ℝ) ^ 2 := by
      have hSp : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ge_1
      positivity
    linarith
  have hgood_point_nonlin : ∀ L ∈ Agood, ∀ p ∈ S, p ∈ L →
      ∃ j : Fin nonlin.length, eval (fun k => p k) (nonlin.get j) = 0 := by
    intro L hL p hpS hpL
    obtain ⟨g, hgfs, hgp⟩ := hfs_eval p (hFzero p hpS)
    have hgd1 : 1 ≤ g.totalDegree := (hfs_prop g hgfs).2.1
    by_cases hg1 : g.totalDegree = 1
    · exfalso
      have hglin : g ∈ lin := List.mem_filter.mpr ⟨hgfs, decide_eq_true hg1⟩
      have hpSlin : p ∈ Slin := Finset.mem_filter.mpr ⟨hpS, g, hglin, hgp⟩
      have hLA : L ∈ A := (Finset.mem_sdiff.mp hL).1
      have hLbad : L ∈ Abad := Finset.mem_filter.mpr ⟨hLA, p, hpSlin, hpL⟩
      exact (Finset.mem_sdiff.mp hL).2 hLbad
    · have hg2 : 2 ≤ g.totalDegree := by omega
      have hgnonlin : g ∈ nonlin := List.mem_filter.mpr ⟨hgfs, decide_eq_true hg2⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgnonlin
      exact ⟨j, hgp⟩
  have hline_tuple : ∀ L ∈ Agood,
      ∃ (e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L))) (t : Fin 4 → Fin nonlin.length),
        ∀ i : Fin 4, eval (fun k => (e i).val k) (nonlin.get (t i)) = 0 := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_sdiff.mp hL).1
    have hcard4 : Fintype.card ↥(S.filter (fun p => p ∈ L)) = 4 := by
      rw [Fintype.card_coe]
      exact four_points (hA L hLA)
    let e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)) := (Fintype.equivFinOfCardEq hcard4).symm
    have hchoose : ∀ i : Fin 4, ∃ j : Fin nonlin.length,
        eval (fun k => (e i).val k) (nonlin.get j) = 0 := by
      intro i
      have hm := Finset.mem_filter.mp (e i).property
      exact hgood_point_nonlin L hL (e i).val hm.1 hm.2
    choose t ht using hchoose
    exact ⟨e, t, ht⟩
  have hnonlin_pos : 0 < nonlin.length := by
    obtain ⟨L, hL⟩ := hAgood_nonempty
    obtain ⟨e, t, _⟩ := hline_tuple L hL
    exact (t 0).pos.trans_le' (Nat.zero_le _)
  let φ : AffineSubspace ℝ ℝ² → (Fin 4 → Fin nonlin.length) := fun L =>
    if hL : L ∈ Agood then (hline_tuple L hL).choose_spec.choose
    else fun _ => ⟨0, hnonlin_pos⟩
  let Tset : Finset (Fin 4 → Fin nonlin.length) := Finset.univ
  have hTcard : Tset.card ≤ D := by
    have h1 : Tset.card = nonlin.length ^ 4 := by
      simp [Tset]
    rw [h1]
    exact Nat.pow_le_pow_left (by omega) 4
  have hsum_fibers : ∑ t ∈ Tset, (Agood.filter (fun L => φ L = t)).card = Agood.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hf : Agood.filter (fun L => φ L ∈ Tset) = Agood := by
      ext L
      simp [Tset]
    rw [hf]
  have hTnonempty : Tset.Nonempty := by
    refine ⟨fun _ => ⟨0, hnonlin_pos⟩, Finset.mem_univ _⟩
  obtain ⟨t0, _, ht0_max⟩ := Finset.exists_max_image Tset
    (fun t => (Agood.filter (fun L => φ L = t)).card) hTnonempty
  let B : Finset (AffineSubspace ℝ ℝ²) := Agood.filter (fun L => φ L = t0)
  have hAgood_le_DB : Agood.card ≤ D * B.card := by
    calc Agood.card
        = ∑ t ∈ Tset, (Agood.filter (fun L => φ L = t)).card := hsum_fibers.symm
      _ ≤ ∑ _t ∈ Tset, B.card := Finset.sum_le_sum (fun t ht => ht0_max t ht)
      _ = Tset.card * B.card := by simp
      _ ≤ D * B.card := Nat.mul_le_mul_right B.card hTcard
  have hB_real : δ * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have hDB : (Agood.card : ℝ) ≤ (D : ℝ) * (B.card : ℝ) := by exact_mod_cast hAgood_le_DB
    have h1 : (c / 2) * (S.card : ℝ) ^ 2 ≤ (D : ℝ) * (B.card : ℝ) := hAgood_card_real.trans hDB
    have h2 : δ * (S.card : ℝ) ^ 2 = ((c / 2) * (S.card : ℝ) ^ 2) / (D : ℝ) := by
      dsimp only [δ]; ring
    rw [h2, div_le_iff₀ hDpos]
    linarith
  have hB_gt3 : 3 < B.card := by
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge_1
    have h4le : (4 : ℝ) ≤ δ * (S.card : ℝ) ^ 2 := by
      have h1 : (4 : ℝ) ≤ δ * (S.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hS_real_ge2 hδ.le
        have heq : δ * (4 / δ) = 4 := by field_simp [hδ.ne']
        linarith
      nlinarith
    have h4B : (4 : ℝ) ≤ (B.card : ℝ) := h4le.trans hB_real
    have h4Bnat : 4 ≤ B.card := by exact_mod_cast h4B
    omega
  refine ⟨fun i => nonlin.get (t0 i), ?_, B, (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    hB_real, hB_gt3, ?_⟩
  · intro i
    have hmem_nonlin : nonlin.get (t0 i) ∈ nonlin := List.get_mem nonlin (t0 i)
    have hfilt := List.mem_filter.mp hmem_nonlin
    obtain ⟨hirr, _, hdvd⟩ := hfs_prop _ hfilt.1
    have hdeg2 : 2 ≤ (nonlin.get (t0 i)).totalDegree := of_decide_eq_true hfilt.2
    have hdegd : (nonlin.get (t0 i)).totalDegree ≤ d :=
      (totalDegree_le_of_dvd hF hdvd).trans hFd
    exact ⟨hirr, hdeg2, hdegd, hdvd⟩
  · intro L hLB
    obtain ⟨hLgood, hφeq⟩ := Finset.mem_filter.mp hLB
    have hspec := (hline_tuple L hLgood).choose_spec.choose_spec
    have hteq : (hline_tuple L hLgood).choose_spec.choose = t0 := by
      simpa [φ, hLgood] using hφeq
    refine ⟨(hline_tuple L hLgood).choose, ?_⟩
    intro i
    rw [← hteq]
    exact hspec i
