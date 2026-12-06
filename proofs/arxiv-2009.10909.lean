import OMAStatements.S_arxiv_2009_10909
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

open Module OMA.S_arxiv_2009_10909

private lemma schur_scalar {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module ℂ U] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (s t : ℝ)
    (hstab : Stable a b c d s t)
    (hU : 0 < finrank ℂ U)
    (φ : End ℂ U) (ψ : End ℂ W)
    (hφa : ∀ i x, ψ (a i x) = a i (φ x))
    (hφb : ∀ j y, φ (b j y) = b j (ψ y))
    (hφc : ∀ x, φ (c x) = c (φ x))
    (hψd : ∀ y, ψ (d y) = d (ψ y)) :
    ∃ lam : ℂ, (∀ x, φ x = lam • x) ∧ (∀ y, ψ y = lam • y) := by
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
  have hint : IsIntegral ℂ φ := Algebra.IsIntegral.isIntegral φ
  have hdeg : (minpoly ℂ φ).degree ≠ 0 := (minpoly.degree_pos hint).ne'
  obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root (minpoly ℂ φ) hdeg
  refine ⟨lam, ?_⟩
  let φ' : End ℂ U := φ - lam • LinearMap.id
  let ψ' : End ℂ W := ψ - lam • LinearMap.id
  have hker_ne : LinearMap.ker φ' ≠ ⊥ := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hlam_root
    have hq_ne : Polynomial.aeval φ q ≠ 0 := by
      intro h0
      have hmin_ne : minpoly ℂ φ ≠ 0 := minpoly.ne_zero hint
      have hq_ne0 : q ≠ 0 := fun hq0 => hmin_ne (by rw [hq, hq0, mul_zero])
      have hle : (minpoly ℂ φ).natDegree ≤ q.natDegree := Polynomial.natDegree_le_natDegree (minpoly.min ℂ φ (by
        have hmon := minpoly.monic hint
        rw [hq] at hmon
        exact (Polynomial.monic_X_sub_C lam).of_mul_monic_left hmon) h0)
      have hdeg_eq : (minpoly ℂ φ).natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hq_ne0,
          Polynomial.natDegree_X_sub_C]
      omega
    have hcomp : φ' * Polynomial.aeval φ q = 0 := by
      have h1 : Polynomial.aeval φ (minpoly ℂ φ) = 0 := minpoly.aeval ℂ φ
      rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h1
      simpa [φ', Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id] using h1
    intro hbot
    apply hq_ne
    ext x
    have hx : φ' (Polynomial.aeval φ q x) = 0 := by
      change (φ' * Polynomial.aeval φ q) x = 0
      rw [hcomp]; rfl
    have hmem : Polynomial.aeval φ q x ∈ LinearMap.ker φ' := hx
    rw [hbot] at hmem
    exact hmem
  have hcomm_a : ∀ i x, ψ' (a i x) = a i (φ' x) := by
    intro i x; simp [φ', ψ', hφa, map_sub, map_smul]
  have hcomm_b : ∀ j y, φ' (b j y) = b j (ψ' y) := by
    intro j y; simp [φ', ψ', hφb, map_sub, map_smul]
  have hcomm_c : ∀ x, φ' (c x) = c (φ' x) := by
    intro x; simp [φ', hφc, map_sub, map_smul]
  have hcomm_d : ∀ y, ψ' (d y) = d (ψ' y) := by
    intro y; simp [ψ', hψd, map_sub, map_smul]
  have hker_top : LinearMap.ker φ' = ⊤ ∧ LinearMap.ker ψ' = ⊤ := by
    by_contra hnot
    have hker_ne_top : LinearMap.ker φ' ≠ ⊤ ∨ LinearMap.ker ψ' ≠ ⊤ := not_and_or.mp hnot
    have hker_lt : s * finrank ℂ (LinearMap.ker φ') + t * finrank ℂ (LinearMap.ker ψ') < 0 := by
      refine hstab.2 (LinearMap.ker φ') (LinearMap.ker ψ') ?_ ?_ ?_ ?_ (Or.inl hker_ne) hker_ne_top
      · intro i x hx; simp [LinearMap.mem_ker, hcomm_a, LinearMap.mem_ker.mp hx]
      · intro j y hy; simp [LinearMap.mem_ker, hcomm_b, LinearMap.mem_ker.mp hy]
      · intro x hx; simp [LinearMap.mem_ker, hcomm_c, LinearMap.mem_ker.mp hx]
      · intro y hy; simp [LinearMap.mem_ker, hcomm_d, LinearMap.mem_ker.mp hy]
    have hran_ne_bot : LinearMap.range φ' ≠ ⊥ ∨ LinearMap.range ψ' ≠ ⊥ := by
      rcases hker_ne_top with h | h
      · left; intro hr; apply h; rw [eq_top_iff]; intro x _
        have : φ' x ∈ (⊥ : Submodule ℂ U) := hr ▸ LinearMap.mem_range_self φ' x
        exact this
      · right; intro hr; apply h; rw [eq_top_iff]; intro y _
        have : ψ' y ∈ (⊥ : Submodule ℂ W) := hr ▸ LinearMap.mem_range_self ψ' y
        exact this
    have hran_ne_top : LinearMap.range φ' ≠ ⊤ ∨ LinearMap.range ψ' ≠ ⊤ := by
      left
      intro hr
      have hsum := LinearMap.finrank_range_add_finrank_ker φ'
      rw [hr, finrank_top] at hsum
      have hker_pos : 0 < finrank ℂ (LinearMap.ker φ') :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
      omega
    have hran_lt : s * finrank ℂ (LinearMap.range φ') + t * finrank ℂ (LinearMap.range ψ') < 0 := by
      refine hstab.2 (LinearMap.range φ') (LinearMap.range ψ') ?_ ?_ ?_ ?_ hran_ne_bot hran_ne_top
      · rintro i _ ⟨x, rfl⟩; exact ⟨a i x, hcomm_a i x⟩
      · rintro j _ ⟨y, rfl⟩; exact ⟨b j y, hcomm_b j y⟩
      · rintro _ ⟨x, rfl⟩; exact ⟨c x, hcomm_c x⟩
      · rintro _ ⟨y, rfl⟩; exact ⟨d y, hcomm_d y⟩
    have hU_rn : (finrank ℂ (LinearMap.range φ') : ℝ) + (finrank ℂ (LinearMap.ker φ') : ℝ) = finrank ℂ U := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker φ'
    have hW_rn : (finrank ℂ (LinearMap.range ψ') : ℝ) + (finrank ℂ (LinearMap.ker ψ') : ℝ) = finrank ℂ W := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker ψ'
    have hsum : s * finrank ℂ (LinearMap.range φ') + t * finrank ℂ (LinearMap.range ψ') +
        (s * finrank ℂ (LinearMap.ker φ') + t * finrank ℂ (LinearMap.ker ψ')) =
        s * finrank ℂ U + t * finrank ℂ W := by
      rw [← hU_rn, ← hW_rn]; ring
    linarith [hstab.1]
  constructor
  · intro x
    have hx : φ' x = 0 := by
      have : x ∈ LinearMap.ker φ' := hker_top.1 ▸ Submodule.mem_top
      exact this
    exact sub_eq_zero.mp hx
  · intro y
    have hy : ψ' y = 0 := by
      have : y ∈ LinearMap.ker ψ' := hker_top.2 ▸ Submodule.mem_top
      exact this
    exact sub_eq_zero.mp hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hstab
  by_cases ha : a = 0
  · exact Or.inr (Or.inl ha)
  by_cases hb : b = 0
  · exact Or.inr (Or.inr hb)
  left
  have hU_pos : 0 < finrank ℂ U := by
    by_contra h0
    have hU0 : finrank ℂ U = 0 := by omega
    haveI : Subsingleton U := finrank_zero_iff.mp hU0
    apply ha; ext i x; rw [Subsingleton.elim x 0, map_zero]; rfl
  have hW_pos : 0 < finrank ℂ W := by
    by_contra h0
    have hW0 : finrank ℂ W = 0 := by omega
    haveI : Subsingleton W := finrank_zero_iff.mp hW0
    apply hb; ext j y; rw [Subsingleton.elim y 0, map_zero]; rfl
  obtain ⟨lam, hlam_c, hlam_d⟩ :=
    schur_scalar a b c d s t hstab hU_pos c d ca db (fun _ => rfl) (fun _ => rfl)
  have hcomp_scalar : ∀ i j : Fin 2, ∃ μ : ℂ,
      (∀ x, b j (a i x) = μ • x) ∧ (∀ y, a i (b j y) = μ • y) := by
    intro i j
    refine schur_scalar a b c d s t hstab hU_pos ((b j).comp (a i)) ((a i).comp (b j))
      (fun k x => by simp [aba i j k x])
      (fun l y => by simp [bab l i j y])
      (fun x => by simp [hlam_c])
      (fun y => by simp [hlam_d])
  choose μ hμ_ba hμ_ab using hcomp_scalar
  by_cases hnz : ∃ i j : Fin 2, μ i j ≠ 0
  · obtain ⟨i₀, j₀, hμ0⟩ := hnz
    have hai_inj : Function.Injective (a i₀) := by
      intro x₁ x₂ h
      have h1 := congr_arg (b j₀) h
      rw [hμ_ba i₀ j₀, hμ_ba i₀ j₀] at h1
      exact smul_right_injective U hμ0 h1
    have hai_surj : Function.Surjective (a i₀) := by
      intro y
      refine ⟨(μ i₀ j₀)⁻¹ • b j₀ y, ?_⟩
      rw [map_smul, hμ_ab i₀ j₀, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    let e : U ≃ₗ[ℂ] W := LinearEquiv.ofBijective (a i₀) ⟨hai_inj, hai_surj⟩
    have hdim_eq : finrank ℂ U = finrank ℂ W := e.finrank_eq
    have hst : s + t = 0 := by
      have h1 := hstab.1
      rw [← hdim_eq] at h1
      have hU_r : (0 : ℝ) < finrank ℂ U := by exact_mod_cast hU_pos
      nlinarith
    have : Nontrivial U := Module.nontrivial_of_finrank_pos hU_pos
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
    let P : Submodule ℂ U := Submodule.span ℂ {u₀}
    let Q : Submodule ℂ W := Submodule.span ℂ {a i₀ u₀}
    have hP_dim : finrank ℂ P = 1 := finrank_span_singleton hu₀
    have hQ_dim : finrank ℂ Q = 1 := finrank_span_singleton (fun h => hu₀ (hai_inj (by rwa [map_zero])))
    have hP_ne : P ≠ ⊥ := by
      intro h; rw [h] at hP_dim; simp at hP_dim
    have hP_inv_a : ∀ k x, x ∈ P → a k x ∈ Q := by
      intro k x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨r, rfl⟩ := hx
      refine ⟨r * (μ k j₀ * (μ i₀ j₀)⁻¹), ?_⟩
      have hak : a k u₀ = (μ k j₀ * (μ i₀ j₀)⁻¹) • a i₀ u₀ := by
        have h1 : a k u₀ = (μ i₀ j₀)⁻¹ • a k (b j₀ (a i₀ u₀)) := by
          rw [hμ_ba i₀ j₀, map_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        rw [h1, hμ_ab k j₀, smul_smul, mul_comm]
      rw [map_smul, hak, smul_smul]
    have hQ_inv_b : ∀ l y, y ∈ Q → b l y ∈ P := by
      intro l y hy
      rw [Submodule.mem_span_singleton] at hy ⊢
      obtain ⟨r, rfl⟩ := hy
      refine ⟨r * μ i₀ l, ?_⟩
      rw [map_smul, hμ_ba i₀ l, smul_smul]
    have hPQ_top : P = ⊤ ∧ Q = ⊤ := by
      by_contra hnot
      have hlt := hstab.2 P Q hP_inv_a hQ_inv_b
        (fun x hx => by rw [hlam_c]; exact P.smul_mem lam hx)
        (fun y hy => by rw [hlam_d]; exact Q.smul_mem lam hy)
        (Or.inl hP_ne) (not_and_or.mp hnot)
      rw [hP_dim, hQ_dim] at hlt
      push_cast at hlt
      linarith
    have hU1 : finrank ℂ U = 1 := by
      rw [← hP_dim, hPQ_top.1, finrank_top]
    exact ⟨hU1, hdim_eq.symm.trans hU1⟩
  · -- All μ i j = 0: contradiction!
    push Not at hnz
    let Q₁ : Submodule ℂ W := LinearMap.range (a 0) ⊔ LinearMap.range (a 1)
    have hQ₁_ne : Q₁ ≠ ⊥ := by
      intro hbot
      apply ha; ext i x
      fin_cases i
      · have h0 : a 0 x ∈ Q₁ := Submodule.mem_sup_left (LinearMap.mem_range_self _ x)
        rw [hbot] at h0; exact h0
      · have h1 : a 1 x ∈ Q₁ := Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
        rw [hbot] at h1; exact h1
    have hU_nt : (⊥ : Submodule ℂ U) ≠ ⊤ := by
      intro h; have := congr_arg (fun S : Submodule ℂ _ => finrank ℂ S) h
      simp at this; omega
    have ht_lt : t * finrank ℂ Q₁ < 0 := by
      have hlt := hstab.2 ⊥ Q₁
        (fun i x _ => by
          fin_cases i
          · exact Submodule.mem_sup_left ⟨x, rfl⟩
          · exact Submodule.mem_sup_right ⟨x, rfl⟩)
        (fun j y hy => by
          rw [Submodule.mem_sup] at hy
          obtain ⟨_, ⟨x₀, rfl⟩, _, ⟨x₁, rfl⟩, rfl⟩ := hy
          rw [map_add, hμ_ba 0 j, hμ_ba 1 j, hnz 0 j, hnz 1 j, zero_smul, zero_smul, add_zero]
          exact Submodule.zero_mem _)
        (fun x hx => by rw [hlam_c]; exact Submodule.smul_mem _ lam hx)
        (fun y hy => by rw [hlam_d]; exact Q₁.smul_mem lam hy)
        (Or.inr hQ₁_ne) (Or.inl hU_nt)
      simpa using hlt
    have hQ₁_pos : 0 < (finrank ℂ Q₁ : ℝ) := by
      have : 0 < finrank ℂ Q₁ := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hQ₁_ne)
      exact_mod_cast this
    have ht_neg : t < 0 := by nlinarith
    let P₂ : Submodule ℂ U := LinearMap.range (b 0) ⊔ LinearMap.range (b 1)
    have hP₂_ne : P₂ ≠ ⊥ := by
      intro hbot
      apply hb; ext j y
      fin_cases j
      · have h0 : b 0 y ∈ P₂ := Submodule.mem_sup_left (LinearMap.mem_range_self _ y)
        rw [hbot] at h0; exact h0
      · have h1 : b 1 y ∈ P₂ := Submodule.mem_sup_right (LinearMap.mem_range_self _ y)
        rw [hbot] at h1; exact h1
    have hW_nt : (⊥ : Submodule ℂ W) ≠ ⊤ := by
      intro h; have := congr_arg (fun S : Submodule ℂ _ => finrank ℂ S) h
      simp at this; omega
    have hs_lt : s * finrank ℂ P₂ < 0 := by
      have hlt := hstab.2 P₂ ⊥
        (fun i x hx => by
          rw [Submodule.mem_sup] at hx
          obtain ⟨_, ⟨y₀, rfl⟩, _, ⟨y₁, rfl⟩, rfl⟩ := hx
          rw [map_add, hμ_ab i 0, hμ_ab i 1, hnz i 0, hnz i 1, zero_smul, zero_smul, add_zero]
          exact Submodule.zero_mem _)
        (fun j y _ => by
          fin_cases j
          · exact Submodule.mem_sup_left ⟨y, rfl⟩
          · exact Submodule.mem_sup_right ⟨y, rfl⟩)
        (fun x hx => by rw [hlam_c]; exact P₂.smul_mem lam hx)
        (fun y hy => by rw [hlam_d]; exact Submodule.smul_mem _ lam hy)
        (Or.inl hP₂_ne) (Or.inr hW_nt)
      simpa using hlt
    have hP₂_pos : 0 < (finrank ℂ P₂ : ℝ) := by
      have : 0 < finrank ℂ P₂ := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hP₂_ne)
      exact_mod_cast this
    have hs_neg : s < 0 := by nlinarith
    have hU_r : (0 : ℝ) < finrank ℂ U := by exact_mod_cast hU_pos
    have hW_r : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW_pos
    nlinarith [hstab.1]
