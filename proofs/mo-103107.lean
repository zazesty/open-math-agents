import OMAStatements.S_mo_103107

open OMA.S_mo_103107

private lemma coeff_finset_sum {k G ι : Type*} [Semiring k] [DecidableEq ι]
    (s : Finset ι) (f : ι → MonoidAlgebra k G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have hT0 : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have h1 := hT (fun a => if a = 1 then 1 else 0) g
    simp [hg] at h1
    exact h1.symm
  have hTlin : ∀ y : MonoidAlgebra k G, Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold Tlin
    rw [Finset.sum_eq_single 1]
    · intro g _ hg; rw [hT0 g hg, mul_zero]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  rw [hTlin (ad h x), hTlin x]
  have hcoeff_conj : ∀ g : G,
      (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ (1 : k)).coeff 1 =
        x.coeff 1 := by
    intro g
    have hx : x = ∑ a : G, MonoidAlgebra.single a (x.coeff a) := by
      have h1 : x = ∑ a ∈ x.coeff.support, MonoidAlgebra.single a (x.coeff a) :=
        (MonoidAlgebra.sum_coeff_single x).symm
      conv_lhs => rw [h1]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have h0 : x.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
      rw [h0, MonoidAlgebra.single_zero]
    conv_lhs => rw [hx, Finset.mul_sum, Finset.sum_mul]
    rw [coeff_finset_sum]
    rw [Finset.sum_eq_single 1]
    · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
      simp [MonoidAlgebra.coeff_single]
    · intro a _ ha
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
      simp only [one_mul, mul_one, MonoidAlgebra.coeff_single]
      have hne : g * a * g⁻¹ ≠ 1 := by
        intro h1
        have h2 : g * a = g := by simpa [mul_assoc] using congr_arg (· * g) h1
        exact ha (mul_left_cancel (a := g) (by simpa using h2))
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  have hcoeff_ad : (ad h x).coeff 1 = eps h * x.coeff 1 := by
    unfold ad eps
    rw [coeff_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hcoeff_conj]
  rw [hcoeff_ad, mul_assoc]
