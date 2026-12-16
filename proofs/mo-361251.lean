import OMAStatements.S_mo_361251

open Polynomial

private lemma discr_monic_deg2 (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree = 2) :
    f.discr = (f.coeff 1) ^ 2 - 4 * f.coeff 0 := by
  have hdeg : f.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]; rfl
  have hlc : f.coeff 2 = 1 := by rw [← hd]; exact hm.leadingCoeff
  rw [Polynomial.discr_of_degree_eq_two hdeg, hlc]
  ring

private lemma odd_sq_mod8 (b : ℤ) (hb : b % 2 = 1) : b ^ 2 % 8 = 1 := by
  have hq : b = 2 * (b / 2) + 1 := by omega
  set m := b / 2
  have hsq : b ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hq]; ring
  have heven : m * (m + 1) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    · rw [Int.mul_emod, Int.add_emod, hm]; norm_num
  rw [hsq]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hfm hgm hfd hgd hmap hodd
  rw [discr_monic_deg2 f hfm hfd, discr_monic_deg2 g hgm hgd]
  rw [discr_monic_deg2 f hfm hfd] at hodd
  have hc1 : (f.coeff 1 : ZMod 2) = (g.coeff 1 : ZMod 2) := by
    have := congr_arg (fun p => p.coeff 1) hmap
    simpa [Polynomial.coeff_map] using this
  have hc0 : (f.coeff 0 : ZMod 2) = (g.coeff 0 : ZMod 2) := by
    have := congr_arg (fun p => p.coeff 0) hmap
    simpa [Polynomial.coeff_map] using this
  have h1mod : f.coeff 1 ≡ g.coeff 1 [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp hc1
  have h0mod : f.coeff 0 ≡ g.coeff 0 [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp hc0
  rw [Int.ModEq] at h1mod h0mod ⊢
  rcases hodd with ⟨k, hk⟩
  have hf1_odd : f.coeff 1 % 2 = 1 := by
    by_contra h
    have h0 : f.coeff 1 % 2 = 0 := by omega
    have hsq : (f.coeff 1) ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; simp
    omega
  have hg1_odd : g.coeff 1 % 2 = 1 := by omega
  have hf1_sq : (f.coeff 1) ^ 2 % 8 = 1 := odd_sq_mod8 _ hf1_odd
  have hg1_sq : (g.coeff 1) ^ 2 % 8 = 1 := odd_sq_mod8 _ hg1_odd
  omega
