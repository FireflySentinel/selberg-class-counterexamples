module

public import SelbergOrthogonality.Induction.Finite
public import SelbergOrthogonality.Automorphic.RS.EulerWhit

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS

namespace Selberg.Induction

variable {n : ℕ}

theorem adRep_upper (v : Place) {k : ℕ} (x : RS.Idx (pr v) n k) : Upper (adRep v x) := by
  intro i j hij
  apply IsDedekindDomain.FiniteAdeleRing.ext ℚ
  intro w
  change localComponent w (adRep v x) i j = 0
  by_cases hw : w = v
  · subst w
    have hu : ((rep x : GL (Fin n) ℚ_[pr v]) : Matrix (Fin n) (Fin n) ℚ_[pr v]).IsUpperTriangular := by
      rw [rep, Units.val_mul, coe_uGL, coe_pN_ind]
      exact (uM_upper _ _).mul (blockTriangular_diagonal _)
    apply (eL v).injective
    rw [map_zero]
    change ((toP v (locG v (adRep v x)) : GL (Fin n) ℚ_[pr v]) :
      Matrix (Fin n) (Fin n) ℚ_[pr v]) i j = 0
    rw [toP_locG_adRep]
    exact hu hij
  · rw [adRep, localComponent_liftGL_ne hw, one_apply_ne (ne_of_gt (show j < i from hij))]

theorem adRep_val (v : Place) {k : ℕ} (x : RS.Idx (pr v) n k) (i : Fin n) :
    (diag v (adRep v x) i).valuation = if i ∈ x.1.1 then 1 else 0 := by
  change (((toP v (locG v (adRep v x)) : GL (Fin n) ℚ_[pr v]) :
      Matrix (Fin n) (Fin n) ℚ_[pr v]) i i).valuation = _
  rw [toP_locG_adRep, rep, Units.val_mul, coe_uGL, coe_pN_ind, Matrix.mul_diagonal]
  by_cases h : i ∈ x.1.1 <;> simp [uM, ind, h, Padic.valuation_one]

theorem finChar_rep (α : ℕ → Fin n → ℂ) (v : Place) {k : ℕ} (x : RS.Idx (pr v) n k) :
    finChar α (adRep v x) = ∏ i ∈ x.1.1, normChar α (pr v) i := by
  rw [finChar, finprod_eq_single _ v]
  · rw [component, ← Finset.prod_ite_mem_eq x.1.1]
    apply prod_congr rfl
    intro i _
    rw [adRep_val]
    split <;> simp
  · intro w hw
    exact prod_eq_one fun i _ => by
      simp [diag, adRep, localComponent_liftGL_ne hw, Padic.valuation_one]

theorem char_sum (α : ℕ → Fin n → ℂ) (v : Place) {k : ℕ} (hk : k ≤ n) :
    ∑ r ∈ adR v n k, finChar α r = satakeCoef n (pr v) k (α (pr v)) := by
  let q : ℂ := Real.sqrt (pr v)
  have hq : q ^ 2 = (pr v : ℂ) := by
    rw [show q = (Real.sqrt (pr v) : ℂ) by rfl, ← Complex.ofReal_pow, Real.sq_sqrt
      (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hq0 : q ≠ 0 := by
    have hp := (Fact.out : (pr v).Prime).pos
    unfold q; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
  simp only [adR, sum_map, Function.Embedding.coeFn_mk, finChar_rep]
  rw [Fintype.sum_sigma,
    satakeCoef, ← sqrt_pow_eq, RS.esymm_eq, mul_sum, ← Finset.sum_coe_sort (powersetCard k (univ : Finset (Fin n)))]
  apply sum_congr rfl
  intro t _
  have ht := (mem_powersetCard.mp t.2).2
  have e := two_card_pos t.1
  rw [ht] at e
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [normChar, prod_mul_distrib]
  have hz (s : Finset (Fin n)) :
      (∏ i ∈ s, q ^ (-((n : ℤ) - 1 - 2 * i.val))) =
        q ^ (-(∑ i ∈ s, ((n : ℤ) - 1 - 2 * i.val))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, ih, neg_add, zpow_add₀ hq0]
  have hpow : (pr v : ℂ) ^ Fintype.card (Pos t.1) *
      q ^ (-(∑ i ∈ t.1, ((n : ℤ) - 1 - 2 * i.val))) = q ^ (k * (n - k)) := by
    rw [← hq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ hq0, ← zpow_natCast q (k * (n - k))]
    congr 1
    push_cast [Nat.cast_sub hk]
    linarith
  rw [hz t.1, mul_left_comm, hpow, mul_comm]

def sectionFn (f : GL (Fin n) ℝ → ℂ) (α : ℕ → Fin n → ℂ) : Fn n :=
  fun g => f g.1 * spherical α g.2

theorem fixed_section (f : GL (Fin n) ℝ → ℂ) {α : ℕ → Fin n → ℂ} (hα : UnitsAt α) :
    ∀ u ∈ Kf n, rightFinite u (sectionFn f α) = sectionFn f α := by
  intro u hu
  funext g
  simp only [rightFinite, sectionFn, spherical_right hα _ hu]

theorem eigen_section (f : GL (Fin n) ℝ → ℂ) {α : ℕ → Fin n → ℂ} (hα : UnitsAt α)
    (v : Place) {k : ℕ} (hk : k ≤ n) :
    ∑ r ∈ adR v n k, rightFinite r (sectionFn f α) =
      satakeCoef n (pr v) k (α (pr v)) • sectionFn f α := by
  have hi := isCosetReps_adR v hk
  have hkf := localMaximalCompact_le_Kf (n := n) v
  have hs : ∀ u ∈ Kf n, ∃ κ ∈ localMaximalCompact v, ∃ u' ∈ Kf n,
      localComponent v u' = 1 ∧ u = κ * u' := by
    simpa using split_Kf hkf
  have hfix := heckeL_level hi hkf hs (fixed_section f hα)
  funext g
  obtain ⟨a,ha,j,hj,hg⟩ := finite_iw g.2
  have h := congrFun (hfix j hj) (g.1, a)
  rw [heckeL_apply] at h
  change (∑ r ∈ adR v n k, rightFinite r (sectionFn f α)) (g.1, g.2) = _
  rw [hg, show (∑ r ∈ adR v n k, rightFinite r (sectionFn f α)) (g.1, a * j) = _ from h]
  simp only [Finset.sum_apply, rightFinite, Pi.smul_apply, smul_eq_mul, sectionFn, hg, spherical_iw hα ha hj,
    spherical_left hα ha]
  rw [← char_sum α v hk, Finset.sum_mul]
  apply sum_congr rfl
  intro r hr
  obtain ⟨x, -, rfl⟩ := mem_map.mp hr
  have hr' := spherical_iw hα (adRep_upper v x) (Kf n).one_mem
  rw [mul_one] at hr'
  simp only [Function.Embedding.coeFn_mk, hr']
  ring

theorem satake_section {V W : Submodule ℂ (Fn n)} (h : IrredPair V W)
    {f : GL (Fin n) ℝ → ℂ} {α : ℕ → Fin n → ℂ} (hα : UnitsAt α)
    (hv : sectionFn f α ∈ V) (hw : sectionFn f α ∉ W) (p : ℕ) : SatakeAt V W p (α p) := by
  apply satakeAt_of_eigen h hv hw
  · intro v _ κ hκ
    rw [fixed_section f hα _ (localMaximalCompact_le_Kf v hκ), sub_self]
    exact W.zero_mem
  · intro v hvp k _ hk
    obtain rfl := pr_eq hvp
    refine ⟨_, isCosetReps_adR v hk, ?_⟩
    rw [eigen_section f hα v hk, satakeCoef, sub_self]
    exact W.zero_mem

end Selberg.Induction
