module
public import SelbergOrthogonality.Automorphic.RS.JpssAssemble

@[expose] public section
noncomputable section
open Filter Topology Set Finset Rat.HeightOneSpectrum
open scoped ComplexConjugate ENNReal
namespace Selberg.Automorphic.RS
open Selberg Selberg.Automorphic.JPSS Selberg.Automorphic.Reduce

variable {n : ℕ}

theorem fRS_norm_jcoef (N : ℕ) (β : ℕ → Fin n → ℂ) (σ : ℝ) (v : Place)
    (l : Fin n → ℕ) (hv : N ≤ pr v) :
    ‖fRS σ β β v (natZ l)‖ =
    ‖jcoef 0 N β β (pr v) l‖ * ((pr v : ℝ) ^ (-σ)) ^ (∑ i, l i) := by
  have hp : (pr v).Prime := Fact.out
  have hq : (0 : ℝ) < √(pr v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hw : goodW (pr v) (β (pr v)) (natZ l) = sph (pr v) (β (pr v)) l := by
    by_cases hl : Antitone l
    · rw [goodW_natZ _ _ hl]; simp [sph, hl]
    · rw [goodW_of_not_antitone _ _ (mt antitone_natZ.mp hl)]; simp [sph, hl]
  rw [fRS, hw, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (cR_nonneg _ _ _), cR_natZ _ hp.pos]
  rw [norm_jcoef (m := n) 0 N β β hp.ne_zero l, padv_self]
  simp only [aw, hv, ↓reduceIte]
  rw [show 2 * cw l = cw l + cw l by ring, zpow_add₀ hq.ne']
  ring

theorem val_posNat (p : ℕ) (hp : p.Prime) (a : ℕ) :
    padicValRat p (a : ℚ) = (a.factorization p : ℤ) := by
  rw [← padicValRat_of_nat, Nat.factorization_def _ hp]

theorem diagSum : DiagSum := by
  classical
  intro n N β hd σ hσ
  let f : Place → (Fin n → ℤ) → ℂ := fun v μ =>
    if v ∈ placesBelow N then if μ = 0 then 1 else 0 else fRS σ β β v μ
  have hf0 : ∀ v, f v 0 = 1 := fun v => by by_cases hv : v ∈ placesBelow N <;> simp [f, hv, fRS_zero]
  have hfP : ∏' v, ∑' μ, ‖f v μ‖ₑ ≠ ⊤ := by
    have e : (fun v => ∑' μ, ‖f v μ‖ₑ) = {v | v ∉ placesBelow N}.mulIndicator
        (fun v => ∑' μ, ‖fRS σ β β v μ‖ₑ) := by
      funext v
      by_cases hv : v ∈ placesBelow N
      · rw [Set.mulIndicator_of_notMem (show v ∉ {v | v ∉ placesBelow N} from by simpa using hv)]
        simp only [f, hv, ↓reduceIte]
        simp [apply_ite, tsum_ite_eq]
      · rw [Set.mulIndicator_of_mem (show v ∈ {v | v ∉ placesBelow N} from hv)]
        simp [f, hv]
    rw [e, ← _root_.tprod_subtype]
    exact hd σ hσ
  have hsum := summable_norm_finsupp_prod f hf0 hfP
  let P : Set (Fin n → ℕ) := {t | ∀ i, t i ≠ 0}
  let g : P → (Place →₀ (Fin n → ℤ)) := fun t =>
    posQEquiv ⟨fun i => (t.1 i : ℚ), fun i => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (t.2 i))⟩
  have hg : Function.Injective g := by
    intro t u e
    apply Subtype.ext
    funext i
    have e' := congrArg (fun x : PosQ n => x.1 i) (posQEquiv.injective e)
    change (t.1 i : ℚ) = (u.1 i : ℚ) at e'
    exact_mod_cast e'
  have hval (t : P) (v : Place) : g t v = natZ (fun i => (t.1 i).factorization (pr v)) := by
    funext i
    exact val_posNat (pr v) Fact.out (t.1 i)
  have hsup (t : P) (v : Place) : v ∈ (g t).support ↔ pr v ∈ (∏ i, t.1 i).primeFactors := by
    rw [Finsupp.mem_support_iff, hval, ← Nat.support_factorization, Finsupp.mem_support_iff,
      Nat.factorization_prod_apply (fun i _ => t.2 i)]
    constructor
    · intro h hh
      apply h
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp hh i (mem_univ i)
      simp [natZ, hi]
    · intro h hh
      apply h
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := congrFun hh i
      change ((t.1 i).factorization (pr v) : ℤ) = 0 at hi
      exact_mod_cast hi
  have hprod : ∀ t : P, ‖(g t).prod f‖ =
      ‖eulerCoef (jcoef 0 N β β) t.1 * (((∏ i, t.1 i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ := by
    intro t
    have htn : (∏ i, t.1 i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => t.2 i
    rw [Finsupp.prod, norm_prod, norm_mul, eulerCoef, norm_prod,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero htn), Complex.neg_re, Complex.ofReal_re]
    have hpw : ((∏ i, t.1 i : ℕ) : ℝ) ^ (-σ) =
        ∏ p ∈ (∏ i, t.1 i).primeFactors, ((p : ℝ) ^ (-σ)) ^ ((∏ i, t.1 i).factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self htn]
      rw [Finsupp.prod, Nat.cast_prod, ← Real.finsetProd_rpow]
      · refine prod_congr rfl fun p hp => ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm,
          Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      · intro p hp; positivity
    rw [hpw, ← prod_mul_distrib]
    refine Finset.prod_bij (fun v _ => pr v) (fun v hv => (hsup t v).mp hv) ?_ ?_ ?_
    · intro v hv w hw e
      exact primesEquiv.injective (Subtype.ext e)
    · intro p hp
      have e := JPSS.pr_symm p (Nat.prime_of_mem_primeFactors hp)
      exact ⟨primesEquiv.symm ⟨p, Nat.prime_of_mem_primeFactors hp⟩,
        (hsup t _).mpr (by rw [e]; exact hp), e⟩
    · intro v hv
      have hpp : (pr v).Prime := Fact.out
      have eq0 : (∏ i, t.1 i).factorization (pr v) = ∑ i, (t.1 i).factorization (pr v) :=
        Nat.factorization_prod_apply (fun i _ => t.2 i)
      rw [hval, eq0]
      by_cases hN : v ∈ placesBelow N
      · have hl : (fun i => (t.1 i).factorization (pr v)) ≠ 0 := by
          intro h0
          apply (Finsupp.mem_support_iff.mp hv)
          rw [hval, h0, natZ_zero]
        have hh : natZ (fun i => (t.1 i).factorization (pr v)) ≠ 0 := by
          intro e
          apply hl
          funext i
          have hi := congrFun e i
          change ((t.1 i).factorization (pr v) : ℤ) = 0 at hi
          exact_mod_cast hi
        simp only [f, ite_eq_left hN, ite_eq_right hh]
        rw [jcoef_of_lt (m := n) 0 N β β (mem_placesBelow.mp hN) hl, norm_zero, zero_mul]
      · simp only [f, hN, ite_false]
        exact fRS_norm_jcoef N β σ v _ (not_lt.mp fun e => hN (mem_placesBelow.mpr e))
  have hsub : Summable fun t : P => ‖eulerCoef (jcoef 0 N β β) t.1 *
      (((∏ i, t.1 i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ := (hsum.comp_injective hg).congr hprod
  refine ((summable_subtype_iff_indicator (s := P) (f := fun t =>
    ‖eulerCoef (jcoef 0 N β β) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖)).mp hsub).congr fun t => ?_
  by_cases ht : t ∈ P
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    have hz : ∏ i, t i = 0 := by
      by_contra hn
      exact ht fun i => Finset.prod_ne_zero_iff.mp hn i (mem_univ i)
    rw [hz, Nat.cast_zero, Complex.zero_cpow (by exact_mod_cast (neg_ne_zero.mpr (by linarith : σ ≠ 0))), mul_zero, norm_zero]

end Selberg.Automorphic.RS
