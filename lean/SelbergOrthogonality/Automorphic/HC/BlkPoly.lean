module

public import SelbergOrthogonality.Automorphic.HC.Main
public import SelbergOrthogonality.Automorphic.Reduce.HCFin
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

open Selberg Selberg.Automorphic.Cusp
open scoped IsMulCommutative

section Gen

variable {K : Type*} [CommRing K] [Algebra ℚ K] [Algebra ℂ K]

theorem tower_rat : IsScalarTower ℚ ℂ K :=
  IsScalarTower.of_algebraMap_eq fun q =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ K) ((algebraMap ℂ K).comp (algebraMap ℚ ℂ))) q

theorem isIntegral_blocks {a b : ℕ} {α β : ℕ → K} (ha : α 0 = a) (hb : β 0 = b)
    (hva : ∀ J, a < J → newt a α J = 0) (hvb : ∀ J, b < J → newt b β J = 0)
    (hm : ∀ j, IsIntegral ℂ (newt (a + b) (mu α β) j)) (r : ℕ) :
    IsIntegral ℂ (α r) ∧ IsIntegral ℂ (β r) := by
  have := tower_rat (K := K)
  set IC := integralClosure ℂ K
  let c : ℕ → IC := fun j => ⟨_, hm j⟩
  have hc0 : c 0 = 1 := Subtype.ext (newt_zero _ _)
  have hM := revP_monic (a + b) c hc0
  have hmap : (revP (a + b) c).map (algebraMap IC K) =
      revP a (newt a α) * revP b (newt b β) := by
    rw [map_revP, revP_mul hva hvb]
    congr 1
    funext j
    exact newt_mu ha hb hva hvb j
  have hA := revP_monic a (newt a α) (newt_zero _ _)
  have hB := revP_monic b (newt b β) (newt_zero _ _)
  have hpa : ∀ i, newt a α i ∈ IC := by
    intro i
    by_cases hi : i ≤ a
    · rw [← revP_coeff a (newt a α) hi, mem_integralClosure_iff]
      exact isIntegral_trans _ (Polynomial.isIntegral_coeff_of_dvd _ _ hM hA ⟨_, hmap⟩ _)
    · rw [hva i (by omega)]
      exact IC.zero_mem
  have hpb : ∀ i, newt b β i ∈ IC := by
    intro i
    by_cases hi : i ≤ b
    · rw [← revP_coeff b (newt b β) hi, mem_integralClosure_iff]
      exact isIntegral_trans _
        (Polynomial.isIntegral_coeff_of_dvd _ _ hM hB ⟨_, by rw [hmap, mul_comm]⟩ _)
    · rw [hvb i (by omega)]
      exact IC.zero_mem
  have hla : Algebra.adjoin ℚ (Set.range (newt a α)) ≤ IC.restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hpa i)
  have hlb : Algebra.adjoin ℚ (Set.range (newt b β)) ≤ IC.restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hpb i)
  refine ⟨(mem_integralClosure_iff ℂ K).mp (hla (h_mem_adjoin a α ?_ r)),
    (mem_integralClosure_iff ℂ K).mp (hlb (h_mem_adjoin b β ?_ r))⟩
  · rw [ha]
    exact Subalgebra.natCast_mem _ _
  · rw [hb]
    exact Subalgebra.natCast_mem _ _

end Gen

theorem exists_monic_of_quot {K : Type*} [CommRing K] [Algebra ℂ K] {I : Ideal K} {x : K}
    (h : IsIntegral ℂ (Ideal.Quotient.mk I x)) :
    ∃ Q : Polynomial ℂ, Q.Monic ∧ Polynomial.aeval x Q ∈ I := by
  obtain ⟨Q, hQ, hx⟩ := h
  refine ⟨Q, hQ, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ,
    ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
  exact hx

theorem int_of_mem {K : Type*} [CommRing K] [Algebra ℂ K] {I : Ideal K} {x : K}
    {R : Polynomial ℂ} (hR : R.Monic) (h : Polynomial.aeval x R ∈ I) :
    IsIntegral ℂ (Ideal.Quotient.mk I x) :=
  ⟨R, hR, by
    rw [← Polynomial.aeval_def, ← Ideal.Quotient.mkₐ_eq_mk ℂ, Polynomial.aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h⟩

theorem pow_sub_mem {M : Type*} [AddCommGroup M] [Module ℂ M] {J : Submodule ℂ M}
    {X X' : Module.End ℂ M} (hX : ∀ v ∈ J, X v ∈ J) (hd : ∀ v, (X - X') v ∈ J) :
    ∀ (k : ℕ) (v : M), (X ^ k - X' ^ k) v ∈ J := by
  intro k
  induction k with
  | zero => intro v; rw [pow_zero, pow_zero, sub_self, LinearMap.zero_apply]; exact J.zero_mem
  | succ k ih =>
    intro v
    have e : X ^ (k + 1) - X' ^ (k + 1) = X * (X ^ k - X' ^ k) + (X - X') * X' ^ k := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      abel
    rw [e, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
    exact J.add_mem (hX _ (ih v)) (hd _)

theorem aeval_sub_mem {M : Type*} [AddCommGroup M] [Module ℂ M] {J : Submodule ℂ M}
    {X X' : Module.End ℂ M} (hX : ∀ v ∈ J, X v ∈ J) (hd : ∀ v, (X - X') v ∈ J)
    (R : Polynomial ℂ) (v : M) :
    (Polynomial.aeval X R - Polynomial.aeval X' R) v ∈ J := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm, LinearMap.add_apply]
    exact J.add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub, Module.End.mul_apply,
      Module.algebraMap_end_apply]
    exact J.smul_mem c (pow_sub_mem hX hd k v)

theorem commute_gtr_of {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] {e : ι → ι → R}
    {S : Finset ι} {x : R} (hx : ∀ i j, Commute x (e i j)) (r : ℕ) : Commute x (gtr e S r) := by
  have h : ∀ r i j, Commute x (pw e S r i j) := by
    intro r
    induction r with
    | zero =>
      intro i j
      rw [pw_zero]
      split_ifs
      · exact Commute.one_right x
      · exact Commute.zero_right x
    | succ r ih =>
      intro i j
      rw [pw_succ]
      exact Commute.sum_right _ _ _ fun l _ => (hx i l).mul_right (ih l j)
  exact Commute.sum_right _ _ _ fun i _ => h r i i

variable {n : ℕ}

abbrev SubC (n a : ℕ) : Type :=
  @Subalgebra ℂ (Module.End ℂ (SS n a)) _ (Ring.toSemiring (R := Module.End ℂ (SS n a))) _

def cas (n a k : ℕ) : Module.End ℂ (SS n a) := gtr (Dop a) univ k

theorem cas_commute (a k l : ℕ) : Commute (cas n a k) (cas n a l) :=
  commute_gtr_of (fun i j => (commute_e_gtr (glRel_Dop (n := n) a) univ (p := i) (q := j) (by simp) k).symm) l

def Phi (n a : ℕ) (P : ℕ → Polynomial ℂ) : Submodule ℂ (SS n a) where
  carrier := {ψ | ∀ k, 1 ≤ k → k ≤ n → Polynomial.aeval (cas n a k) (P k) ψ = 0}
  add_mem' {ψ χ} hψ hχ k h1 h2 := by rw [map_add, hψ k h1 h2, hχ k h1 h2, add_zero]
  zero_mem' k _ _ := map_zero _
  smul_mem' c ψ hψ k h1 h2 := by rw [map_smul, hψ k h1 h2, smul_zero]

def casGen (n a : ℕ) : Set (Module.End ℂ (SS n a)) := {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = cas n a k}

def Cc (n a : ℕ) : SubC n a := Algebra.adjoin ℂ (casGen n a)

instance Cc_ring (a : ℕ) : Ring (Cc n a) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (SS n a)) _ _ _ (Cc n a)

instance Cc_alg (a : ℕ) : Algebra ℂ (Cc n a) :=
  @Subalgebra.algebra ℂ (Module.End ℂ (SS n a)) _ _ _ (Cc n a)

instance Cc_comm (a : ℕ) : IsMulCommutative (Cc n a) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro x ⟨k, -, -, rfl⟩ y ⟨l, -, -, rfl⟩ _
    exact cas_commute a k l)

instance Cc_commRing (a : ℕ) : CommRing (Cc n a) :=
  @IsMulCommutative.instCommRing _ (Cc_ring a) (Cc_comm a)

def Jc (n a : ℕ) (P : ℕ → Polynomial ℂ) : Ideal (Cc n a) where
  carrier := {x | ∀ y : Cc n a, ∀ ψ ∈ Phi n a P, (Cc n a).val (x * y) ψ = 0}
  add_mem' {x x'} hx hx' y ψ hψ := by
    rw [add_mul, map_add, LinearMap.add_apply, hx y ψ hψ, hx' y ψ hψ, add_zero]
  zero_mem' y ψ _ := by rw [zero_mul, map_zero]; rfl
  smul_mem' c x hx y ψ hψ := by
    rw [smul_eq_mul, mul_assoc, map_mul, Module.End.mul_apply, hx y ψ hψ, map_zero]

theorem Cc_int {P : ℕ → Polynomial ℂ} (hP : ∀ k, 1 ≤ k → k ≤ n → P k ≠ 0) (a : ℕ)
    {x : Module.End ℂ (SS n a)} (hx : x ∈ Cc n a) :
    IsIntegral ℂ (Ideal.Quotient.mk (Jc n a P) ⟨x, hx⟩) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, h1, h2, rfl⟩ := hx
    refine IsAlgebraic.isIntegral ⟨P k, hP k h1 h2, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    intro y ψ hψ
    rw [mul_comm, map_mul, Module.End.mul_apply, ← Polynomial.aeval_algHom_apply]
    show (Cc n a).val y (Polynomial.aeval (cas n a k) (P k) ψ) = 0
    rw [hψ k h1 h2, map_zero]
  | algebraMap r =>
    have e : (⟨algebraMap ℂ (Module.End ℂ (SS n a)) r, Subalgebra.algebraMap_mem _ r⟩ : Cc n a) =
        algebraMap ℂ (Cc n a) r := rfl
    rw [e, ← Ideal.Quotient.mkₐ_eq_mk ℂ, AlgHom.commutes]
    exact isIntegral_algebraMap
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Cc n a) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, RingHom.map_add]
    exact ihx.add ihy
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Cc n a) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, RingHom.map_mul]
    exact ihx.mul ihy

theorem newtCas_mem (a j : ℕ) : newt n (cas n a) j ∈ Cc n a := by
  have h := newt_cas_mem (n := n) (a := a) ((Cc n a).restrictScalars ℚ)
    (fun r h1 h2 => (Subalgebra.mem_restrictScalars ℚ).mpr
      (Algebra.subset_adjoin ⟨r, h1, h2, rfl⟩)) j
  exact (Subalgebra.mem_restrictScalars ℚ).mp h

theorem exists_R {P : ℕ → Polynomial ℂ} (hP : ∀ k, 1 ≤ k → k ≤ n → P k ≠ 0) (a j : ℕ) :
    ∃ R : Polynomial ℂ, R.Monic ∧
      ∀ ψ ∈ Phi n a P, Polynomial.aeval (newt n (cas n a) j) R ψ = 0 := by
  obtain ⟨R, hR, hmem⟩ := exists_monic_of_quot (Cc_int hP a (newtCas_mem (n := n) a j))
  refine ⟨R, hR, fun ψ hψ => ?_⟩
  have h := hmem 1 ψ hψ
  rw [mul_one, ← Polynomial.aeval_algHom_apply] at h
  exact h

def C0c (n a : ℕ) : SubC n a := Algebra.adjoin ℂ (Set.range (αS n a) ∪ Set.range (βS n a))

instance C0c_ring (a : ℕ) : Ring (C0c n a) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (SS n a)) _ _ _ (C0c n a)

instance C0c_alg (a : ℕ) : Algebra ℂ (C0c n a) :=
  @Subalgebra.algebra ℂ (Module.End ℂ (SS n a)) _ _ _ (C0c n a)

instance C0c_comm (a : ℕ) : IsMulCommutative (C0c n a) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro x hx y hy _
    have hx' : x ∈ C0 n a := Algebra.subset_adjoin hx
    have hy' : y ∈ C0 n a := Algebra.subset_adjoin hy
    exact congrArg Subtype.val (mul_comm (⟨x, hx'⟩ : C0 n a) ⟨y, hy'⟩))

instance C0c_commRing (a : ℕ) : CommRing (C0c n a) :=
  @IsMulCommutative.instCommRing _ (C0c_ring a) (C0c_comm a)

instance C0c_algQ (a : ℕ) : Algebra ℚ (C0c n a) := Algebra.compHom (C0c n a) (algebraMap ℚ ℂ)

theorem C0_sub (a : ℕ) {x : Module.End ℂ (SS n a)} (hx : x ∈ C0 n a) : x ∈ C0c n a := by
  have h : C0 n a ≤ (C0c n a).restrictScalars ℚ :=
    Algebra.adjoin_le fun y hy => (Subalgebra.mem_restrictScalars ℚ).mpr (Algebra.subset_adjoin hy)
  exact (Subalgebra.mem_restrictScalars ℚ).mp (h hx)

theorem C0c_presJ (a : ℕ) {x : Module.End ℂ (SS n a)} (hx : x ∈ C0c n a) :
    ∀ ψ ∈ Jvec a, x ψ ∈ Jvec a := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact C0_le_presJ a (Algebra.subset_adjoin hx)
  | algebraMap r =>
    intro ψ hψ
    rw [Module.algebraMap_end_apply]
    exact (Jvec a).smul_mem r hψ
  | add x y _ _ hx hy =>
    intro ψ hψ
    rw [LinearMap.add_apply]
    exact (Jvec a).add_mem (hx ψ hψ) (hy ψ hψ)
  | mul x y _ _ hx hy =>
    intro ψ hψ
    rw [Module.End.mul_apply]
    exact hx _ (hy ψ hψ)

def Ic (n a : ℕ) (P : ℕ → Polynomial ℂ) : Ideal (C0c n a) where
  carrier := {x | ∀ y : C0c n a, ∀ ψ ∈ Phi n a P, (C0c n a).val (x * y) ψ ∈ Jvec a}
  add_mem' {x x'} hx hx' y ψ hψ := by
    rw [add_mul, map_add, LinearMap.add_apply]
    exact (Jvec a).add_mem (hx y ψ hψ) (hx' y ψ hψ)
  zero_mem' y ψ _ := by
    rw [zero_mul, map_zero]
    exact (Jvec a).zero_mem
  smul_mem' c x hx y ψ hψ := by
    rw [smul_eq_mul, mul_assoc, map_mul, Module.End.mul_apply]
    exact C0c_presJ a c.2 _ (hx y ψ hψ)

def valQ (a : ℕ) : C0c n a →ₐ[ℚ] Module.End ℂ (SS n a) :=
  { (C0c n a).val.toRingHom with
    commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat
      ((C0c n a).val.toRingHom.comp (algebraMap ℚ (C0c n a)))
      (algebraMap ℚ (Module.End ℂ (SS n a)))) q }

def αc (n a r : ℕ) : C0c n a := ⟨αS n a r, Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)⟩

def βc (n a r : ℕ) : C0c n a := ⟨βS n a r, Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)⟩

theorem αc_zero {a : ℕ} (ha : a ≤ n) : αc n a 0 = (a : C0c n a) :=
  Subtype.ext (by
    show αS n a 0 = valQ a (a : C0c n a)
    rw [αS_zero ha, map_natCast])

theorem βc_zero {a : ℕ} (ha : a ≤ n) : βc n a 0 = ((n - a : ℕ) : C0c n a) :=
  Subtype.ext (by
    show βS n a 0 = valQ a ((n - a : ℕ) : C0c n a)
    rw [βS_zero ha, map_natCast])

theorem αc_newt {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : a < J) : newt a (αc n a) J = 0 :=
  Subtype.ext (by
    show valQ a (newt a (αc n a) J) = valQ a 0
    rw [map_newt (R := C0c n a) (R' := Module.End ℂ (SS n a)) (valQ a), map_zero]
    exact gelfand_α ha hJ)

theorem βc_newt {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : n - a < J) : newt (n - a) (βc n a) J = 0 :=
  Subtype.ext (by
    show valQ a (newt (n - a) (βc n a) J) = valQ a 0
    rw [map_newt (R := C0c n a) (R' := Module.End ℂ (SS n a)) (valQ a), map_zero]
    exact gelfand_β ha hJ)

theorem valQ_mu (a r : ℕ) : valQ a (mu (αc n a) (βc n a) r) = parMu (Dop a) (Lblk n a) r := by
  simp only [mu, map_sub, map_add, map_sum, map_mul]
  rfl

theorem newt_diff (a j : ℕ) :
    newt n (gtr (Dop (n := n) a) univ) j - newt n (parMu (Dop a) (Lblk n a)) j ∈ JP a := by
  have hh : ∀ r, gtr (Dop (n := n) a) univ r - parMu (Dop a) (Lblk n a) r ∈ JP a :=
    fun r => mem_JPg.mp (ParJ.gtr_congr (glRel_Dop a) (parJ_Dop a) r)
  have hh' : ∀ r, parMu (Dop (n := n) a) (Lblk n a) r ∈
      leftStab (R := Module.End ℂ (SS n a)) (JP a) :=
    fun r => C0_leftStab a (parMu_mem_C0 a r)
  exact newt_congr (R := Module.End ℂ (SS n a)) (JP_mul a) hh hh' n j

theorem mc_mem_Ic {P : ℕ → Polynomial ℂ} (hP : ∀ k, 1 ≤ k → k ≤ n → P k ≠ 0) (a j : ℕ) :
    ∃ R : Polynomial ℂ, R.Monic ∧
      Polynomial.aeval (newt n (mu (αc n a) (βc n a)) j) R ∈ Ic n a P := by
  obtain ⟨R, hR, hRψ⟩ := exists_R hP a j
  refine ⟨R, hR, fun y ψ hψ => ?_⟩
  rw [mul_comm, map_mul, Module.End.mul_apply]
  refine C0c_presJ a y.2 _ ?_
  rw [← Polynomial.aeval_algHom_apply]
  have e : (C0c n a).val (newt n (mu (αc n a) (βc n a)) j) =
      newt n (parMu (Dop (n := n) a) (Lblk n a)) j := by
    show valQ a (newt n (mu (αc n a) (βc n a)) j) = _
    rw [map_newt (R := C0c n a) (R' := Module.End ℂ (SS n a)) (valQ a)]
    simp only [valQ_mu]
  rw [e]
  have hX : ∀ v ∈ Jvec a, newt n (parMu (Dop (n := n) a) (Lblk n a)) j v ∈ Jvec a :=
    C0_le_presJ a (newt_mem (R := Module.End ℂ (SS n a)) (C0 n a) (parMu_mem_C0 a) n j)
  have hd : ∀ v, (newt n (parMu (Dop (n := n) a) (Lblk n a)) j - newt n (cas n a) j) v ∈ Jvec a := by
    intro v
    have h := (Jvec a).neg_mem (newt_diff a j v)
    rw [LinearMap.sub_apply, neg_sub] at h
    rw [LinearMap.sub_apply]
    exact h
  have hcong := aeval_sub_mem (M := SS n a) (J := Jvec a) hX hd R ψ
  rw [LinearMap.sub_apply, hRψ ψ hψ, sub_zero] at hcong
  exact hcong

theorem blocks_int {P : ℕ → Polynomial ℂ} (hP : ∀ k, 1 ≤ k → k ≤ n → P k ≠ 0) {a : ℕ}
    (ha : a ≤ n) (r : ℕ) :
    IsIntegral ℂ (Ideal.Quotient.mk (Ic n a P) (αc n a r)) ∧
      IsIntegral ℂ (Ideal.Quotient.mk (Ic n a P) (βc n a r)) := by
  set f := Ideal.Quotient.mkₐ ℚ (Ic n a P)
  have hf : ∀ x, Ideal.Quotient.mk (Ic n a P) x = f x := fun x => rfl
  have hmu : (fun r => f (mu (αc n a) (βc n a) r)) = mu (fun r => f (αc n a r)) (fun r => f (βc n a r)) := by
    funext r
    simp only [mu, map_sub, map_add, map_sum, map_mul]
  have h0a : f (αc n a 0) = (a : C0c n a ⧸ Ic n a P) := by rw [αc_zero ha, map_natCast]
  have h0b : f (βc n a 0) = ((n - a : ℕ) : C0c n a ⧸ Ic n a P) := by rw [βc_zero ha, map_natCast]
  have hva : ∀ J, a < J → newt a (fun r => f (αc n a r)) J = 0 := fun J hJ => by
    rw [← map_newt f, αc_newt ha hJ, map_zero]
  have hvb : ∀ J, n - a < J → newt (n - a) (fun r => f (βc n a r)) J = 0 := fun J hJ => by
    rw [← map_newt f, βc_newt ha hJ, map_zero]
  have hm : ∀ j, IsIntegral ℂ (newt (a + (n - a)) (mu (fun r => f (αc n a r)) (fun r => f (βc n a r))) j) := by
    intro j
    rw [← hmu, ← map_newt f, Nat.add_sub_cancel' ha, ← hf]
    obtain ⟨R, hR, hmem⟩ := mc_mem_Ic hP a j
    exact int_of_mem hR hmem
  rw [hf, hf]
  exact isIntegral_blocks h0a h0b hva hvb hm r

theorem C0c_int {P : ℕ → Polynomial ℂ} (hP : ∀ k, 1 ≤ k → k ≤ n → P k ≠ 0) {a : ℕ}
    (ha : a ≤ n) {x : Module.End ℂ (SS n a)} (hx : x ∈ C0c n a) :
    IsIntegral ℂ (Ideal.Quotient.mk (Ic n a P) ⟨x, hx⟩) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact (blocks_int hP ha r).1
    · exact (blocks_int hP ha r).2
  | algebraMap r =>
    have e : (⟨algebraMap ℂ (Module.End ℂ (SS n a)) r, Subalgebra.algebraMap_mem _ r⟩ : C0c n a) =
        algebraMap ℂ (C0c n a) r := rfl
    rw [e, ← Ideal.Quotient.mkₐ_eq_mk ℂ, AlgHom.commutes]
    exact isIntegral_algebraMap
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : C0c n a) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, RingHom.map_add]
    exact ihx.add ihy
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : C0c n a) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, RingHom.map_mul]
    exact ihx.mul ihy

theorem iterSS {a : ℕ} {T : Module.End ℂ (SS n a)} {t : Fn n → Fn n}
    (hT : ∀ f : SS n a, ((T f : SS n a) : Fn n) = t f) (k : ℕ) (f : SS n a) :
    (((T ^ k) f : SS n a) : Fn n) = t^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hT, Function.iterate_succ_apply]

theorem polyActSS {a : ℕ} {T : Module.End ℂ (SS n a)} {t : Fn n → Fn n}
    (hT : ∀ f : SS n a, ((T f : SS n a) : Fn n) = t f) (P : Polynomial ℂ) (f : SS n a) :
    Reduce.polyAct P t f = ((Polynomial.aeval T P f : SS n a) : Fn n) := by
  rw [Reduce.polyAct, Polynomial.sum_over_range (f := fun i c => c • t^[i] (f : Fn n)) P
    (fun i => zero_smul ℂ _), Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, iterSS hT]

theorem phi_of {a : ℕ} {P : ℕ → Polynomial ℂ} {φ : Fn n} (h1 : RealSmooth φ) (h2 : NInv a φ)
    (hPφ : ∀ k, 1 ≤ k → k ≤ n → Reduce.polyAct (P k) (casimir k) φ = 0) :
    (⟨φ, h1, h2⟩ : SS n a) ∈ Phi n a P := by
  intro k hk1 hk2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  apply Subtype.ext
  rw [← polyActSS (t := casimir (k' + 1)) (fun f => ?_) (P (k' + 1)) ⟨φ, h1, h2⟩]
  · exact hPφ _ hk1 hk2
  · rw [casimir_eq_blkCas, blkCas_eq a id k' f]
    rfl

theorem blk_Q {P : ℕ → Polynomial ℂ} (hP : ∀ k, 1 ≤ k → k ≤ n → P k ≠ 0) {a : ℕ} (ha : a ≤ n)
    {m : ℕ} (σ : Fin m → Fin n)
    (hσ : ∀ k, gtr (fun i j => Dop (n := n) a (σ i) (σ j)) univ k ∈ C0 n a) :
    ∃ Q : ℕ → Polynomial ℂ, (∀ k, Q k ≠ 0) ∧ ∀ φ : Fn n, RealSmooth φ → NInv a φ →
      (∀ k, 1 ≤ k → k ≤ n → Reduce.polyAct (P k) (casimir k) φ = 0) →
      ∀ k, 1 ≤ k → ∀ g : AdelicGL n, BlkDiag a g.1 → Reduce.polyAct (Q k) (blkCas σ k) φ g = 0 := by
  have hex : ∀ k, ∃ R : Polynomial ℂ, R.Monic ∧
      Polynomial.aeval (⟨_, C0_sub a (hσ k)⟩ : C0c n a) R ∈ Ic n a P :=
    fun k => exists_monic_of_quot (C0c_int hP ha _)
  choose Q hQm hQ using hex
  refine ⟨Q, fun k => (hQm k).ne_zero, fun φ h1 h2 hPφ k hk g hg => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hJ := hQ (k' + 1) 1 ⟨φ, h1, h2⟩ (phi_of h1 h2 hPφ)
  rw [mul_one, ← Polynomial.aeval_algHom_apply] at hJ
  change Reduce.polyAct (Q (k' + 1)) (blkCas σ (k' + 1)) (((⟨φ, h1, h2⟩ : SS n a) : Fn n)) g = 0
  rw [polyActSS (T := gtr (fun i j => Dop (n := n) a (σ i) (σ j)) univ (k' + 1))
    (fun f => (blkCas_eq a σ k' f).symm)]
  exact hJ g hg

end Selberg.Automorphic.HC
