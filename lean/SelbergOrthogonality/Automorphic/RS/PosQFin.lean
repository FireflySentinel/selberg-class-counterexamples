module

public import SelbergOrthogonality.Automorphic.RS.StabLam
public import SelbergOrthogonality.Automorphic.Measure.One
public import SelbergOrthogonality.Automorphic.JPSS.Split

@[expose] public section

noncomputable section

open Finset Matrix Rat.HeightOneSpectrum Selberg.Automorphic.Local Selberg.Automorphic.Reduce
  Selberg.Automorphic.JPSS Selberg.Automorphic.Measure

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem rI_pos (lam : Place →₀ (Fin n → ℤ)) (i : Fin n) : 0 < ((rI lam i : ℚˣ) : ℚ) := by
  rw [rI, Units.coe_prod]
  refine Finset.prod_pos fun v _ => ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact zpow_pos (Nat.cast_pos.mpr (Fact.out : (pr v).Prime).pos) _

theorem padicValRat_rI (lam : Place →₀ (Fin n → ℤ)) (i : Fin n) (w : Place) :
    padicValRat (pr w) ((rI lam i : ℚˣ) : ℚ) = lam w i := by
  have hp : (1 : ℝ) < (pr w : ℝ) := by exact_mod_cast (Fact.out : (pr w).Prime).one_lt
  have h := norm_cast_rI lam i w
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (Units.ne_zero _), Rat.cast_zpow,
    Rat.cast_natCast, _root_.inv_zpow'] at h
  exact neg_inj.mp (zpow_right_injective₀ (zero_lt_one.trans hp) hp.ne' h)

theorem eq_of_padicValRat {q q' : ℚ} (hq : 0 < q) (hq' : 0 < q')
    (h : ∀ v : Place, padicValRat (pr v) q = padicValRat (pr v) q') : q = q' := by
  have hn : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq.ne')
  have hn' : q'.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq'.ne')
  have key : q.num.natAbs * q'.den = q'.num.natAbs * q.den := by
    refine Nat.eq_of_factorization_eq (mul_ne_zero hn q'.den_nz) (mul_ne_zero hn' q.den_nz)
      fun p => ?_
    by_cases hp : p.Prime
    · have := Fact.mk hp
      have e := h (primesEquiv.symm (⟨p, hp⟩ : Nat.Primes))
      have hpv : pr (primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)) = p :=
        congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
      rw [hpv, padicValRat_def, padicValRat_def] at e
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, padicValNat.mul hn q'.den_nz,
        padicValNat.mul hn' q.den_nz]
      simp only [padicValInt] at e
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Rat.eq_iff_mul_eq_mul, ← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.le),
    ← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq'.le)]
  exact_mod_cast key

theorem finite_support_padicValRat (f : Fin n → ℚ) (hf : ∀ i, f i ≠ 0) :
    (Function.support fun v : Place => fun i => padicValRat (pr v) (f i)).Finite := by
  set N : ℕ := ∏ i, ((f i).num.natAbs * (f i).den)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (hf i))) (f i).den_nz
  have hinj : Set.InjOn pr (Set.univ : Set Place) := fun _ _ _ _ h =>
    primesEquiv.injective (Subtype.ext h)
  refine ((N.primeFactors.finite_toSet).preimage (hinj.mono (Set.subset_univ _))).subset
    fun v hv => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hd : pr v ∣ (f i).num.natAbs * (f i).den := by
    by_contra hnd
    apply hi
    show padicValRat (pr v) (f i) = 0
    rw [padicValRat_def, padicValInt,
      padicValNat.eq_zero_of_not_dvd fun h => hnd (dvd_mul_of_dvd_left h _),
      padicValNat.eq_zero_of_not_dvd fun h => hnd (dvd_mul_of_dvd_right h _)]
    rfl
  exact Nat.mem_primeFactors.mpr
    ⟨Fact.out, hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), hN⟩

def lamT (t : PosQ n) : Place →₀ (Fin n → ℤ) :=
  Finsupp.ofSupportFinite _ (finite_support_padicValRat t.1 fun i => (t.2 i).ne')

def posOf (lam : Place →₀ (Fin n → ℤ)) : PosQ n := ⟨fun i => ((rI lam i : ℚˣ) : ℚ), rI_pos lam⟩

def posQEquiv : PosQ n ≃ (Place →₀ (Fin n → ℤ)) where
  toFun := lamT
  invFun := posOf
  left_inv t := Subtype.ext (funext fun i =>
    eq_of_padicValRat (rI_pos _ i) (t.2 i) fun v => padicValRat_rI (lamT t) i v)
  right_inv lam := Finsupp.ext fun v => funext fun i => padicValRat_rI lam i v

theorem posQEquiv_apply (t : PosQ n) (v : Place) (i : Fin n) :
    posQEquiv t v i = padicValRat (pr v) (t.1 i) := rfl

theorem tsum_posQ {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (F : PosQ n → α) :
    ∑' t : PosQ n, F t = ∑' l : Place →₀ (Fin n → ℤ), F (posQEquiv.symm l) :=
  (posQEquiv.symm.tsum_eq F).symm

theorem summable_posQ_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (F : PosQ n → α) :
    Summable (fun l : Place →₀ (Fin n → ℤ) => F (posQEquiv.symm l)) ↔ Summable F :=
  posQEquiv.symm.summable_iff

theorem spos_iff (N : ℕ) (a : PosQ n) :
    (∀ i, ∀ p : ℕ, p.Prime → N ≤ p → padicValRat p (a.1 i) = 0) ↔
      ∀ v ∈ (posQEquiv a).support, pr v < N := by
  constructor
  · intro h v hv
    by_contra hN
    exact Finsupp.mem_support_iff.mp hv (funext fun i => h i (pr v) Fact.out (not_lt.mp hN))
  · intro h i p hp hpN
    obtain ⟨v, rfl⟩ : ∃ v : Place, pr v = p :=
      ⟨primesEquiv.symm ⟨p, hp⟩, congrArg Subtype.val (primesEquiv.apply_symm_apply _)⟩
    have hv : v ∉ (posQEquiv a).support := fun hv => absurd (h v hv) (not_lt.mpr hpN)
    exact congrFun (Finsupp.notMem_support_iff.mp hv) i

def sposEquiv (N : ℕ) : SPos n N ≃ {l : Place →₀ (Fin n → ℤ) // ∀ v ∈ l.support, pr v < N} :=
  posQEquiv.subtypeEquiv (spos_iff N)

theorem tsum_spos {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (N : ℕ) (F : PosQ n → α) :
    ∑' a : SPos n N, F a.1 =
      ∑' l : {l : Place →₀ (Fin n → ℤ) // ∀ v ∈ l.support, pr v < N}, F (posQEquiv.symm l) :=
  ((sposEquiv N).symm.tsum_eq fun a => F a.1).symm

end Selberg.Automorphic.RS
