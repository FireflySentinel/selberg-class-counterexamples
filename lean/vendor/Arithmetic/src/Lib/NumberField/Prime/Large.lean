module

public import Lib.Field.Transcendence.AlgebraicIndependent
public import Lib.Compat
public import Mathlib
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.NumberField.Prime.PadicPoint
public import Lib.NumberField.Prime.Weight
public import Lib.Polynomial.Divisibility.FractionField
public import Lib.Polynomial.Roots.Hensel
public import Lib.Valuation.Congruence

@[expose] public section

open NumberField Polynomial
open scoped Nat

theorem Polynomial.infinite_setOf_prime_dvd_eval {f : ℤ[X]} (hf : f.natDegree ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ r, (p : ℤ) ∣ f.eval r}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have finite (a : ℤ) : {r | (f ^ 2 - C a).IsRoot r}.Finite := finite_setOfPred_isRoot fun zero ↦ by
    simpa [-eq_intCast, hf] using congr(($zero).natDegree)
  obtain ⟨b, ne_zero⟩ : ∃ b, f.eval b ≠ 0 := by simpa using (finite 0).exists_notMem
  set a := f.eval b
  obtain ⟨m, ne⟩ : ∃ m, f.eval (b + a * N ! * m) ^ 2 ≠ a ^ 2 := by
    simpa [sub_eq_zero] using ((finite (a ^ 2)).preimage (f := (b + a * N ! * ·))
      fun _ _ _ _ ↦ by simp [ne_zero, N.factorial_ne_zero]).exists_notMem
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (b + a * N ! * m) b f
  have factor : f.eval (b + a * N ! * m) = a * (1 + N ! * (m * k)) := by linear_combination hk
  have ne_one : (1 + N ! * (m * k)).natAbs ≠ 1 := fun one ↦ ne <| by
    rw [factor, mul_pow, Int.isUnit_sq (Int.isUnit_iff_natAbs_eq.2 one), mul_one]
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd ne_one
  rw [← Int.natCast_dvd] at dvd
  refine ⟨p, ⟨prime, _, (dvd.mul_left a).trans factor.symm.dvd⟩, not_le.1 fun le ↦ ?_⟩
  have dvd_factorial : (p : ℤ) ∣ N ! := mod_cast prime.dvd_factorial.2 le
  exact prime.not_dvd_one (mod_cast (dvd_add_left (dvd_factorial.mul_right _)).1 dvd)

theorem Polynomial.Separable.infinite_setOf_padic_root {P : ℚ[X]} (separable : P.Separable)
    (hP : P.natDegree ≠ 0) :
    {p : ℕ | ∃ (_ : Fact p.Prime) (z : ℚ_[p]), aeval z P = 0}.Infinite := by
  obtain ⟨f, -, degree_eq, c, -, rfl⟩ := exists_isPrimitive_eq_C_mul separable.ne_zero
  replace separable := separable.of_mul_right
  rw [separable_def, derivative_map] at separable
  obtain ⟨δ, δ_ne, g, h, bezout⟩ := exists_mul_add_mul_eq_C_of_isCoprime separable
  refine ((infinite_setOf_prime_dvd_eval (degree_eq.trans_ne hP)).sdiff
    (Set.finite_le_nat δ.natAbs)).mono ?_
  rintro p ⟨⟨prime, r, dvd⟩, large⟩
  have simple : ¬ (p : ℤ) ∣ f.derivative.eval r := fun dvd' ↦ large <| by
    refine Int.natAbs_le_of_dvd_ne_zero (m := p) ?_ δ_ne
    rw [← eval_C (x := r) (a := δ), ← bezout, eval_add, eval_mul, eval_mul]
    exact (dvd.mul_left _).add (dvd'.mul_left _)
  have := Fact.mk prime
  obtain ⟨z, root⟩ := exists_padic_root dvd simple
  exact ⟨this, z, by rw [map_mul, aeval_map_algebraMap, root, mul_zero]⟩

theorem PadicIntPoint.exists_lt_p (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ∃ v : PadicIntPoint F, N < v.p := by
  let B := Field.powerBasisOfFiniteOfSeparable ℚ F
  obtain ⟨p, ⟨_, z, root⟩, large⟩ :=
    ((Algebra.IsSeparable.isSeparable ℚ B.gen).infinite_setOf_padic_root
      (minpoly.natDegree_pos B.isIntegral_gen).ne').exists_gt N
  let e : F →ₐ[ℚ] ℚ_[p] := B.lift z root
  have integral (y : 𝓞 F) : ‖e y‖ ≤ 1 :=
    NormedField.valuation.le_one_of_isIntegral (y.isIntegral_coe.map (e.restrictScalars ℤ))
  obtain ⟨v, rfl⟩ :=
    exists_p_eq ((e.toRingHom.comp (algebraMap _ F)).codRestrict (PadicInt.subring p) integral)
  exact ⟨v, large⟩

instance (F : Type*) [Field F] [NumberField F] :
    (Filter.atTop.comap fun v : PadicIntPoint F ↦ v.p).NeBot :=
  (Filter.atTop_basis_Ioi.comap _).neBot_iff.2 fun _ ↦ PadicIntPoint.exists_lt_p F _

open IsDedekindDomain

noncomputable section

variable {F : Type} [Field F] [NumberField F]

namespace IsDedekindDomain.HeightOneSpectrum

variable (𝔭 : HeightOneSpectrum (𝓞 F))

def toResidue : 𝓞 F →+* 𝔽̄_[𝔭.p] :=
  letI := ZMod.algebra (𝓞 F ⧸ 𝔭.asIdeal) 𝔭.p
  (IsAlgClosed.lift (R := ZMod 𝔭.p)).toRingHom.comp (Ideal.Quotient.mk 𝔭.asIdeal)

theorem ker_toResidue : RingHom.ker 𝔭.toResidue = 𝔭.asIdeal :=
  letI := Ideal.Quotient.field 𝔭.asIdeal
  (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans Ideal.mk_ker

open Filter

omit [NumberField F] in

theorem comap_p_atTop_le : atTop.comap (p (K := F)) ≤ cofinite :=
  (comap_mono atTop_le_cofinite).trans (comap_cofinite_le _)

theorem tendsto_normalizedLogNorm : Tendsto (normalizedLogNorm (K := F)) cofinite atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    ((northcott_iff_tendsto _).1 inferInstance))).atTop_div_const (mod_cast Module.finrank_pos)

theorem eventually_eq_of_toResidue_eq (x y : 𝓞 F) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, 𝔭.toResidue x = 𝔭.toResidue y → x = y := by
  obtain rfl | ne := eq_or_ne x y
  · simp
  · simpa [← RingHom.sub_mem_ker_iff, ker_toResidue, ne] using eventually_notMem (sub_ne_zero.2 ne)

end IsDedekindDomain.HeightOneSpectrum

namespace PadicIntPoint

variable (v : PadicIntPoint F)

theorem cast_toZModPow {n : ℕ} [NeZero n] (s : 𝓞 F) : (v.toZModPow n s).cast = v.toResidue s := by
  have congr : s - (v.toZModPow n s).val ∈ v.asIdeal ^ n := by simp [← ker_toZModPow]
  rw [← ZMod.natCast_val, ← map_natCast v.toResidue, eq_comm, ← RingHom.sub_mem_ker_iff,
    v.ker_toResidue]
  exact Ideal.pow_le_self (NeZero.ne n) congr

end PadicIntPoint
