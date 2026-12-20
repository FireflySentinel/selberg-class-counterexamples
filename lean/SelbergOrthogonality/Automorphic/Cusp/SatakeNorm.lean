module

public import SelbergOrthogonality.Automorphic.Cusp.Hecke

@[expose] public section

noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Selberg.Automorphic.Cusp

open Selberg Reduce

variable {n : ℕ}

theorem scGL_mul {R : Type*} [CommRing R] (a b : Rˣ) :
    (scGL (a * b) : GL (Fin n) R) = scGL a * scGL b := by
  simp only [scGL, map_mul]

theorem natCast_mem_asIdeal_iff {p : ℕ} (hp : p.Prime) (w : Place) :
    ((p : ℤ) ∈ w.asIdeal) ↔ w = primePlace p hp := by
  constructor
  · intro h
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.ne_zero])
    have hle : Ideal.span {(p : ℤ)} ≤ w.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr h
    exact HeightOneSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hle).symm
  · rintro rfl
    exact Ideal.subset_span rfl

theorem valuation_prime_ne {p : ℕ} (hp : p.Prime) {w : Place} (hw : w ≠ primePlace p hp) :
    w.valuation ℚ (p : ℚ) = 1 := by
  rw [Reduce.valuation_natCast w hp.ne_zero]
  have hnd : ¬ w.asIdeal ∣ Ideal.span {(p : ℤ)} := by
    rw [Ideal.dvd_span_singleton]
    exact fun h => hw ((natCast_mem_asIdeal_iff hp w).mp h)
  rw [multiplicity_eq_zero_of_not_dvd hnd]
  rfl

theorem ratCast_natCast_eq (w : Place) (p : ℕ) :
    (((p : ℚ) : Loc w)) = algebraMap ℚ (Loc w) (p : ℚ) := by
  rw [Rat.cast_natCast, map_natCast]

def unitPart (p : ℕ) (hp : p.Prime) : FiniteAdelesˣ :=
  (finUnit (ratUnit p hp.ne_zero))⁻¹ * localUnit (primePlace p hp) (pLoc _ p hp.ne_zero)

theorem unitPart_apply (p : ℕ) (hp : p.Prime) (w : Place) :
    Valued.v ((unitPart p hp : FiniteAdeles) w) = 1 := by
  have e1 : (((finUnit (ratUnit p hp.ne_zero))⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w =
      algebraMap ℚ (Loc w) ((p : ℚ))⁻¹ := rfl
  show Valued.v ((((finUnit (ratUnit p hp.ne_zero))⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w *
    ((localUnit (primePlace p hp) (pLoc _ p hp.ne_zero) : FiniteAdelesˣ) : FiniteAdeles) w) = 1
  rw [e1]
  by_cases hw : w = primePlace p hp
  · subst hw
    rw [localUnit_self]
    show Valued.v (algebraMap ℚ (Loc _) ((p : ℚ))⁻¹ * (((p : ℚ) : Loc _))) = 1
    rw [ratCast_natCast_eq, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), map_one,
      Valuation.map_one]
  · rw [localUnit_ne hw, mul_one, Reduce.valued_algebraMap, map_inv₀, valuation_prime_ne hp hw, inv_one]

theorem scGL_mem_Kf (c : FiniteAdelesˣ) (hc : ∀ w, Valued.v ((c : FiniteAdeles) w) = 1) :
    (scGL c : GL (Fin n) FiniteAdeles) ∈ Reduce.Kf n := by
  have hc' : ∀ w, Valued.v (((c⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w) = 1 := fun w => by
    have h1 : ((c : FiniteAdeles) w) * (((c⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w) = 1 := by
      rw [← finiteAdeles_mul_apply, Units.mul_inv]; rfl
    have h2 := congrArg Valued.v h1
    rw [Valuation.map_mul, Valuation.map_one, hc w, one_mul] at h2
    exact h2
  have key : ∀ d : FiniteAdelesˣ, (∀ w, Valued.v ((d : FiniteAdeles) w) = 1) →
      ∀ w, IsIntMat (loc w ((scGL d : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) :=
    fun d hd w i j => by
      rw [← localComponent_eq_loc, localComponent_scGL, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact (mem_adicCompletionIntegers ℤ ℚ w).mpr (hd w).le
      · exact zero_mem _
  intro w
  refine ⟨key c hc w, ?_⟩
  have e : ((scGL c : GL (Fin n) FiniteAdeles))⁻¹ = scGL c⁻¹ := by simp only [scGL, map_inv]
  rw [e]
  exact key _ hc' w

theorem heckePt_eq (p : ℕ) (hp : p.Prime) :
    (heckePt (primePlace p hp) p hp.ne_zero : GL (Fin n) FiniteAdeles) =
      scGL (finUnit (ratUnit p hp.ne_zero)) * scGL (unitPart p hp) := by
  rw [← scGL_mul, unitPart, mul_inv_cancel_left]
  rfl

theorem esymm_card_eq_prod (β : Fin n → ℂ) :
    (univ.val.map β).esymm n = (univ.val.map β).prod := by
  have key : ∀ s : Multiset ℂ, s.esymm (Multiset.card s) = s.prod := fun s => by
    simp [Multiset.esymm, Multiset.powersetCard_self]
  have h : Multiset.card (univ.val.map β) = n := by simp
  rw [← key, h]

theorem IrredPair.satake_norm {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    (hZ : ∀ φ ∈ Z, IsAutomorphicForm φ) (hn : 1 ≤ n) :
    ∃ c : ℝ, ∀ p : ℕ, p.Prime → ∀ β : Fin n → ℂ, SatakeAt Z Y p β →
      ‖(univ.val.map β).prod‖ = (p : ℝ) ^ c := by
  obtain ⟨μ, hμ⟩ := hP.exists_pos_scalar hZ hn
  refine ⟨-μ.re, fun p hp β hS => ?_⟩
  set v := primePlace p hp
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := rfl
  obtain ⟨φ, hφZ, hφY, hφK⟩ := hS.1 v hv
  have hT := hS.2 v hv φ hφZ hφK n hn le_rfl {heckePt v p hp.ne_zero}
    (isCosetReps_heckePt v p hp.ne_zero)
  rw [Finset.sum_singleton, Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, Real.rpow_zero,
    Complex.ofReal_one, one_mul, esymm_card_eq_prod] at hT
  have huK : (scGL (unitPart p hp) : GL (Fin n) FiniteAdeles) ∈ Reduce.Kf n :=
    scGL_mem_Kf _ (unitPart_apply p hp)
  obtain ⟨χ, hχ1, hχ⟩ := hP.exists_unit_scalar hZ huK (fun h => scGL_comm _ h)
  set A : GL (Fin n) FiniteAdeles := scGL (finUnit (ratUnit p hp.ne_zero))
  set e : ℂ := Complex.exp (-(μ * Real.log p))
  have hA := hμ p hp.ne_zero φ hφZ
  have hu := hχ φ hφZ
  have hcomb : rightFinite (heckePt v p hp.ne_zero) φ - (e * χ) • φ ∈ Y := by
    have eq : rightFinite (heckePt v p hp.ne_zero) φ - (e * χ) • φ =
        rightFinite A (rightFinite (scGL (unitPart p hp)) φ - χ • φ) +
          χ • (rightFinite A φ - e • φ) := by
      rw [heckePt_eq, ← rightFinite_rightFinite, rightFinite_sub, rightFinite_smul, smul_sub,
        smul_smul, mul_comm χ e]
      abel
    rw [eq]
    exact Y.add_mem (hP.stableY.1 _ hu A) (Y.smul_mem χ hA)
  have hdiff : ((univ.val.map β).prod - e * χ) • φ ∈ Y := by
    have := Y.sub_mem hcomb hT
    rw [sub_smul]
    convert this using 1
    abel
  have heq : (univ.val.map β).prod = e * χ := by
    by_contra hne
    apply hφY
    have := Y.smul_mem ((univ.val.map β).prod - e * χ)⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
  rw [heq, norm_mul, hχ1, mul_one, Complex.norm_exp]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.rpow_def_of_pos hp0]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

end Selberg.Automorphic.Cusp
