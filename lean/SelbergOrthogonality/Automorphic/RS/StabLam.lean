module

public import SelbergOrthogonality.Automorphic.RS.AdelicIwasawa
public import SelbergOrthogonality.Automorphic.Measure.Unimodular

@[expose] public section

noncomputable section

open Finset Matrix IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def rI (lam : Place →₀ (Fin n → ℤ)) (i : Fin n) : ℚˣ :=
  ∏ v ∈ lam.support,
    (Units.mk0 ((pr v : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : (pr v).Prime).ne_zero)) ^ (lam v i)

theorem cast_rI (lam : Place →₀ (Fin n → ℤ)) (i : Fin n) (w : Place) :
    (((rI lam i : ℚˣ) : ℚ) : ℚ_[pr w]) = ∏ v ∈ lam.support, ((pr v : ℕ) : ℚ_[pr w]) ^ (lam v i) := by
  rw [rI, Units.coe_prod, Rat.cast_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Rat.cast_zpow, Rat.cast_natCast]

theorem norm_pr_ne {v w : Place} (hvw : v ≠ w) : ‖((pr v : ℕ) : ℚ_[pr w])‖ = 1 := by
  have hne : pr w ≠ pr v := fun h => hvw (primesEquiv.injective (Subtype.ext h.symm))
  have h := Padic.eq_padicNorm (p := pr w) ((pr v : ℕ) : ℚ)
  rw [Rat.cast_natCast] at h
  rw [h, padicNorm.padicNorm_of_prime_of_ne hne, Rat.cast_one]

theorem norm_cast_rI (lam : Place →₀ (Fin n → ℤ)) (i : Fin n) (w : Place) :
    ‖(((rI lam i : ℚˣ) : ℚ) : ℚ_[pr w])‖ = ((pr w : ℝ)⁻¹) ^ (lam w i) := by
  classical
  rw [cast_rI, norm_prod]
  have hterm : ∀ v ∈ lam.support, ‖((pr v : ℕ) : ℚ_[pr w]) ^ (lam v i)‖ =
      if w = v then ((pr w : ℝ)⁻¹) ^ (lam w i) else 1 := by
    intro v _
    rw [norm_zpow]
    by_cases hvw : w = v
    · subst hvw
      rw [ite_eq_left rfl, Padic.norm_p]
    · rw [ite_eq_right hvw, norm_pr_ne (Ne.symm hvw), _root_.one_zpow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq lam.support w]
  split_ifs with hw
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hw, Pi.zero_apply, zpow_zero]

end Selberg.Automorphic.RS
