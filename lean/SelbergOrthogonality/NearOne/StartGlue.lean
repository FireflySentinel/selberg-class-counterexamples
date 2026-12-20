module

public import SelbergOrthogonality.NearOne.Trace
public import SelbergOrthogonality.NearOne.Additional
public import SelbergOrthogonality.Positive.Loc
public import SelbergOrthogonality.FixedPoint.Real

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

theorem cc_Bfac {d : ℕ} (v : ℕ → ℝ → Fin d → ℂ) (L : ℝ) (u : ℕ → Fin Positive.JJ → ℝ) (p : ℕ) :
    constantCoeff (Positive.Bfac (fun p b => Wv (v p) b) L u p) = 1 := by
  unfold Positive.Bfac
  split_ifs
  · exact map_one _
  · exact cc_Wv _ _

theorem localFactor_eq {d ℓ e : ℕ} {L : ℝ} (hℓ : (ℓ : ℝ) < L) (v : ℕ → ℝ → Fin d → ℂ)
    (u : ℕ → Fin Positive.JJ → ℝ) :
    eulerCoeff (localFactor d ℓ e fun p => Matrix.diagonal (v p (Positive.cu L u p))) =
      Acoef d ℓ e (fun p => v p 0) * Positive.Bu (fun p b => Wv (v p) b) L u := by
  rw [Acoef, Positive.Bu, eulerCoeff_mul' (fun p _ => cc_Aloc d ℓ e _ p) fun p _ => cc_Bfac v L u p]
  congr 1
  funext p
  by_cases hpℓ : p = ℓ
  · subst hpℓ
    simp only [localFactor, Aloc, Positive.Bfac, hℓ, ↓reduceIte, mul_one, map_one, one_mul,
      inv_pow']
  · by_cases hpL : (p : ℝ) < L
    · have hc : Positive.cu L u p = 0 := by
        simp only [Positive.cu, not_le.mpr hpL, ↓reduceIte]
      simp only [localFactor, Aloc, Positive.Bfac, hpℓ, hpL, ↓reduceIte, mul_one, hc,
        charpolyRev_diagonal, inv_prod]
    · simp only [localFactor, Aloc, Positive.Bfac, hpℓ, hpL, ↓reduceIte, charpolyRev_diagonal, Wv]
      rw [← inv_prod, ← mul_assoc,
        PowerSeries.inv_mul_cancel _ (by rw [cc_linprod]; exact one_ne_zero), one_mul]

theorem realCoeff_localFactor {d ℓ e : ℕ} {w : ℕ → Fin d → ℂ}
    (hw : ∀ p : ℕ, p.Prime → p ≠ ℓ → IsRealPS (∏ i, (1 - C (w p i) * X))) :
    RealCoeff (eulerCoeff (localFactor d ℓ e fun p => Matrix.diagonal (w p))) := by
  intro n
  refine FixedPoint.eulerCoeff_real (fun p hp k => ?_) n
  unfold localFactor
  split_ifs with h
  · have e1 : (1 - X : PowerSeries ℂ) = 1 - C (1 : ℂ) * X := by simp
    rw [e1]
    exact ((linear_real.pow e).inv (by rw [map_pow, constantCoeff_linear, one_pow]; exact one_ne_zero)).im k
  · rw [charpolyRev_diagonal]
    exact ((hw p hp h).inv (by rw [cc_linprod]; exact one_ne_zero)).im k

theorem localFactor_prime {d ℓ e : ℕ} (w : ℕ → Fin d → ℂ) {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) :
    eulerCoeff (localFactor d ℓ e fun p => Matrix.diagonal (w p)) p = ∑ i, w p i := by
  have h1 : constantCoeff (localFactor d ℓ e (fun p => Matrix.diagonal (w p)) p) = 1 := by
    simp only [localFactor, hpℓ, ↓reduceIte, charpolyRev_diagonal]
    exact cc_inv (cc_linprod _)
  have := Boundary.eulerCoeff_prime_pow _ hp h1 1
  rw [pow_one] at this
  rw [this]
  simp only [localFactor, hpℓ, ↓reduceIte, charpolyRev_diagonal]
  rw [coeff_one_inv (cc_linprod _), coeff_one_prod _ fun i _ => constantCoeff_linear _]
  simp only [coeff_one_linear, sum_neg_distrib, neg_neg]

end Selberg.NearOne
