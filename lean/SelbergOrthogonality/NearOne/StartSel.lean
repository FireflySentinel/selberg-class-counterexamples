module

public import SelbergOrthogonality.NearOne.StartGlue
public import SelbergOrthogonality.Factorization.Basic
public import SelbergOrthogonality.Theta

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

theorem eulerCoeff_geom (c : ℕ → ℂ) : eulerCoeff (fun p => (1 - C (c p) * X)⁻¹) = cmult c := by
  refine ((Boundary.eulerCoeff_isMultiplicative _).eq_iff_eq_on_prime_powers _ _
    (cmult_mult c)).mpr fun p k hp => ?_
  rw [Boundary.eulerCoeff_prime_pow _ hp (cc_inv_linear _) k, cmult_prime_pow c hp, inv_linear, geom,
    coeff_mk]

theorem localFactor_eq_prod {d ℓ e : ℕ} (w : ℕ → Fin d → ℂ) :
    eulerCoeff (localFactor d ℓ e fun p => Matrix.diagonal (w p)) =
      (∏ i, cmult fun p => if p = ℓ then 0 else w p i) *
        cmult (fun p => if p = ℓ then 1 else 0) ^ e := by
  rw [← eulerCoeff_geom, ← eulerCoeff_pow' (fun p _ => cc_inv_linear _)]
  rw [show (∏ i, cmult fun p => if p = ℓ then 0 else w p i) =
      ∏ i, eulerCoeff (fun p => (1 - C (if p = ℓ then 0 else w p i) * X)⁻¹) from
    Finset.prod_congr rfl fun i _ => (eulerCoeff_geom _).symm]
  rw [← eulerCoeff_prod' _ (fun i _ p _ => cc_inv_linear _),
    eulerCoeff_mul' (fun p _ => cc_prod _ fun i _ => cc_inv_linear _)
      (fun p _ => by rw [map_pow, cc_inv_linear, one_pow])]
  congr 1
  funext p
  by_cases hp : p = ℓ
  · subst hp
    simp only [localFactor, ↓reduceIte, map_zero, zero_mul, sub_zero, map_one, one_mul, inv_pow']
    rw [show (1 : PowerSeries ℂ)⁻¹ = 1 from PowerSeries.inv_eq_iff_mul_eq_one
      (by simp) |>.mpr (mul_one 1), prod_const_one, one_mul]
  · simp only [localFactor, hp, ↓reduceIte, charpolyRev_diagonal, inv_prod, map_zero, zero_mul,
      sub_zero]
    rw [show (1 : PowerSeries ℂ)⁻¹ = 1 from PowerSeries.inv_eq_iff_mul_eq_one
      (by simp) |>.mpr (mul_one 1), one_pow, mul_one]

theorem ramanujan_globalEuler_localFactor {d ℓ e : ℕ} {w : ℕ → Fin d → ℂ}
    (hw : ∀ p : ℕ, p.Prime → ∀ i, ‖w p i‖ ≤ 1) :
    Ramanujan (eulerCoeff (localFactor d ℓ e fun p => Matrix.diagonal (w p))) ∧
      GlobalEuler (eulerCoeff (localFactor d ℓ e fun p => Matrix.diagonal (w p))) := by
  have hmul : ∀ a b : Coeff, Ramanujan a ∧ GlobalEuler a → Ramanujan b ∧ GlobalEuler b →
      Ramanujan (a * b) ∧ GlobalEuler (a * b) := fun a b ha hb =>
    ⟨ha.1.mul hb.1, ha.2.mul hb.2 fun s hs =>
      ArithmeticFunction.LSeries_mul' (ha.1.summable hs) (hb.1.summable hs)⟩
  have hone : Ramanujan (1 : Coeff) ∧ GlobalEuler (1 : Coeff) :=
    ⟨SelbergClass.one.2.1, SelbergClass.one.2.2.1⟩
  have hc : ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ ≤ 1) →
      Ramanujan (cmult c) ∧ GlobalEuler (cmult c) := fun c h =>
    ⟨cmult_ramanujan h, globalEuler_of_local (cmult_mult c) (cmult_ramanujan h) (cmult_euler h)⟩
  rw [localFactor_eq_prod]
  refine hmul _ _ (Finset.prod_induction _ _ hmul hone fun i _ => hc _ fun p hp => ?_) ?_
  · split_ifs
    · simp
    · exact hw p hp i
  · have h1 := hc (fun p => if p = ℓ then 1 else 0) fun p _ => by split_ifs <;> simp
    induction e with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih h1

end Selberg.NearOne
