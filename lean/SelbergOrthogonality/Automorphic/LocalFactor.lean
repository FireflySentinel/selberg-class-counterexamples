module

public import SelbergOrthogonality.Automorphic.Laws

@[expose] public section

noncomputable section

open Finset PowerSeries
open scoped ComplexConjugate

namespace Selberg.Automorphic

open Selberg

def geomS (a : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => a ^ n

theorem geomS_mul (a : ℂ) : geomS a * (1 - C a * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  rcases n with _ | n
  · simp [geomS]
  · rw [coeff_succ_mul_X, coeff_mul_C, geomS, coeff_mk, coeff_mk, pow_succ, sub_self]
    simp

theorem inv_one_sub' (a : ℂ) : (1 - C a * X)⁻¹ = geomS a :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (geomS_mul a)

theorem localFactor_eq (S : Multiset ℂ) : LParam.localFactor S = (S.map geomS).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    show ((0 : Multiset ℂ).map fun a => 1 - C a * X).prod⁻¹ = _
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (mul_one 1)
  | cons a S ih =>
    unfold LParam.localFactor at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, PowerSeries.mul_inv_rev, ih, inv_one_sub',
      Multiset.map_cons, Multiset.prod_cons, mul_comm]

theorem geomS_conj (a : ℂ) : geomS (conj a) = PowerSeries.map (starRingEnd ℂ) (geomS a) := by
  ext n
  simp [geomS, map_pow]

theorem coeff_localFactor_conj (T : Multiset ℂ) (j : ℕ) :
    coeff j (LParam.localFactor (T.map conj)) = conj (coeff j (LParam.localFactor T)) := by
  rw [localFactor_eq, localFactor_eq, Multiset.map_map]
  have : (T.map (geomS ∘ conj)) = (T.map geomS).map (PowerSeries.map (starRingEnd ℂ)) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => geomS_conj a
  rw [this, ← map_multiset_prod, coeff_map]

end Selberg.Automorphic
