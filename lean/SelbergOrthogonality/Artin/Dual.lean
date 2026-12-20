module

public import SelbergOrthogonality.Artin.Arith
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

lemma trace_eq_tr (a : O) : Algebra.trace ℤ O a = tr a := by
  rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, bas_zero, bas_one, mul_one, bas_repr]
  simp [cx_mul, cy_mul, cx_η, cy_η, tr]
  ring

lemma traceK (a : O) : Algebra.trace ℚ Eis (a : Eis) = tr a := by
  rw [← Algebra.coe_trace_int, trace_eq_tr]

def δ : O := 1 + 2 * η

lemma δ_sq : δ ^ 2 = -3 := by
  unfold δ; linear_combination 4 * η_sq

lemma cx_δ : cx δ = 1 := (coord_of 1 2 (by simp [δ])).1

lemma cy_δ : cy δ = 2 := (coord_of 1 2 (by simp [δ])).2

lemma nf_δ : nf δ = 3 := by simp [nf, cx_δ, cy_δ]

lemma δ_ne_zero : δ ≠ 0 := by
  intro h; have := nf_δ; rw [h, show (0 : O) = ((0 : ℤ) : O) by simp, nf_intCast] at this
  norm_num at this

lemma coeK_ne_zero {a : O} (h : a ≠ 0) : (a : Eis) ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.mpr h

lemma tr_mul_δ (a : O) : tr (a * δ) = -3 * cy a := by
  simp only [tr, cx_mul, cy_mul, cx_δ, cy_δ]; ring

lemma inv_δ : (δ : Eis)⁻¹ = -(δ : Eis) / 3 := by
  have h : (δ : Eis) ^ 2 = -3 := by
    have := congrArg (algebraMap O Eis) δ_sq; push_cast at this; exact this
  have hδ : (δ : Eis) ≠ 0 := coeK_ne_zero δ_ne_zero
  field_simp
  linear_combination h

lemma coeK_intCast (n : ℤ) : ((n : O) : Eis) = n := map_intCast (algebraMap O Eis) n

lemma trace_div_δ (a : O) : Algebra.trace ℚ Eis ((a : Eis) / (δ : Eis)) = cy a := by
  rw [div_eq_mul_inv, inv_δ, show (a : Eis) * (-(δ : Eis) / 3) =
    algebraMap ℚ Eis (-1 / 3) * ((a * δ : O) : Eis) by rw [eq_ratCast]; push_cast; ring,
    ← Algebra.smul_def, map_smul, traceK, tr_mul_δ, smul_eq_mul]
  push_cast; ring

end Selberg.Artin
