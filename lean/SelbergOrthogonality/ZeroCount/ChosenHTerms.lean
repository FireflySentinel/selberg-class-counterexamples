module

public import SelbergOrthogonality.ZeroCount.ChosenHLim

@[expose] public section

noncomputable section

open Complex Finset Filter
open Selberg.RadialEuler

namespace Selberg.ZeroCount

theorem final_algebra (V P1 sCL W G T2 T3 A0 B1 Bd tl XF Z B7 Br : ℝ) :
    (P1 * (sCL * V + W) * G + (T2 * V + T3) + A0 * (sCL * V * B1 + Bd) + tl * V) +
        XF * (Z * V + A0 * (sCL * V * B7 + Br) + tl * V) =
      V * (P1 * sCL * G + A0 * (sCL * B1)) + (P1 * W * G + T3 + A0 * Bd + XF * (A0 * Br)) +
        V * (T2 + tl + XF * Z + XF * (A0 * (sCL * B7)) + XF * tl) := by
  ring

theorem term_n1 {P1 G CL N0 L R e : ℝ} (hP1 : 0 ≤ P1) (hG : 0 ≤ G) (hCN : 0 ≤ CL * N0)
    (hL : 0 ≤ L) (hR : 1 ≤ R) (he : 0 ≤ e) :
    P1 * Real.sqrt (CL * (N0 * L)) * G ≤
      P1 * G * Real.sqrt (CL * N0) * ((L + 1) ^ 3 * R ^ e) := by
  have h1 := sqrt_mul_le_L hCN hL
  have h2 := mono_term (C := P1 * G * Real.sqrt (CL * N0)) (m := 1) (e := 0) (e' := e)
    (by positivity) hL hR (by norm_num) he
  rw [Real.rpow_zero, pow_one, mul_one] at h2
  calc P1 * Real.sqrt (CL * (N0 * L)) * G = P1 * G * Real.sqrt (CL * N0 * L) := by ring_nf
    _ ≤ P1 * G * (Real.sqrt (CL * N0) * (L + 1)) := by gcongr
    _ = P1 * G * Real.sqrt (CL * N0) * (L + 1) := by ring
    _ ≤ _ := h2

theorem term_n2 {Lg i0 L Kv N0 x M R e : ℝ} (hLg : Lg ≤ i0 + L) (hi0 : 0 ≤ i0)
    (hL : 0 ≤ L) (hKv : 0 ≤ Kv) (hN0 : 0 ≤ N0) (hx : 0 < 2 - 2 * x)
    (hM : N0 / (2 - 2 * x) ≤ M) (hR : 1 ≤ R) (he : 0 ≤ e) :
    Real.sqrt ((3 + Lg) * (Kv ^ 2 * (N0 / (2 - 2 * x)))) ≤
      Kv * Real.sqrt ((3 + i0) * M) * ((L + 1) ^ 3 * R ^ e) := by
  have hq0 : 0 ≤ N0 / (2 - 2 * x) := div_nonneg hN0 hx.le
  have hM0 : 0 ≤ M := hq0.trans hM
  have h1 : Real.sqrt ((3 + Lg) * (Kv ^ 2 * (N0 / (2 - 2 * x)))) ≤
      Kv * Real.sqrt ((3 + i0) * M) * (L + 1) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have e0 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    have e00 : (3 + i0) * (L + 1) ≤ (3 + i0) * (L + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left e0 (by linarith)
    have e1 : 3 + Lg ≤ (3 + i0) * (L + 1) ^ 2 := by nlinarith
    have e2 : Kv ^ 2 * (N0 / (2 - 2 * x)) ≤ Kv ^ 2 * M := mul_le_mul_of_nonneg_left hM (by positivity)
    calc (3 + Lg) * (Kv ^ 2 * (N0 / (2 - 2 * x))) ≤ (3 + i0) * (L + 1) ^ 2 * (Kv ^ 2 * M) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have h2 := mono_term (C := Kv * Real.sqrt ((3 + i0) * M)) (m := 1) (e := 0) (e' := e)
    (by positivity) hL hR (by norm_num) he
  rw [Real.rpow_zero, pow_one, mul_one] at h2
  exact h1.trans h2

end Selberg.ZeroCount
