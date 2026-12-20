module

public import SelbergOrthogonality.Positive.Phi
public import SelbergOrthogonality.Positive.R0Base
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Polynomial
open scoped Topology

namespace Selberg.Positive

theorem abs_log_le_rpow {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    |Real.log u| ≤ (u ^ ε + u ^ (-ε)) / ε := by
  have h1 : 0 ≤ u ^ ε := rpow_nonneg hu.le _
  have h2 : 0 ≤ u ^ (-ε) := rpow_nonneg hu.le _
  rcases le_or_gt 1 u with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have h3 := Real.log_le_rpow_div hu.le hε
    have h4 : u ^ ε / ε ≤ (u ^ ε + u ^ (-ε)) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    linarith
  · rw [abs_of_neg (Real.log_neg hu h)]
    have h3 := Real.log_le_rpow_div (inv_nonneg.mpr hu.le) hε
    rw [Real.log_inv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at h3
    have h4 : u ^ (-ε) / ε ≤ (u ^ ε + u ^ (-ε)) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    linarith

theorem abs_log_pow_le_small {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    |Real.log u| ^ j ≤ (2 / ε) ^ j * u ^ (-(j * ε)) := by
  have h := abs_log_le_rpow hε hu
  have hle : u ^ ε ≤ u ^ (-ε) := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
  have h' : |Real.log u| ≤ 2 / ε * u ^ (-ε) := by
    calc |Real.log u| ≤ (u ^ ε + u ^ (-ε)) / ε := h
      _ ≤ (u ^ (-ε) + u ^ (-ε)) / ε := by gcongr
      _ = 2 / ε * u ^ (-ε) := by ring
  calc |Real.log u| ^ j ≤ (2 / ε * u ^ (-ε)) ^ j := pow_le_pow_left₀ (abs_nonneg _) h' j
    _ = (2 / ε) ^ j * u ^ (-(j * ε)) := by
      rw [mul_pow, ← Real.rpow_natCast (u ^ (-ε)), ← Real.rpow_mul hu.le]
      ring_nf

theorem abs_log_pow_le_large {u : ℝ} (hu : 1 < u) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    |Real.log u| ^ j ≤ (2 / ε) ^ j * u ^ (j * ε) := by
  have hu0 : 0 < u := by linarith
  have h := abs_log_le_rpow hε hu0
  have hle : u ^ (-ε) ≤ u ^ ε := Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
  have h' : |Real.log u| ≤ 2 / ε * u ^ ε := by
    calc |Real.log u| ≤ (u ^ ε + u ^ (-ε)) / ε := h
      _ ≤ (u ^ ε + u ^ ε) / ε := by gcongr
      _ = 2 / ε * u ^ ε := by ring
  calc |Real.log u| ^ j ≤ (2 / ε * u ^ ε) ^ j := pow_le_pow_left₀ (abs_nonneg _) h' j
    _ = (2 / ε) ^ j * u ^ (j * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (u ^ ε), ← Real.rpow_mul hu0.le]
      ring_nf

theorem integrableOn_logpow_Phi {d : ℕ} (hd : 3 ≤ d) (j : ℕ) :
    IntegrableOn (fun u => Real.log u ^ j * Phi d u) (Ioi 0) := by
  obtain ⟨C1, hC1, h1⟩ := Phi_bound hd (σ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := Phi_bound hd (σ := 3 / 2) (by norm_num) (by norm_num)
  set ε : ℝ := 1 / (4 * ((j : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hjε : (j : ℝ) * ε ≤ 1 / 4 := by
    simp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hjε0 : 0 ≤ (j : ℝ) * ε := by positivity
  refine integrableOn_Ioi_split (p := -(1 / 2) - (j : ℝ) * ε) (q := (j : ℝ) * ε - 3 / 2)
    (A := (2 / ε) ^ j * C1) (B := (2 / ε) ^ j * C2) (by linarith) (by linarith) ?_ ?_ ?_
  · exact (((Real.continuousOn_log.mono fun x (hx : (0:ℝ) < x) => hx.ne').pow j).mul
      (Phi_continuousOn hd)).aestronglyMeasurable measurableSet_Ioi
  · intro x hx hx1
    rw [abs_mul, abs_pow]
    have a1 := abs_log_pow_le_small hx hx1 j hε
    have a2 := h1 x hx
    calc |Real.log x| ^ j * |Phi d x| ≤ ((2 / ε) ^ j * x ^ (-((j : ℝ) * ε))) * (C1 * x ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = (2 / ε) ^ j * C1 * x ^ (-(1 / 2) - (j : ℝ) * ε) := by
          rw [show -(1 / 2) - (j : ℝ) * ε = -((j : ℝ) * ε) + -(1 / 2 : ℝ) by ring,
            Real.rpow_add hx]
          ring
  · intro x hx
    have hx0 : 0 < x := by linarith
    rw [abs_mul, abs_pow]
    have a1 := abs_log_pow_le_large hx j hε
    have a2 := h2 x hx0
    calc |Real.log x| ^ j * |Phi d x| ≤ ((2 / ε) ^ j * x ^ ((j : ℝ) * ε)) * (C2 * x ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = (2 / ε) ^ j * C2 * x ^ ((j : ℝ) * ε - 3 / 2) := by
          rw [show (j : ℝ) * ε - 3 / 2 = (j : ℝ) * ε + -(3 / 2 : ℝ) by ring, Real.rpow_add hx0]
          ring

theorem eval_eq_sum_of_degree {p : ℝ[X]} {k : ℕ} (hp : p.degree < k) (x : ℝ) :
    p.eval x = ∑ i ∈ Finset.range k, p.coeff i * x ^ i := by
  by_cases h0 : p = 0
  · subst h0; simp
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).mpr hp) x

theorem eval_taylor_sum {p : ℝ[X]} {k : ℕ} (hp : p.degree < k) (t s : ℝ) :
    p.eval (t + s) = ∑ j ∈ Finset.range k, (hasseDeriv j p).eval s * t ^ j := by
  rw [← taylor_eval, eval_eq_sum_of_degree (by rwa [degree_taylor] : (taylor s p).degree < k)]
  simp only [taylor_coeff]

theorem integrableOn_poly_Phi {d : ℕ} (hd : 3 ≤ d) (q : ℝ[X]) :
    IntegrableOn (fun u => q.eval (Real.log u) * Phi d u) (Ioi 0) := by
  have e : (fun u => q.eval (Real.log u) * Phi d u) =
      fun u => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (Real.log u ^ i * Phi d u) := by
    funext u
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => (integrableOn_logpow_Phi hd i).const_mul _

def NPhi (d : ℕ) (q : ℝ[X]) (j : ℕ) : ℝ :=
  ∫ u in Ioi 0, (hasseDeriv j q).eval (Real.log u) * Phi d u

theorem int_poly_Phi {d : ℕ} (hd : 3 ≤ d) {q : ℝ[X]} {k : ℕ} (hq : q.degree < k) {Y : ℝ}
    (hY : 0 < Y) :
    ∫ t in Ioi 0, q.eval (Real.log t) * Phi d (t * Y) =
      Y⁻¹ * ∑ j ∈ Finset.range k, NPhi d q j * (-Real.log Y) ^ j := by
  have h := integral_comp_mul_right_Ioi (fun x => q.eval (Real.log (x / Y)) * Phi d x) 0 hY
  simp only [mul_div_cancel_right₀ _ hY.ne', zero_mul, smul_eq_mul] at h
  rw [h]
  congr 1
  have e : ∀ x ∈ Ioi (0:ℝ), q.eval (Real.log (x / Y)) * Phi d x =
      ∑ j ∈ Finset.range k, (hasseDeriv j q).eval (Real.log x) * Phi d x * (-Real.log Y) ^ j := by
    intro x hx
    rw [Real.log_div (ne_of_gt hx) hY.ne', sub_eq_neg_add, eval_taylor_sum hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    rfl
  · exact fun j _ => (integrableOn_poly_Phi hd _).mul_const _

end Selberg.Positive
