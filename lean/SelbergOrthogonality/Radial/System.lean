module

public import SelbergDefinitions.Radial.System
public import SelbergOrthogonality.Radial.Transform
public import SelbergOrthogonality.Radial.Axioms

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped ComplexConjugate
namespace Selberg.Radial

def gw (d Q z : ℝ) (n : ℕ) : ℝ := exp (-π * z * rad d Q n ^ 2)

variable {d Q : ℝ} {k : ℕ} {ι : Type*}

theorem gw_eq (hQ : 0 < Q) (z : ℝ) (n : ℕ) :
    gw d Q z n = exp (-freq (d/2) (π * Q ^ (-(2/d))) n * z) := by
  unfold gw
  rw [rad_sq hQ (Nat.cast_nonneg n), freq, div_rpow (Nat.cast_nonneg _) hQ.le, rpow_neg hQ.le,
    inv_div]
  congr 1
  field_simp

theorem gw_summable (hd : 0 < d) (hQ : 0 < Q) {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) {z : ℝ} (hz : 0 < z) :
    Summable fun n => (a n).re * gw d Q z n := by
  have hram := cm_ramanujan hm fun p h => (hp p h).trans (by norm_num)
  have hs := theta_majorant hram (k := d/2) (q := π * Q ^ (-(2/d))) (t := z) (by positivity)
    (by positivity) hz
  refine hs.of_norm_bounded fun n => ?_
  rw [gw_eq hQ, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (exp_pos _).le

namespace Scheme

variable (σ : Scheme d Q k ι)

theorem Dcell_neg (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) (p : ℕ) :
    Dcell d Q k c (fun s => -g s) (fun n => -e n) p = -Dcell d Q k c g e p := by
  unfold Dcell
  rw [neg_add, ← integral_neg, ← Finset.sum_neg_distrib]
  congr 1
  · congr 1; funext s; ring
  · exact Finset.sum_congr rfl fun n _ => by ring

theorem Dr_neg (g : ℝ → ℝ) (e : ℕ → ℝ) (p : ℕ) :
    σ.Dr (fun s => -g s) (fun n => -e n) p = -σ.Dr g e p := by
  unfold Dr
  rw [← tsum_neg]
  refine tsum_congr fun i => ?_
  split_ifs
  · exact Dcell_neg _ _ _ _
  · exact neg_zero.symm

theorem Dr_nonprime (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime) (g : ℝ → ℝ) (e : ℕ → ℝ) {n : ℕ}
    (hn : ¬ n.Prime) : σ.Dr g e n = 0 := by
  unfold Dr
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [ite_eq_right fun h => hn (hS i n h)]

end Scheme

theorem rpow_inv_half {y : ℝ} (hy : 0 < y) (d : ℝ) : (1/y) ^ (-(d/2)) = y ^ (d/2) := by
  rw [one_div, inv_rpow hy.le, rpow_neg hy.le, inv_inv]

theorem E_eq {ι : Type*} (σ : Scheme d Q k ι) (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime) {a : Coeff}
    (hm : CompletelyMultiplicative a) {f G : ℝ → ℝ}
    (eqb : ∀ p, p.Prime → (a p).re = σ.Dr (fun s => f s + G s) (fun n => -comp a n) p) :
    ∀ n, comp a n - σ.Dr (fun s => -(f s + G s)) (comp a) n = (a n).re - if n = 1 then 1 else 0 := by
  set gL : ℝ → ℝ := fun s => -(f s + G s)
  set E : ℕ → ℝ := fun n => comp a n - σ.Dr gL (comp a) n
  show ∀ n, E n = _
  intro n
  simp only [E]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [comp, Scheme.Dr_zero]
    · simp [comp, σ.Dr_nonprime hS _ _ Nat.not_prime_one, hm.1]
  · by_cases hpn : n.Prime
    · have := eqb n hpn
      rw [show (fun s => f s + G s) = fun s => -gL s from funext fun s => by simp [gL]] at this
      rw [σ.Dr_neg] at this
      simp only [comp, hpn, not_true_eq_false, and_false, ite_false]
      rw [ite_eq_right (by omega)]
      linarith
    · simp only [comp, hpn, not_false_eq_true, and_true, h, ite_true,
        σ.Dr_nonprime hS _ _ hpn, sub_zero]
      rw [ite_eq_right (by omega), sub_zero]

theorem nu_reflect [Countable ι] (σ : Scheme d Q k ι) (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime)
    (hd : 1 < d) (hQ : 0 < Q) {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) {f G : ℝ → ℝ}
    {ξ : ℝ} {N : ι → ℝ → ℝ} {γ : ℝ → ℝ}
    (hdom : σ.Dom ξ N γ (fun s => -(f s + G s)) (comp a))
    (hf : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * f s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (hGi : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * G s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (eqf : ∀ t, f t = jker d (rad d Q 1 * t) + σ.T (fun s => -(f s + G s)) (comp a) t)
    (eqb : ∀ p, p.Prime → (a p).re = σ.Dr (fun s => f s + G s) (fun n => -comp a n) p) :
    ∀ y, 0 < y → thetaD d f y = y ^ (-(d/2)) *
      (thetaA d Q (fun n => (a n).re) (1/y) - thetaD d f (1/y) - thetaD d G (1/y)) := by
  have hd0 : 0 < d := by linarith
  set gL : ℝ → ℝ := fun s => -(f s + G s)
  set E : ℕ → ℝ := fun n => comp a n - σ.Dr gL (comp a) n
  have hE : ∀ n, E n = (a n).re - if n = 1 then 1 else 0 := fun n => E_eq σ hS hm eqb n
  have hEs : ∀ z, 0 < z → Summable fun n => E n * gw d Q z n := fun z hz => by
    simp_rw [hE, sub_mul]
    refine (gw_summable hd0 hQ hm hp hz).sub (summable_of_ne_finset_zero (s := {1}) ?_)
    intro n hn
    rw [Finset.mem_singleton] at hn
    rw [ite_eq_right hn, zero_mul]
  have hθE : ∀ z, 0 < z → thetaA d Q E z = thetaA d Q (fun n => (a n).re) z - gw d Q z 1 := by
    intro z hz
    show ∑' n, E n * gw d Q z n = ∑' n, (a n).re * gw d Q z n - gw d Q z 1
    simp_rw [hE, sub_mul]
    rw [Summable.tsum_sub (gw_summable hd0 hQ hm hp hz)
      (summable_of_ne_finset_zero (s := {1}) fun n hn => by
        rw [Finset.mem_singleton] at hn; rw [ite_eq_right hn, zero_mul])]
    congr 1
    rw [tsum_eq_single 1 fun n hn => by rw [ite_eq_right hn, zero_mul]]
    simp [gw]
  have hgL : ∀ z, 0 < z → thetaD d gL z = -(thetaD d f z + thetaD d G z) := fun z hz => by
    unfold thetaD
    rw [← integral_add (hf z hz) (hGi z hz), ← integral_neg]
    congr 1; funext s; simp only [gL]; ring
  have hTb : ∀ t, |σ.T gL (comp a) t| ≤ ∑' i, σ.U N γ (comp a) i := fun t =>
    le_trans (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_rpow (by linarith [abs_nonneg t]) hdom.xi)) (Scheme.T_bound hd0 hQ hdom t)
  have R : ∀ y, 0 < y → thetaD d f y = y ^ (-(d/2)) *
      (thetaA d Q (fun n => (a n).re) (1/y) - thetaD d f (1/y) - thetaD d G (1/y)) := by
    intro y hy
    have hy' : 0 < 1/y := by positivity
    have hgz : IntegrableOn (fun s => exp (-π * (1/y) * s^2) * gL s * (Ωc d * s ^ (d-1)))
        (Ioi 0) := by
      have := ((hf _ hy').add (hGi _ hy')).neg
      refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, Pi.neg_apply, gL]; ring
    have hT := σ.T_theta hd hQ hdom hy hgz (by simp [comp]) (hEs _ hy')
    have h1 : IntegrableOn (fun t => exp (-π * y * t^2) * jker d (rad d Q 1 * t) *
        (Ωc d * t ^ (d-1))) (Ioi 0) :=
      theta_int hd ((jker_continuous hd0).comp (continuous_const.mul continuous_id))
        (fun t => jker_abs_le hd.le _) hy
    have h2 : IntegrableOn (fun t => exp (-π * y * t^2) * σ.T gL (comp a) t *
        (Ωc d * t ^ (d-1))) (Ioi 0) :=
      theta_int hd (Scheme.T_continuous hd0 hQ hdom) hTb hy
    have hsplit : thetaD d f y = thetaD d (fun t => jker d (rad d Q 1 * t)) y +
        thetaD d (σ.T gL (comp a)) y := by
      unfold thetaD
      rw [← integral_add h1 h2]
      congr 1; funext t; rw [eqf t]; ring
    rw [hsplit, jker_gauss hd _ hy, hT, refl]
    rw [hgL _ hy', hθE _ hy', show -π * rad d Q 1 ^ 2 / y = -π * (1/y) * rad d Q 1 ^ 2 by ring]
    unfold gw
    push_cast
    ring
  exact R

theorem nu_symmetric [Countable ι] (σ : Scheme d Q k ι) (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime)
    (hd : 1 < d) (hQ : 0 < Q) {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) {f G : ℝ → ℝ} (hG : Symmetric d Q (G, 0))
    {ξ : ℝ} {N : ι → ℝ → ℝ} {γ : ℝ → ℝ}
    (hdom : σ.Dom ξ N γ (fun s => -(f s + G s)) (comp a))
    (hf : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * f s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (hGi : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * G s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (eqf : ∀ t, f t = jker d (rad d Q 1 * t) + σ.T (fun s => -(f s + G s)) (comp a) t)
    (eqb : ∀ p, p.Prime → (a p).re = σ.Dr (fun s => f s + G s) (fun n => -comp a n) p) :
    Symmetric d Q (0, fun n => (a n).re) := by
  have hd0 : 0 < d := by linarith
  have R := nu_reflect σ hS hd hQ hm hp hdom hf hGi eqf eqb
  intro y hy
  have hy' : 0 < 1/y := by positivity
  have h0 : thetaD d 0 = fun _ => 0 := by funext z; simp [thetaD]
  have hG' : ∀ z, 0 < z → thetaD d G z = z ^ (-(d/2)) * thetaD d G (1/z) := fun z hz => by
    have := hG z hz
    simp only [theta, refl, thetaA, Pi.zero_apply, zero_mul, tsum_zero, add_zero] at this
    exact this
  simp only [theta, refl, h0, zero_add]
  have A := R y hy
  have B := R (1/y) hy'
  rw [one_div_one_div, rpow_inv_half hy] at B
  have C := hG' y hy
  have hyd : y ^ (d/2) * y ^ (-(d/2)) = 1 := by
    rw [← rpow_add hy, add_neg_cancel, rpow_zero]
  have hyd' : 0 < y ^ (d/2) := rpow_pos_of_pos hy _
  set θ := thetaA d Q (fun n => (a n).re)
  have key : θ (1/y) = y ^ (d/2) * θ y := by
    have A' : y ^ (d/2) * thetaD d f y = θ (1/y) - thetaD d f (1/y) - thetaD d G (1/y) := by
      rw [A, ← mul_assoc, hyd, one_mul]
    have C' : y ^ (d/2) * thetaD d G y = thetaD d G (1/y) := by
      rw [C, ← mul_assoc, hyd, one_mul]
    linear_combination -A' + B - C'
  rw [key, ← mul_assoc, mul_comm (y ^ (-(d/2))), hyd, one_mul]

theorem axioms [Countable ι] (σ : Scheme d Q k ι) (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime)
    (hd : 1 < d) (hQ : 0 < Q) {a : Coeff} (hr : RealCoeff a) (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) (hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ))
    {f G : ℝ → ℝ} (hG : Symmetric d Q (G, 0))
    {ξ : ℝ} {N : ι → ℝ → ℝ} {γ : ℝ → ℝ}
    (hdom : σ.Dom ξ N γ (fun s => -(f s + G s)) (comp a))
    (hf : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * f s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (hGi : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * G s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (eqf : ∀ t, f t = jker d (rad d Q 1 * t) + σ.T (fun s => -(f s + G s)) (comp a) t)
    (eqb : ∀ p, p.Prime → (a p).re = σ.Dr (fun s => f s + G s) (fun n => -comp a n) p) :
    Symmetric d Q (0, fun n => (a n).re) ∧ SelbergClass a ∧ IsEntire a ∧ HasDegree a d ∧
      OurFE d Q a (Lnu d Q (0, fun n => (a n).re)) ∧
      (∀ s, Lnu d Q (0, fun n => (a n).re) (conj s) =
        conj (Lnu d Q (0, fun n => (a n).re) s)) ∧
      ∀ s : ℂ, 1 ≤ s.re → LSeriesSummable a s ∧
        HasProd (fun p : Nat.Primes => (1 - a p * (p : ℂ) ^ (-s))⁻¹) (LSeries a s) ∧
        LSeries a s ≠ 0 := by
  have hsym := nu_symmetric σ hS hd hQ hm hp hG hdom hf hGi eqf eqb
  exact ⟨hsym, axioms_core (by linarith) hQ hr hm hp hs hsym⟩

end Selberg.Radial
