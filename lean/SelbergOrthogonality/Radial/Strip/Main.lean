module

public import SelbergOrthogonality.Radial.Strip.Theta
public import SelbergOrthogonality.Radial.System

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

theorem mellinConvergent_theta {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hc : ContinuousOn f (Ioi 0))
    (hs : ThetaSymmetry f k) (hd : ExpDecay f) (z : ℂ) : MellinConvergent f z := by
  have h : ∀ t : ℝ, 0 < t → ‖f (1/t)‖ = t ^ k * ‖f t‖ := fun t ht => by
    rw [hs t ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg ht.le _)]
  obtain ⟨b, C, hb, hC0, hC⟩ := hd
  have hm : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - 1) • f t) (Ioi 0) := fun t ht =>
    ((Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht))).continuousWithinAt).smul
      (hc t ht)
  exact (kernelMajorant_int.const_mul (C * Real.exp ((k + 1 + ‖z‖) ^ 2 / b))).mono'
    (hm.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => integrand_bound hk h hb hC0 hC z t ht)

theorem mellin_reflect {F : ℝ → ℂ} {D : ℝ} {z : ℂ} (hF : MellinConvergent F (D - z)) :
    MellinConvergent (fun y : ℝ => ((y ^ (-D) : ℝ) : ℂ) * F (1 / y)) z ∧
      mellin (fun y : ℝ => ((y ^ (-D) : ℝ) : ℂ) * F (1 / y)) z = mellin F (D - z) := by
  have e1 : ∀ y ∈ Ioi (0:ℝ), ((y ^ (-D) : ℝ) : ℂ) * F (1 / y) =
      (y : ℂ) ^ (-(D : ℂ)) • F (y ^ (-1 : ℝ)) := fun y hy => by
    rw [smul_eq_mul, Complex.ofReal_cpow (le_of_lt hy), rpow_neg_one, one_div]
    push_cast; rfl
  have hc1 : MellinConvergent (fun y => F (y ^ (-1 : ℝ))) (z + -(D : ℂ)) := by
    rw [MellinConvergent.comp_rpow (by norm_num : (-1:ℝ) ≠ 0)]
    convert hF using 2
    push_cast; ring
  have hc2 := (MellinConvergent.cpow_smul (f := fun y => F (y ^ (-1 : ℝ))) (s := z)
    (a := -(D : ℂ))).mpr hc1
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent at hc2 ⊢
    refine hc2.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only
    rw [e1 y hy]
  · have : mellin (fun y : ℝ => ((y ^ (-D) : ℝ) : ℂ) * F (1 / y)) z =
        mellin (fun y : ℝ => (y : ℂ) ^ (-(D : ℂ)) • F (y ^ (-1 : ℝ))) z :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by simp only; rw [e1 y hy]
    rw [this, mellin_cpow_smul, mellin_comp_rpow]
    simp only [abs_neg, abs_one, inv_one, one_smul]
    congr 1
    push_cast; ring

def ThE (d Q : ℝ) (k : ℕ) {ι : Type*} (σ : Scheme d Q k ι) (g : ℝ → ℝ) (e : ℕ → ℝ) (y : ℝ) : ℝ :=
  gw d Q y 1 + ∑' i, thcell d Q k (σ.cell i) g e y

def Efun (d Q : ℝ) (k : ℕ) {ι : Type*} (σ : Scheme d Q k ι) (g : ℝ → ℝ) (e : ℕ → ℝ) (s : ℂ) : ℂ :=
  1 + ∑' i, blk d Q k (σ.cell i) g e s

variable {d Q : ℝ} {k : ℕ} {ι : Type*}

theorem ThE_eq [Countable ι] (σ : Scheme d Q k ι) (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime)
    (hd : 0 < d) (hQ : 0 < Q) {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) {f G : ℝ → ℝ}
    (hf : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * f s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (hGi : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * G s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (eqb : ∀ p, p.Prime → (a p).re = σ.Dr (fun s => f s + G s) (fun n => -comp a n) p)
    {y : ℝ} (hy : 0 < y) :
    ThE d Q k σ (fun t => -(f t + G t)) (comp a) y =
      thetaA d Q (fun n => (a n).re) y - thetaD d f y - thetaD d G y := by
  set gL : ℝ → ℝ := fun t => -(f t + G t)
  have hE : ∀ n, comp a n - σ.Dr gL (comp a) n = (a n).re - if n = 1 then 1 else 0 :=
    E_eq σ hS hm eqb
  have hgz : IntegrableOn (fun s => exp (-π * y * s^2) * gL s * (Ωc d * s ^ (d-1))) (Ioi 0) := by
    refine ((hf y hy).add (hGi y hy)).neg.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.neg_apply, gL]; ring
  have hfin : Summable fun n : ℕ => (if n = 1 then (1:ℝ) else 0) * exp (-π * y * rad d Q n ^ 2) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn => by
      rw [Finset.mem_singleton] at hn; rw [ite_eq_right hn, zero_mul]
  have hA : Summable fun n => (comp a n - σ.Dr gL (comp a) n) * exp (-π * y * rad d Q n ^ 2) := by
    simp_rw [hE, sub_mul]
    exact (gw_summable hd hQ hm hp hy).sub hfin
  have h := Scheme.thcell_hasSum hd hQ hgz (by simp [comp]) hA
  have h1 : thetaD d gL y = -(thetaD d f y + thetaD d G y) := by
    unfold thetaD
    rw [← integral_add (hf y hy) (hGi y hy), ← integral_neg]
    congr 1; funext s; simp only [gL]; ring
  have h2 : thetaA d Q (fun n => comp a n - σ.Dr gL (comp a) n) y =
      thetaA d Q (fun n => (a n).re) y - gw d Q y 1 := by
    unfold thetaA
    simp_rw [hE, sub_mul]
    rw [Summable.tsum_sub (f := fun n => (a n).re * exp (-π * y * rad d Q n ^ 2))
      (gw_summable hd hQ hm hp hy) hfin]
    congr 1
    rw [tsum_eq_single 1 fun n hn => by rw [ite_eq_right hn, zero_mul]]
    simp [gw]
  unfold ThE
  rw [h.tsum_eq, h1, h2]
  ring

theorem strip_main [Countable ι] (σ : Scheme d Q k ι) (hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime)
    (hd : 1 < d) (hQ : 0 < Q) {a : Coeff} (hr : RealCoeff a) (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) {f G : ℝ → ℝ} (hG : Symmetric d Q (G, 0))
    {ξ : ℝ} {N : ι → ℝ → ℝ} {γ : ℝ → ℝ}
    (hdom : σ.Dom ξ N γ (fun s => -(f s + G s)) (comp a))
    (hf : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * f s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (hGi : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * G s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (eqf : ∀ t, f t = jker d (rad d Q 1 * t) + σ.T (fun s => -(f s + G s)) (comp a) t)
    (eqb : ∀ p, p.Prime → (a p).re = σ.Dr (fun s => f s + G s) (fun n => -comp a n) p)
    (hb : ∀ i, ∃ M, ∀ t ∈ rI d Q (σ.cell i), |f t + G t| ≤ M)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hsum : ∀ w : ℂ, 0 < w.re → w.re < 1 → Summable fun i => ∫ y : ℝ in Ioi 0,
      ‖(y : ℂ) ^ (((d / 2 : ℝ) : ℂ) * w - 1) •
        (thcell d Q k (σ.cell i) (fun t => -(f t + G t)) (comp a) y : ℂ)‖) :
    Lnu d Q (0, fun n => (a n).re) s =
      Lnu d Q (G, fun _ => 0) s +
        Cf d Q s * Efun d Q k σ (fun t => -(f t + G t)) (comp a) s +
        Cf d Q (1 - s) * Efun d Q k σ (fun t => -(f t + G t)) (comp a) (1 - s) := by
  have hd0 : 0 < d := by linarith
  set gL : ℝ → ℝ := fun t => -(f t + G t)
  set D : ℝ := d / 2
  have hE : ∀ w : ℂ, 0 < w.re → w.re < 1 →
      HasMellin (fun y => (ThE d Q k σ gL (comp a) y : ℂ)) ((D : ℂ) * w)
        (Cf d Q w * Efun d Q k σ gL (comp a) w) := by
    intro w hw0 hw1
    have hcell : ∀ i, HasMellin (fun y => (thcell d Q k (σ.cell i) gL (comp a) y : ℂ)) ((D : ℂ) * w)
        (Cf d Q w * blk d Q k (σ.cell i) gL (comp a) w) := fun i => by
      obtain ⟨M, hM⟩ := hb i
      exact thcell_hasMellin hd0 hQ (σ.good i).a_nonneg (σ.good i).a_lt.le
        (fun p hp => lt_of_le_of_lt (σ.good i).a_nonneg ((σ.good i).mem p hp).1) hdom.meas
        (fun t ht => by simp only [gL, abs_neg]; exact hM t ht) _ hw0 hw1
    obtain ⟨hc, hsm⟩ := mellin_tsum (fun i => (hcell i).1) (hsum w hw0 hw1)
    have h1 : HasMellin (fun y => ∑' i, (thcell d Q k (σ.cell i) gL (comp a) y : ℂ)) ((D : ℂ) * w)
        (Cf d Q w * ∑' i, blk d Q k (σ.cell i) gL (comp a) w) := by
      refine ⟨hc, ?_⟩
      rw [← hsm.tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun i => (hcell i).2
    have h0 := atom_hasMellin hd0 hQ hw0 (n := 1) one_pos
    have h2 := HasMellin.add' h0 h1
    have e : Cf d Q w * Efun d Q k σ gL (comp a) w = Cf d Q w * (((1:ℝ)) : ℂ) ^ (-w) +
        Cf d Q w * ∑' i, blk d Q k (σ.cell i) gL (comp a) w := by
      rw [Complex.ofReal_one, Complex.one_cpow, Efun, mul_add, mul_one]
    rw [← e] at h2
    refine HasMellin.congr' h2 fun y _ => ?_
    simp only [ThE, gw, Nat.cast_one]
    push_cast
    rfl
  have hT : ∀ y, 0 < y → ThE d Q k σ gL (comp a) y =
      thetaA d Q (fun n => (a n).re) y - thetaD d f y - thetaD d G y := fun y hy =>
    ThE_eq σ hS hd0 hQ hm hp hf hGi eqb hy
  have hR := nu_reflect σ hS hd hQ hm hp hdom hf hGi eqf eqb
  have hs0' : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hs1' : (1 - s).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hE1 := hE (1 - s) hs0' hs1'
  have hF : HasMellin (fun y => (thetaD d f y : ℂ)) ((D : ℂ) * s)
      (Cf d Q (1 - s) * Efun d Q k σ gL (comp a) (1 - s)) := by
    have e1 : (D : ℂ) - (D : ℂ) * s = (D : ℂ) * (1 - s) := by ring
    have hc : MellinConvergent (fun y => (ThE d Q k σ gL (comp a) y : ℂ)) ((D : ℂ) - (D : ℂ) * s) := by
      rw [e1]; exact hE1.1
    obtain ⟨h1, h2⟩ := mellin_reflect hc
    refine HasMellin.congr' ⟨h1, by rw [h2, e1]; exact hE1.2⟩ fun y hy => ?_
    have hy' : 0 < 1 / y := by positivity
    rw [hR y hy, ← hT (1 / y) hy']
    push_cast
    rfl
  have hram := cm_ramanujan hm fun p h => (hp p h).trans (by norm_num)
  have hsym := nu_symmetric σ hS hd hQ hm hp hG hdom hf hGi eqf eqb
  have hk : 0 < d / 2 := by positivity
  have hq : 0 < π * Q ^ (-(2 / d)) := by positivity
  have hAc : MellinConvergent (fun y => (theta d Q (0, fun n => (a n).re) y : ℂ)) ((D : ℂ) * s) := by
    rw [theta_bridge hQ hr]
    exact mellinConvergent_theta hk (theta_continuous hram hk hq) (theta_symm hQ hr hsym)
      (theta_decay hram hk hq) _
  have hA : HasMellin (fun y => (theta d Q (0, fun n => (a n).re) y : ℂ)) ((D : ℂ) * s)
      (Lnu d Q (0, fun n => (a n).re) s) := ⟨hAc, rfl⟩
  have hG' := HasMellin.sub' (HasMellin.sub' hA (hE s hs0 hs1)) hF
  have hG'' : HasMellin (fun y => (theta d Q (G, fun _ => 0) y : ℂ)) ((D : ℂ) * s)
      (Lnu d Q (0, fun n => (a n).re) s - Cf d Q s * Efun d Q k σ gL (comp a) s -
        Cf d Q (1 - s) * Efun d Q k σ gL (comp a) (1 - s)) := by
    refine HasMellin.congr' hG' fun y hy => ?_
    have h0 : thetaD d 0 y = 0 := by simp [thetaD]
    have h0' : thetaA d Q (fun _ => 0) y = 0 := by simp [thetaA]
    simp only [theta, h0, h0', zero_add, add_zero]
    rw [hT y hy]
    push_cast
    ring
  have hL : Lnu d Q (G, fun _ => 0) s = Lnu d Q (0, fun n => (a n).re) s -
      Cf d Q s * Efun d Q k σ gL (comp a) s -
        Cf d Q (1 - s) * Efun d Q k σ gL (comp a) (1 - s) := hG''.2
  rw [hL]
  ring

end Selberg.Radial
