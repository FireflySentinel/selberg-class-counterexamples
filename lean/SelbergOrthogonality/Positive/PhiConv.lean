module

public import SelbergOrthogonality.Positive.Phi
public import SelbergOrthogonality.TwistKernelDecay

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Selberg.Positive

def KcF : ℕ → ℝ → ℂ := fun _ => twistGammaKernel π 2 (1 / 2)

def Kc (n : ℕ) : ℝ → ℂ := twistMellinKernelProduct KcF n

theorem KcF_hasMellin {s : ℂ} (hs : 0 < s.re + 1 / 2) (j : ℕ) :
    HasMellin (KcF j) s (Complex.Gammaℝ (s + 1 / 2)) := by
  have h := twistGammaKernel_hasMellin (c := π) (k := 2) (μ := 1 / 2) pi_pos two_pos (s := s) hs
  show HasMellin (twistGammaKernel π 2 (1 / 2)) s _
  convert h using 1
  rw [Complex.Gammaℝ_def]
  push_cast
  rw [neg_div]
  ring

theorem Kc_hasMellin (n : ℕ) {s : ℂ} (hs : 0 < s.re + 1 / 2) :
    HasMellin (Kc n) s (Complex.Gammaℝ (s + 1 / 2) ^ (n + 1)) := by
  have h := twistMellinKernelProduct_hasMellin KcF (fun _ => Complex.Gammaℝ (s + 1 / 2))
    (n := n) (fun j _ => KcF_hasMellin hs j)
  rwa [Finset.prod_const, Finset.card_range] at h

theorem Kc_real (n : ℕ) : ∀ x : ℝ, 0 < x → (Kc n x).im = 0 ∧ 0 ≤ (Kc n x).re := by
  have hf : ∀ (j : ℕ) (y : ℝ), 0 < y → (KcF j y).im = 0 ∧ 0 ≤ (KcF j y).re := fun j y hy =>
    ⟨Complex.ofReal_im _, by rw [KcF, twistGammaKernel, Complex.ofReal_re]; positivity⟩
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    intro x hx
    change (twistMellinConvolution (Kc n) (KcF (n + 1)) x).im = 0 ∧
      0 ≤ (twistMellinConvolution (Kc n) (KcF (n + 1)) x).re
    exact ⟨twistMellinConvolution_real (fun _ hy => (ih _ hy).1) (fun _ hy => (hf _ _ hy).1) x,
      twistMellinConvolution_real_nonneg (fun _ hy => (ih _ hy).1) (fun _ hy => (hf _ _ hy).1)
        (fun _ hy => (ih _ hy).2) (fun _ hy => (hf _ _ hy).2) x⟩

theorem Kc_log_bound (n : ℕ) :
    TwistKernelBound (((n : ℝ) + 1) * 2⁻¹) (π / 2) (fun u => Kc n (exp u)) ∧
      Integrable (twistKernelWeight (((n : ℝ) + 1) * 2⁻¹) (π / 2) (fun u => Kc n (exp u))) := by
  obtain ⟨h0, h0i⟩ := twistGammaKernel_log_bound (c := π) (k := 2) (μ := 1 / 2) pi_pos two_pos
    (by norm_num)
  have h0i := h0i (by norm_num)
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact ⟨h0, h0i⟩
  | succ n ih =>
    obtain ⟨h, hi⟩ := twistLogConvolution_kernelBound ih.1 h0 ih.2
    have e : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
    have e2 : (((n : ℝ) + 1) + 1) * 2⁻¹ = ((n : ℝ) + 1) * 2⁻¹ + 2⁻¹ := by ring
    have hh := And.intro h (hi h0i)
    simp only [Kc, min_self] at hh
    simp only [Kc, KcF, twistMellinKernelProduct, twistMellinConvolution, Real.log_exp, e, e2]
    exact hh

theorem Kc_continuousOn (n : ℕ) : ContinuousOn (Kc n) (Ioi 0) := by
  have hc := (Kc_log_bound n).1.continuous
  have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun _ hx => mem_compl_singleton_iff.mpr (ne_of_gt hx)
  refine (hc.comp_continuousOn hlog).congr fun x hx => ?_
  simp only [Function.comp_apply, exp_log (show (0 : ℝ) < x from hx)]

theorem Kc_decay (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    ‖Kc n x‖ ≤ C * exp (-(π / 2) * x ^ (((n : ℝ) + 1) * 2⁻¹)⁻¹) := by
  obtain ⟨C, hC, hb⟩ := (Kc_log_bound n).1.bounded
  refine ⟨C, hC, fun x hx => ?_⟩
  have h' := hb (Real.log x)
  have hh : 0 < ((n : ℝ) + 1) * 2⁻¹ := by positivity
  have hx' : Real.exp (Real.log x / (((n : ℝ) + 1) * 2⁻¹)) = x ^ (((n : ℝ) + 1) * 2⁻¹)⁻¹ := by
    rw [rpow_def_of_pos hx, div_eq_mul_inv]
  rw [twistKernelWeight, exp_log hx, hx', norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_exp] at h'
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact h'

def PhiV (d : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ (-(1 / 2 : ℂ)) • Kc (d - 1) x

theorem PhiV_hasMellin {d : ℕ} (hd : 1 ≤ d) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (PhiV d) s (GR d s) := by
  have h := Kc_hasMellin (d - 1) (s := s + -(1 / 2 : ℂ)) (by simp; linarith)
  rw [Nat.sub_add_cancel hd, show s + -(1 / 2 : ℂ) + 1 / 2 = s by ring] at h
  refine ⟨MellinConvergent.cpow_smul.mpr h.1, ?_⟩
  show mellin (fun t : ℝ => (t : ℂ) ^ (-(1 / 2 : ℂ)) • Kc (d - 1) t) s = GR d s
  rw [mellin_cpow_smul, h.2, GR]

theorem cpow_neg_half_real {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hx.le]
  push_cast
  rfl

theorem PhiV_continuousAt {d : ℕ} {x : ℝ} (hx : 0 < x) : ContinuousAt (PhiV d) x := by
  have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-(1 / 2 : ℂ))) x :=
    (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Or.inl (by simpa using hx))
  have h2 : ContinuousAt (Kc (d - 1)) x :=
    (Kc_continuousOn (d - 1)).continuousAt (isOpen_Ioi.mem_nhds hx)
  exact h1.smul h2

theorem Phi_eq_PhiV {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) : (Phi d x : ℂ) = PhiV d x := by
  have hd1 : 1 ≤ d := by omega
  have hline : ∀ y : ℝ, mellin (PhiV d) ((1 : ℝ) + y * Complex.I) = GR d ((1 : ℝ) + y * Complex.I) := fun y =>
    (PhiV_hasMellin hd1 (s := (1 : ℝ) + y * Complex.I) (by simp)).2
  have hM : MellinConvergent (PhiV d) (1 : ℝ) := (PhiV_hasMellin hd1 (s := ((1 : ℝ) : ℂ))
    (by simp)).1
  have hV : Complex.VerticalIntegrable (mellin (PhiV d)) 1 := by
    have := GR_line_integrable hd (σ := 1) one_pos (by norm_num)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [line]
    exact (hline y).symm
  rw [Phi_ofReal d hx, PhiC, ← mellinInv_mellin_eq 1 (PhiV d) hx hM hV (PhiV_continuousAt hx)]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hline y]

theorem PhiV_re {d : ℕ} {x : ℝ} (hx : 0 < x) :
    PhiV d x = ((x ^ (-(1 / 2 : ℝ)) * (Kc (d - 1) x).re : ℝ) : ℂ) := by
  rw [PhiV, cpow_neg_half_real hx, smul_eq_mul]
  apply Complex.ext <;> simp [(Kc_real (d - 1) x hx).1]

theorem Phi_eq_Kc {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    Phi d x = x ^ (-(1 / 2 : ℝ)) * (Kc (d - 1) x).re := by
  have h := Phi_eq_PhiV hd hx
  rw [PhiV_re hx] at h
  exact_mod_cast h

theorem Phi_nonneg {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) : 0 ≤ Phi d x := by
  rw [Phi_eq_Kc hd hx]
  exact mul_nonneg (by positivity) (Kc_real (d - 1) x hx).2

theorem Phi_hasMellin_all {d : ℕ} (hd : 3 ≤ d) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x => (Phi d x : ℂ)) s (GR d s) := by
  have h := PhiV_hasMellin (by omega : 1 ≤ d) hs
  have heq : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • PhiV d x = (x : ℂ) ^ (s - 1) • (Phi d x : ℂ) :=
    fun x hx => by rw [Phi_eq_PhiV hd hx]
  refine ⟨h.1.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← h.2]
  exact (setIntegral_congr_fun measurableSet_Ioi heq).symm

theorem Phi_decay {d : ℕ} (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    ‖Phi d x‖ ≤ C * x ^ (-(1 / 2 : ℝ)) * exp (-(π / 2) * x ^ ((d : ℝ) / 2)⁻¹) := by
  obtain ⟨C, hC, h⟩ := Kc_decay (d - 1)
  have e : (((d - 1 : ℕ) : ℝ) + 1) * 2⁻¹ = (d : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  refine ⟨C, hC, fun x hx => ?_⟩
  have hk := h x hx
  rw [e] at hk
  rw [Phi_eq_Kc hd hx, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < x ^ (-(1 / 2 : ℝ)))]
  have : |(Kc (d - 1) x).re| ≤ ‖Kc (d - 1) x‖ := Complex.abs_re_le_norm _
  calc x ^ (-(1 / 2 : ℝ)) * |(Kc (d - 1) x).re|
      ≤ x ^ (-(1 / 2 : ℝ)) * (C * exp (-(π / 2) * x ^ ((d : ℝ) / 2)⁻¹)) := by
        gcongr; exact this.trans hk
    _ = _ := by ring

end Selberg.Positive
