module

public import SelbergOrthogonality.Positive.RectRes
public import SelbergOrthogonality.NearOne.StartZeros

@[expose] public section

noncomputable section

open Complex Set Filter
open scoped Topology

namespace Selberg.Positive

theorem FA_eq_hZ (_hRH : _root_.RiemannHypothesis) {k : ℕ} {Z : Finset ℂ} {D : ℕ → ℂ} {s : ℂ}
    (_hs : 1 / 2 < s.re) (_hZ0 : ∀ z ∈ Z, 0 ≤ z.re) (hs1 : s ≠ 1) (hsz : ∀ z ∈ Z, s + z ≠ 1) :
    NearOne.FA k Z D s = NearOne.hZ k Z (LSeries D) s * (s - 1) ^ (-(k : ℤ)) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz : riemannZeta s = NearOne.Xz s / (s - 1) := by
    rw [NearOne.Xz_of_ne hs1]; field_simp
  have hzz : ∀ z ∈ Z, riemannZeta (s + z) = NearOne.Xz (s + z) / (s + z - 1) := fun z hz' => by
    have := sub_ne_zero.mpr (hsz z hz')
    rw [NearOne.Xz_of_ne (hsz z hz')]; field_simp
  have hp : ∏ z ∈ Z, (NearOne.Xz (s + z) / (s + z - 1))⁻¹ =
      ∏ z ∈ Z, ((s + z - 1) * (NearOne.Xz (s + z))⁻¹) :=
    Finset.prod_congr rfl fun z _ => by rw [inv_div, div_eq_mul_inv]
  unfold NearOne.FA NearOne.hZ
  rw [hz, Finset.prod_congr rfl hzz, ← Finset.prod_inv_distrib, hp, zpow_neg, zpow_natCast, div_pow]
  ring

theorem cpow_eq_eL {x : ℝ} (hx : 0 < x) (s : ℂ) : (x : ℂ) ^ (s - 1) = eL 1 (Real.log x) s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, eL, mul_comm]

theorem hZ_differentiableAt (hRH : _root_.RiemannHypothesis) {k : ℕ} {Z : Finset ℂ}
    (hZ0 : ∀ z ∈ Z, 0 ≤ z.re) {W : ℂ → ℂ} {s : ℂ} (hs : 1 / 2 < s.re) (hW : DifferentiableAt ℂ W s) :
    DifferentiableAt ℂ (NearOne.hZ k Z W) s := by
  have hprod : DifferentiableAt ℂ (fun s => ∏ z ∈ Z, ((s + z - 1) * (NearOne.Xz (s + z))⁻¹)) s := by
    refine DifferentiableAt.fun_finsetProd (u := Z) (f := fun z s => (s + z - 1) * (NearOne.Xz (s + z))⁻¹) fun z hz => ?_
    have hX : NearOne.Xz (s + z) ≠ 0 :=
      NearOne.Xz_ne_zero hRH (by simp only [add_re]; linarith [hZ0 z hz])
    have hd : DifferentiableAt ℂ (fun s => s + z) s := differentiableAt_id.add_const z
    exact (hd.sub_const 1).mul ((NearOne.differentiable_Xz.differentiableAt.comp s hd).inv hX)
  unfold NearOne.hZ
  exact (((NearOne.differentiable_Xz s).pow k).mul hprod).mul hW

theorem rhoA_poly (hRH : _root_.RiemannHypothesis) {d ℓ e k N : ℕ} {δ ε₁ R₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 5) (hε₁ : 0 < ε₁) (hR₀ : 0 ≤ R₀) {Z : Finset ℂ}
    {α : ℕ → Fin d → ℂ} (h : NearOne.AHyp d ℓ k N δ R₀ Z α) :
    ∃ c : ℕ → ℂ, ∀ x : ℝ, 0 < x →
      NearOne.rho (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z α)) (NearOne.boxL δ (R₀ + 1))
        (NearOne.boxR ε₁ (R₀ + 1)) x = ∑ j ∈ Finset.range k, c j * (Real.log x : ℂ) ^ j := by
  obtain ⟨M, -, hM⟩ := NearOne.Dparts d ℓ e k N
  obtain ⟨-, hDd, -, -, -⟩ := hM Z α h
  set D := NearOne.Dcoef d ℓ e k Z α
  set g := NearOne.hZ k Z (LSeries D)
  set U : Set ℂ := {s | 3 / 4 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hg : DifferentiableOn ℂ g U := fun s hs =>
    (hZ_differentiableAt hRH h.re0 (by simp only [U, mem_ofPred_eq] at hs; linarith)
      (hDd s (by simp only [U, mem_ofPred_eq] at hs; linarith))).differentiableWithinAt
  set z0 := NearOne.boxL δ (R₀ + 1)
  set w0 := NearOne.boxR ε₁ (R₀ + 1)
  have hz0r : z0.re = 1 - δ := rfl
  have hz0i : z0.im = -(R₀ + 1) := rfl
  have hw0r : w0.re = 1 + ε₁ := rfl
  have hw0i : w0.im = R₀ + 1 := rfl
  have hzw : z0.re ≤ w0.re := by rw [hz0r, hw0r]; linarith
  have hzw' : z0.im ≤ w0.im := by rw [hz0i, hw0i]; linarith
  have hRU : Rectangle z0 w0 ⊆ U := by
    intro s hs
    simp only [Rectangle, mem_reProdIm, uIcc_of_le hzw, uIcc_of_le hzw', mem_Icc] at hs
    simp only [U, mem_ofPred_eq]
    rw [hz0r] at hs
    linarith [hs.1.1]
  have hp : Rectangle z0 w0 ∈ 𝓝 (1 : ℂ) := by
    rw [rectangle_mem_nhds_iff, uIoo_of_le hzw, uIoo_of_le hzw', mem_reProdIm, hz0r, hw0r, hz0i, hw0i]
    simp only [one_re, one_im, mem_Ioo]
    constructor <;> constructor <;> linarith
  refine ⟨fun j => tc g 1 (k - 1 - j) 1 / (j.factorial : ℂ), fun x hx => ?_⟩
  have heq : EqOn (fun s => NearOne.FA k Z D s * (x : ℂ) ^ (s - 1))
      (fun s => g s * eL 1 (Real.log x) s * (s - 1) ^ (-(k : ℤ))) (RectangleBorder z0 w0) := by
    intro s hs
    have hs1 : s ≠ 1 := fun e => sub_ne_of_border hzw hzw' hp hs (by rw [e, sub_self])
    have hsre : 1 - δ ≤ s.re := by
      have := (rectangleBorder_subset_rectangle z0 w0) hs
      simp only [Rectangle, mem_reProdIm, uIcc_of_le hzw, mem_Icc] at this
      rw [hz0r] at this
      exact this.1.1
    have hsz : ∀ z ∈ Z, s + z ≠ 1 := by
      intro z hz e
      have hzr0 := h.re0 z hz
      have hzr1 := h.re1 z hz
      have hzn := h.norm z hz
      have him : |z.im| ≤ R₀ := (abs_im_le_norm z).trans hzn
      have hsre' : s.re = 1 - z.re := by
        have := congrArg re e; simp only [add_re, one_re] at this; linarith
      have hsim : s.im = -z.im := by
        have := congrArg im e; simp only [add_im, one_im] at this; linarith
      rcases hs with ((hs | hs) | hs) | hs <;> rw [mem_reProdIm] at hs
      · have := mem_singleton_iff.mp hs.2
        rw [hz0i] at this
        rw [hsim] at this
        have : |z.im| = R₀ + 1 := by rw [show z.im = R₀ + 1 by linarith]; exact abs_of_pos (by linarith)
        linarith
      · have := mem_singleton_iff.mp hs.1
        rw [hz0r] at this
        linarith
      · have := mem_singleton_iff.mp hs.2
        rw [hw0i] at this
        rw [hsim] at this
        have : |z.im| = R₀ + 1 := by
          rw [show z.im = -(R₀ + 1) by linarith, abs_neg]; exact abs_of_pos (by linarith)
        linarith
      · have := mem_singleton_iff.mp hs.1
        rw [hw0r] at this
        linarith
    simp only
    rw [FA_eq_hZ hRH (by linarith) h.re0 hs1 hsz, cpow_eq_eL hx]
    ring
  rw [NearOne.rho, show NearOne.paperRectangleIntegral = RectangleIntegral (E := ℂ) from rfl,
    RectangleIntegral_congr heq,
    rect_taylor_exp hU hg hzw hzw' hRU hp (Real.log x : ℂ) k]
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [I_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [show k - 1 - (k - 1 - j) = j by omega]
  ring

end Selberg.Positive
