module

public import SelbergOrthogonality.NearOne.StartSM
public import SelbergOrthogonality.NearOne.InverseOps

@[expose] public section

noncomputable section

open Finset Complex Set MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Selberg.NearOne

def StruncR (c : ℕ → ℝ) (ρ : ℝ → ℝ) (g : ℝ → ℝ) (x T : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, c n * g (n * x) - ∫ m in (0 : ℝ)..T, ρ m * g (m * x)

theorem strunc_real {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} (hc : ∀ n, (c n).im = 0)
    (hρ : ∀ m : ℝ, 0 < m → (rho F z w m).im = 0) (g : ℝ → ℝ) {x T : ℝ} (hT : 0 ≤ T) :
    Strunc c F z w (fun y => (g y : ℂ)) x T = ↑(StruncR (cRe c) (ρRe F z w) g x T) := by
  unfold Strunc StruncR
  push_cast
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    congr 1
    exact Complex.ext (by simp [cRe]) (by simp [hc n])
  · rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun m hm => ?_)
    rw [uIoc_of_le hT] at hm
    have hm0 : 0 < m := hm.1
    push_cast
    congr 1
    rw [ρRe, indicator_of_mem (show m ∈ Ioi (0 : ℝ) from hm0)]
    exact Complex.ext (by simp) (by simp [hρ m hm0])

theorem im_of_tendsto {u : ℝ → ℂ} {L : ℂ} (hu : Tendsto u atTop (𝓝 L))
    (h0 : ∀ᶠ T in atTop, (u T).im = 0) : L.im = 0 := by
  have h1 : Tendsto (fun T => (u T).im) atTop (𝓝 L.im) := (Complex.continuous_im.tendsto L).comp hu
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h0.mono fun T hT => hT.symm))

theorem inverse_real (hRH : _root_.RiemannHypothesis) (d ℓ e k N : ℕ) {δ ε₁ R₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 5) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 100) (hR₀ : 0 ≤ R₀)
    {Z : Finset ℂ} {α : ℕ → Fin d → ℂ} (h : AHyp d ℓ k N δ R₀ Z α) (hα : ∀ p, ConjClosed (α p))
    (hZc : ∀ z ∈ Z, conj z ∈ Z) {f : ℝ → ℝ} {γ β C C' : ℝ}
    (hf : Weighted (fun x => (f x : ℂ)) γ β C) (hf' : Weighted (xD fun x => (f x : ℂ)) γ β C')
    (hγ0 : 0 ≤ γ) (hγ : γ < 4 / 5) (hβ : 1 - δ < β) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T => StruncR (cRe (Acoef d ℓ e α))
      (ρRe (FA k Z (Dcoef d ℓ e k Z α)) (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1))) f x T) atTop
      (𝓝 ((Sop (Acoef d ℓ e α) (FA k Z (Dcoef d ℓ e k Z α)) (boxL δ (R₀ + 1))
        (boxR ε₁ (R₀ + 1)) (fun y => (f y : ℂ)) x).re)) ∧
    Tendsto (fun T => StruncR (cRe (Bcoef d ℓ e α))
      (ρRe (FB k Z (Dinv d ℓ e k Z α)) (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1)))
      (fun y => (Sop (Acoef d ℓ e α) (FA k Z (Dcoef d ℓ e k Z α)) (boxL δ (R₀ + 1))
        (boxR ε₁ (R₀ + 1)) (fun y => (f y : ℂ)) y).re) x T) atTop (𝓝 (f x)) := by
  obtain ⟨K, -, hK⟩ := signedHyp_AB hRH d ℓ e k N (ε₁ := ε₁) hδ hε₁ hR₀
  obtain ⟨hA, hB, hAB⟩ := hK Z α h
  set zb := boxL δ (R₀ + 1)
  set wb := boxR ε₁ (R₀ + 1)
  have hzw : zb.re ≤ wb.re := by simp only [zb, wb, boxL, boxR]; linarith
  have hzw' : zb.im ≤ wb.im := by simp only [zb, wb, boxL, boxR]; linarith
  have hz : 4 / 5 < zb.re := by simp only [zb, boxL]; linarith
  have hw : wb.re ≤ 101 / 100 := by simp only [wb, boxR]; linarith
  have hAB' : ∀ s : ℂ, 4 / 5 < s.re → s.re < zb.re → s.re < zb.re →
      FA k Z (Dcoef d ℓ e k Z α) s * FB k Z (Dinv d ℓ e k Z α) s = 1 :=
    fun s h1 h2 _ => hAB s (by linarith) (by simp only [zb, boxL] at h2; linarith)
  obtain ⟨t1, t2⟩ := SBSA_tendsto hA hzw hzw' hz hw hB hzw hzw' hz hw hAB' hf hf' hγ0 hγ
    (by simp only [zb, boxL]; linarith) hx
  have hr := fun n => real_coeffs (ℓ := ℓ) (e := e) (k := k) hα hZc n
  have hcA : ∀ n, (Acoef d ℓ e α n).im = 0 := fun n => Complex.conj_eq_iff_im.mp (hr n).1
  have hcB : ∀ n, (Bcoef d ℓ e α n).im = 0 := fun n => Complex.conj_eq_iff_im.mp (hr n).2.1
  have hDr : ∀ n, conj (Dcoef d ℓ e k Z α n) = Dcoef d ℓ e k Z α n := fun n => (hr n).2.2.1
  have hIr : ∀ n, conj (Dinv d ℓ e k Z α n) = Dinv d ℓ e k Z α n := fun n => (hr n).2.2.2
  have hρA : ∀ m : ℝ, 0 < m → (rho (FA k Z (Dcoef d ℓ e k Z α)) zb wb m).im = 0 :=
    fun m hm => rho_im_zero (FA_conj hZc hDr) _ _ _ hm
  have hρB : ∀ m : ℝ, 0 < m → (rho (FB k Z (Dinv d ℓ e k Z α)) zb wb m).im = 0 :=
    fun m hm => rho_im_zero (FB_conj hZc hIr) _ _ _ hm
  set S := Sop (Acoef d ℓ e α) (FA k Z (Dcoef d ℓ e k Z α)) zb wb (fun y => (f y : ℂ))
  have hSre : ∀ y : ℝ, 0 < y → S y = ((S y).re : ℂ) := by
    intro y hy
    obtain ⟨t1', -⟩ := SBSA_tendsto hA hzw hzw' hz hw hB hzw hzw' hz hw hAB' hf hf' hγ0 hγ
      (by simp only [zb, boxL]; linarith) hy
    have him := im_of_tendsto t1' (eventually_ge_atTop 0 |>.mono fun T hT => by
      rw [strunc_real hcA hρA f hT]; exact ofReal_im _)
    exact Complex.ext (by simp) (by rw [ofReal_im]; exact him)
  refine ⟨?_, ?_⟩
  · have e1 : ∀ᶠ T in atTop, ((StruncR (cRe (Acoef d ℓ e α))
        (ρRe (FA k Z (Dcoef d ℓ e k Z α)) zb wb) f x T : ℝ) : ℂ) =
        Strunc (Acoef d ℓ e α) (FA k Z (Dcoef d ℓ e k Z α)) zb wb (fun y => (f y : ℂ)) x T :=
      (eventually_ge_atTop 0).mono fun T hT => (strunc_real hcA hρA f hT).symm
    have t1'' := t1.congr' (EventuallyEq.symm e1)
    exact (Complex.continuous_re.tendsto _).comp t1'' |>.congr fun T => by simp
  · have e2 : ∀ᶠ T in atTop, ((StruncR (cRe (Bcoef d ℓ e α))
        (ρRe (FB k Z (Dinv d ℓ e k Z α)) zb wb) (fun y => (S y).re) x T : ℝ) : ℂ) =
        Strunc (Bcoef d ℓ e α) (FB k Z (Dinv d ℓ e k Z α)) zb wb S x T := by
      refine (eventually_ge_atTop 0).mono fun T hT => ?_
      rw [← strunc_real hcB hρB (fun y => (S y).re) hT]
      unfold Strunc
      congr 1
      · refine sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have : (0 : ℝ) < n * x := mul_pos (by exact_mod_cast hn1) hx
        dsimp only
        rw [← hSre _ this]
      · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun m hm => ?_)
        rw [uIoc_of_le hT] at hm
        dsimp only
        rw [← hSre _ (mul_pos hm.1 hx)]
    have t2'' := t2.congr' (EventuallyEq.symm e2)
    exact (Complex.continuous_re.tendsto _).comp t2'' |>.congr fun T => by simp

end Selberg.NearOne
