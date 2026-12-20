module

public import SelbergOrthogonality.Positive.R0
public import SelbergOrthogonality.Positive.StripSplit
public import SelbergOrthogonality.Positive.FEPhi
public import SelbergOrthogonality.Positive.FTest
public import SelbergOrthogonality.Positive.Band

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Selberg.Positive

def PhiD (d : ℕ) (x : ℝ) : ℝ := ((x : ℂ)⁻¹ * PhiK d 1 x).re

theorem Phi_hasDerivAt {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Phi d) (PhiD d x) x := by
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (PhiK_hasDerivAt hd 0 hx)
  have e : ∀ y, Phi d y = (Complex.reCLM ∘ PhiK d 0) y := fun y => by
    simp [Phi, PhiK_zero]
  exact (h2.congr_deriv (by simp [PhiD])).congr_of_eventuallyEq (Eventually.of_forall e)

theorem PhiD_continuousOn {d : ℕ} (hd : 3 ≤ d) : ContinuousOn (PhiD d) (Ioi 0) :=
  Complex.continuous_re.comp_continuousOn
    ((Complex.continuous_ofReal.continuousOn.inv₀ fun _ hx =>
      Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne').mul (PhiK_continuousOn hd 1))

theorem PhiK_contDiffOn {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    ∀ k : ℕ, ContDiffOn ℝ n (PhiK d k) (Ioi 0) := by
  induction n with
  | zero => exact fun k => contDiffOn_zero.mpr (PhiK_continuousOn hd k)
  | succ n ih =>
    intro k
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (PhiK_hasDerivAt hd k hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hinv : ContDiffOn ℝ n (fun x : ℝ => ((x : ℂ))⁻¹) (Ioi 0) :=
      Complex.ofRealCLM.contDiff.contDiffOn.inv fun x hx =>
        Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
    exact (hinv.mul (ih (k + 1))).congr fun x hx => (PhiK_hasDerivAt hd k hx).deriv

theorem Phi_contDiffOn {d : ℕ} (hd : 3 ≤ d) : ContDiffOn ℝ 2 (Phi d) (Ioi 0) :=
  (Complex.reCLM.contDiff.comp_contDiffOn (PhiK_contDiffOn hd 2 0)).congr fun x _ => by
    simp [Phi, PhiK_zero]

theorem Phi_both {d : ℕ} (hd : 3 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → |Phi d x| + |x * PhiD d x| ≤ C * x ^ (-σ) := by
  obtain ⟨C1, hC1, h1⟩ := Phi_bound hd hσ hσ'
  obtain ⟨C2, hC2, h2⟩ := PhiK_bound hd 1 hσ hσ'
  refine ⟨C1 + C2, by positivity, fun x hx => ?_⟩
  have e : x * PhiD d x = (PhiK d 1 x).re := by
    rw [PhiD, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hx.ne',
      one_mul]
  rw [e]
  have h3 := (Complex.abs_re_le_norm (PhiK d 1 x)).trans (h2 x hx)
  have h4 := h1 x hx
  linarith

theorem r0data_phi {d : ℕ} (hd : 3 ≤ d) {c : ℕ → ℝ} {ρ : ℝ → ℝ} {σ₀ β ε K : ℝ}
    (hσ0 : 0 < σ₀) (hσ1 : σ₀ < 1) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hβ0 : 0 ≤ β)
    (hβσ : β + σ₀ < 1) (hK : 0 ≤ K) (hc0 : c 0 = 0) (hcb : ∀ n : ℕ, |c n| ≤ K * (n : ℝ) ^ ε)
    (hρc : ContinuousOn ρ (Ioi 0)) (hρb : ∀ x : ℝ, 0 < x → |ρ x| ≤ K * (x ^ (-β) + x ^ ε)) :
    ∃ CΦ, R0Data c ρ (Phi d) (PhiD d) σ₀ (σ₀ / 2) (3 / 2) β ε K CΦ := by
  obtain ⟨C1, hC1, h1⟩ := Phi_both hd (σ := σ₀ / 2) (by linarith) (by linarith)
  obtain ⟨C2, hC2, h2⟩ := Phi_both hd (σ := 3 / 2) (by norm_num) le_rfl
  refine ⟨C1 + C2, ⟨hσ0, hσ1, by linarith, by linarith, by linarith, hε0, hβ0, hβσ, hK,
    by positivity, hc0, hcb, hρc, hρb, fun x hx => Phi_hasDerivAt hd hx, PhiD_continuousOn hd,
    fun x hx => (h1 x hx).trans ?_, fun x hx => (h2 x hx).trans ?_, Phi_contDiffOn hd⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem V_hasMellin {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun y => ((∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) : ℝ) : ℂ)) s
      ((Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * bandMain d Q τ s) := by
  have hm := mainterm_mellin (GR_mtg hd) hτ0 (ς := 1) (Φ := Phi d)
    (fun s hs => Phi_hasMellin_all hd hs) hs0 hs1
  have key : ∀ y : ℝ, 0 < y → ∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) =
      Q ^ (-τ) * Q * ∫ x in Ioi 0, mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 x *
        Phi d (x * y) := by
    intro y hy
    have h := integral_comp_mul_left_Ioi (fun u =>
      mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 u * Phi d (u * y)) 0 (inv_pos.mpr hQ)
    rw [mul_zero, inv_inv, smul_eq_mul] at h
    have e2 : ∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) = Q ^ (-τ) * ∫ x in Ioi 0,
        mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 (Q⁻¹ * x) * Phi d (Q⁻¹ * x * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [Vfun]
      rw [show x / Q = Q⁻¹ * x by ring, show x * y / Q = Q⁻¹ * x * y by ring]
      ring
    rw [e2, h]
    ring
  have hc := hasMellin_smul' hm ((Q ^ (-τ) * Q : ℝ) : ℂ)
  have hv : ((Q ^ (-τ) * Q : ℝ) : ℂ) •
      mainH ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ (fun _ => 1) (signB 1) s =
        (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * bandMain d Q τ s := by
    rw [bandMain_complete d hQ τ hs0, smul_eq_mul, ← Complex.ofReal_cpow hQ.le,
      show (1 : ℝ) - τ = -τ + 1 by ring, Real.rpow_add hQ, Real.rpow_one]
  have heq : EqOn (fun y => ((Q ^ (-τ) * Q : ℝ) : ℂ) • ((∫ x in Ioi 0,
      mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 x * Phi d (x * y) : ℝ) : ℂ))
      (fun y => ((∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) : ℝ) : ℂ)) (Ioi 0) := by
    intro y hy
    simp only [smul_eq_mul]
    rw [key y hy]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := mellin_congr' (s := s) heq
  exact ⟨h1.1 hc.1, h2.symm.trans (hc.2.trans hv)⟩

theorem theta_strip {a : Coeff} (ha : Ramanujan a) {d k : ℕ} (hd : 3 ≤ d) (hk : k < d) {Q : ℝ}
    (hQ : 0 < Q) {c : ℕ → ℝ}
    (hsym : ∀ y > 0, twistTheta a (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (twistTheta a (Phi d) Q y⁻¹ -
        ((y * ∑ j ∈ Finset.range k, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ)))
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ k * LSeries a s) {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < 1) :
    HasMellin (fun y => twistTheta a (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ)) s
      ((Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * value k g s) := by
  have hloc : ∀ x₀ > 0, ∃ C, 0 ≤ C ∧ ∀ x ≥ x₀,
      ‖Phi d x‖ ≤ C * Real.exp (-(π / 2) * x ^ ((d : ℝ) / 2)⁻¹) := by
    intro x₀ hx₀
    obtain ⟨C, hC, h⟩ := Phi_decay hd
    refine ⟨C * x₀ ^ (-(1 / 2 : ℝ)), by positivity, fun x hx =>
      (h x (lt_of_lt_of_le hx₀ hx)).trans ?_⟩
    have := Real.rpow_le_rpow_of_nonpos hx₀ hx (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    gcongr
  have hκ : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  obtain ⟨hcont, hdec, _⟩ := theta_data_loc ha (Phi_continuousOn hd) hQ hκ
    (by positivity : (0 : ℝ) < π / 2) hloc
  have hsplit := strip_split hκ hcont hdec c hsym hs0 hs1
  set M := mellin ((Ioi 1).indicator (twistTheta a (Phi d) Q)) with hM
  have hMd : Differentiable ℂ M := ind_diff hκ hcont hdec measurableSet_Ioi Ioi_subset_Ici_self
  have hQ0 : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hp (n : ℕ) : Differentiable ℂ fun s : ℂ => (s - 1) ^ n :=
    (differentiable_id.sub_const 1).pow n
  have hGi : Differentiable ℂ fun s => (Complex.Gammaℝ s)⁻¹ := Complex.differentiable_Gammaℝ_inv
  have hQd : Differentiable ℂ fun s : ℂ => (Q : ℂ) ^ (-s) :=
    differentiable_id.neg.const_cpow (.inl hQ0)
  have hM1 : Differentiable ℂ fun s => M (1 - s) :=
    hMd.comp ((differentiable_const 1).sub differentiable_id)
  have hent : Differentiable ℂ (poleG d k Q M c) :=
    hQd.mul ((((hp k).mul (hMd.add hM1)).mul (hGi.pow d)).add
      (Differentiable.fun_sum fun j _ => (differentiable_const _).mul
        ((((differentiable_const _).mul (hp _)).mul (hGi.pow d)).sub
          (((hp k).mul (differentiable_id.pow _)).mul (gInv_diff.pow d)))))
  have hP : ∀ z : ℂ, 1 < z.re → poleG d k Q M c z = (z - 1) ^ k * LSeries a z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; linarith
    have hK : (Q : ℂ) ^ z * Complex.Gammaℝ z ^ d ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hQ0))
        (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)))
    have hser : HasSum (fun n => LSeries.term a z n * ((Q : ℂ) ^ z * Complex.Gammaℝ z ^ d))
        (M z + M (1 - z) + poleR c k z) := by
      rw [hM, ← split_eq hκ hcont hdec c hsym hz]
      exact theta_hasSum_mellin ha (fun _ hx => Phi_nonneg hd hx) hQ hz
        (Phi_hasMellin_all hd (by linarith))
    have hL : LSeries a z = (M z + M (1 - z) + poleR c k z) /
        ((Q : ℂ) ^ z * Complex.Gammaℝ z ^ d) := by
      rw [eq_div_iff hK, LSeries, ← hser.tsum_eq, tsum_mul_right]
    rw [poleG_eq hk Q M c hz0 hz1, hL, Complex.cpow_neg, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  have hgP : g = poleG d k Q M c := entire_identity hg hent (z := 2) (by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    rw [hgs z hz, hP z hz])
  have hs0' : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; exact lt_irrefl _ hs0
  have hs1' : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; exact lt_irrefl _ hs1
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hQs : (Q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hQ0)
  have hval : (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * value k g s =
      M s + M (1 - s) + poleR c k s := by
    rw [value, hgP, poleG_eq hk Q M c hs0' hs1',
      mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hs1')), Complex.cpow_neg, inv_pow]
    field_simp
  rw [hval]
  exact hsplit

theorem muInt_theta {a : Coeff} (hre : RealCoeff a) {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / (2 * d)) {ϱ : ℝ → ℝ}
    (hϱi : ∀ y > 0, IntegrableOn (fun x => ϱ x * Phi d (x * y / Q)) (Ioi 0)) {k : ℕ}
    {c : ℕ → ℝ} (hϱ : ∀ y > 0, ∫ x in Ioi 0, ϱ x * Phi d (x * y / Q) =
      y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j) {y : ℝ} (hy : 0 < y) :
    ((muInt (fun n => (a n).re) (fun x => ϱ x + Vfun d Q τ x) (fun x => Phi d (x * y / Q)) :
      ℝ) : ℂ) = (twistTheta a (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ)) -
      ((∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) : ℝ) : ℂ) := by
  have hV : IntegrableOn (fun x => Vfun d Q τ x * Phi d (x * y / Q)) (Ioi 0) := by
    refine (Vfun_Psi_int hd hQ hτ0 hτ hy).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Psi]
    rw [mul_div_assoc]
  have hsplit : ∫ x in Ioi 0, (ϱ x + Vfun d Q τ x) * Phi d (x * y / Q) =
      (∫ x in Ioi 0, ϱ x * Phi d (x * y / Q)) +
        ∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) := by
    rw [← integral_add (hϱi y hy) hV]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => add_mul _ _ _
  have htw : ((∑' n : ℕ, (a n).re * Phi d (n * y / Q) : ℝ) : ℂ) = twistTheta a (Phi d) Q y := by
    rw [Complex.ofReal_tsum, twistTheta]
    congr 1
    funext n
    rw [Complex.ofReal_mul]
    congr 1
    exact Complex.ext (by simp) (by simp [hre n])
  simp only [muInt]
  rw [hsplit, hϱ y hy, Complex.ofReal_sub, Complex.ofReal_add, htw]
  ring

theorem H3 {a : Coeff} (ha : Ramanujan a) (hre : RealCoeff a) {d k : ℕ} (hd : 3 ≤ d) (hk : k < d)
    {Q : ℝ} (hQ : 0 < Q) {c : ℕ → ℝ}
    (hsym : ∀ y > 0, twistTheta a (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (twistTheta a (Phi d) Q y⁻¹ -
        ((y * ∑ j ∈ Finset.range k, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ)))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / (2 * d)) {ϱ : ℝ → ℝ}
    (hϱi : ∀ y > 0, IntegrableOn (fun x => ϱ x * Phi d (x * y / Q)) (Ioi 0))
    (hϱ : ∀ y > 0, ∫ x in Ioi 0, ϱ x * Phi d (x * y / Q) =
      y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ k * LSeries a s) {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < 1) :
    mellin (fun y => ((muInt (fun n => (a n).re) (fun x => ϱ x + Vfun d Q τ x)
      (fun x => Phi d (x * y / Q)) : ℝ) : ℂ)) s =
        (Q : ℂ) ^ s * mellin (fun x => (Phi d x : ℂ)) s * (value k g s - bandMain d Q τ s) := by
  have h := hasMellin_sub' (theta_strip ha hd hk hQ hsym hg hgs hs0 hs1)
    (V_hasMellin hd hQ hτ0 hs0 hs1)
  have hP := (Phi_hasMellin_all hd hs0).2
  calc _ = mellin (fun y => (twistTheta a (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ)) -
        ((∫ x in Ioi 0, Vfun d Q τ x * Phi d (x * y / Q) : ℝ) : ℂ)) s :=
        (mellin_congr' fun y hy => muInt_theta hre hd hQ hτ0 hτ hϱi hϱ hy).2
    _ = (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * value k g s -
        (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * bandMain d Q τ s := h.2
    _ = _ := by rw [hP, GR]; ring

end Selberg.Positive
