module

public import SelbergOrthogonality.ZeroCount.ChosenHBound

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem sqrt_card_le {S : Finset ℕ} {U : ℝ} (h : (S.card : ℝ) ≤ U) :
    Real.sqrt S.card ≤ Real.sqrt U := Real.sqrt_le_sqrt h

theorem rms_direct (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {S : Finset ℕ} {t : ℕ → ℝ} {CL U lR : ℝ} (hCL : 0 ≤ CL) (hU : 0 ≤ U)
    (hlR : 0 ≤ lR) (hF : IsoFacts S t CL U lR) (hcard : (S.card : ℝ) ≤ U)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h)
    (hx : 3 / 5 ≤ x) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (hx1 : x ≤ 1 - σ₁) {R : ℝ} (hR : 1 ≤ R)
    (him : ∀ u ∈ S, 2 + |(q u).im| ≤ 3 * R) {Ic : ℕ}
    (hIc : ∀ l, ∀ i, Ic ≤ i → ¬ ((2 : ℝ) ^ i ≤ cutL lv R l)) {Edir : ℝ}
    (hEdir : ∀ l, (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - x) ≤ Edir) (hEdir0 : 0 ≤ Edir)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    rms S (fun u => ePoly X.i₀ X.a₀ (q u) + eInt X.i₀ X.v₀ (q u) +
        bms X.i₀ Ic (cutL lv R) X.ba X.bv (q u) +
        (bsum X.i₀ X.ba X.bv (q u) - bms X.i₀ Ic (cutL lv R) X.ba X.bv (q u))) ≤
      Q ^ (-(b / 8)) * (Real.sqrt (CL * U) + Real.sqrt (CL * (2 ^ X.i₀ * lR))) * (1 - qTen)⁻¹ +
        (K 0 * Q ^ (-(b / 4)) * (ε ^ (1 - x) / (1 - x)) * Real.sqrt U +
          Real.sqrt ((3 + Real.log (2 ^ X.i₀ / ε)) *
            ((K 0 * Q ^ (-(b / 4))) ^ 2 * (2 ^ X.i₀ / (2 - 2 * x))))) +
        K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) *
          (Real.sqrt (CL * U) * (lv.L * (Real.log 2 * gOne)) +
            Ic * lv.L * ((Real.sqrt (CL * lR) * Real.log (2 * cutM lv R) + 2 * Real.sqrt 2) *
              (3 * R) ^ Edir)) +
        tlB lv Q b (K σ₁) R * Real.sqrt U := by
  have hK := kZero_nonneg hspec hQ
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have hx1' : x < 1 := by linarith
  have h3R : 1 ≤ 3 * R := by linarith
  refine (rms_add_le S _ _).trans (add_le_add ((rms_add_le S _ _).trans (add_le_add
    ((rms_add_le S _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · exact rms_ePoly hspec hQ hCL hU hlR hF.ls hq hx
  · refine (rms_eInt hspec hQ hF.sep hF.sum hq (by linarith) hx1' hε hε1).trans ?_
    have : 0 ≤ K 0 * Q ^ (-(b / 4)) * (ε ^ (1 - x) / (1 - x)) := by
      have : 0 ≤ ε ^ (1 - x) := Real.rpow_nonneg hε.le _
      have : 0 < 1 - x := by linarith
      positivity
    gcongr
  · refine rms_bms_split hspec hQ hCL hU hlR hF hq (by linarith) Ic
      (sum_bnd1_le (fun l => expo_direct_one hlv hx l) Ic _)
      (sum_bnd2_le (one_le_cutM hlv h3R) (cutL_le_cutM hlv h3R)
        (fun l => cutL_rpow_le h3R l (hEdir l)) (Real.one_le_rpow h3R hEdir0) Ic _
        (fun i l hc => hc.2))
  · have htl : 0 ≤ tlB lv Q b (K σ₁) R := by
      unfold tlB
      have := (qTail_lt_one hlv)
      have : 0 < 1 - qTail lv := by linarith
      have : 0 < 3 * R := by linarith
      positivity
    refine (rms_le_of_bound htl fun u hu => ?_).trans
      (mul_le_mul_of_nonneg_left (sqrt_card_le hcard) htl)
    have hre := (hq u hu).1
    exact tail_bound hspec hlv hQ hσ₁ (by rw [hre]; linarith) (by rw [hre]; exact hx1) hR
      (him u hu) hIc

theorem rms_refl (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {S : Finset ℕ} {t : ℕ → ℝ} {CL U lR : ℝ} (hCL : 0 ≤ CL) (hU : 0 ≤ U)
    (hlR : 0 ≤ lR) (hF : IsoFacts S t CL U lR) (hcard : (S.card : ℝ) ≤ U)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h)
    (hx : 3 / 5 ≤ x) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (hx1 : x ≤ 1 - σ₁) {R : ℝ} (hR : 1 ≤ R)
    (him : ∀ u ∈ S, 2 + |(q u).im| ≤ 3 * R) {Ic : ℕ}
    (hIc : ∀ l, ∀ i, Ic ≤ i → ¬ ((2 : ℝ) ^ i ≤ cutL lv R l)) {Eref E1 : ℝ}
    (hEref : ∀ l, (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - (1 - x)) ≤ Eref)
    (hEref0 : 0 ≤ Eref)
    (hE1 : ∀ l, (1 + lv.eta0) / lv.u l * (lv.rho l / 2 - (1 - x)) ≤ E1) (hE10 : 0 ≤ E1) :
    rms S (fun u => (1 + eZero X.i₀ X.a₀ X.v₀ (1 - q u)) +
        bms X.i₀ Ic (cutL lv R) X.ba X.bv (1 - q u) +
        (bsum X.i₀ X.ba X.bv (1 - q u) - bms X.i₀ Ic (cutL lv R) X.ba X.bv (1 - q u))) ≤
      (1 + |K σ₁| * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ x) * Real.sqrt U +
        K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) *
          (Real.sqrt (CL * U) * (Ic * lv.L * (Real.log (2 * cutM lv R) * (3 * R) ^ E1)) +
            Ic * lv.L * ((Real.sqrt (CL * lR) * Real.log (2 * cutM lv R) + 2 * Real.sqrt 2) *
              (3 * R) ^ Eref)) +
        tlB lv Q b (K σ₁) R * Real.sqrt U := by
  have hK := kZero_nonneg hspec hQ
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have h3R : 1 ≤ 3 * R := by linarith
  have hF' := isoFacts_neg hF
  have hq' : ∀ u ∈ S, (1 - q u).re = 1 - x ∧ (1 - q u).im = (fun u => -t u) u + -h := by
    intro u hu
    obtain ⟨h1, h2⟩ := hq u hu
    refine ⟨by simp [h1], ?_⟩
    simp only [Complex.sub_im, Complex.one_im, h2]
    ring
  have hre : ∀ u ∈ S, σ₁ ≤ (1 - q u).re ∧ (1 - q u).re ≤ 1 - σ₁ := by
    intro u hu
    rw [(hq' u hu).1]
    constructor <;> linarith
  have him' : ∀ u ∈ S, 2 + |(1 - q u).im| ≤ 3 * R := by
    intro u hu
    have : (1 - q u).im = -(q u).im := by simp
    rw [this, abs_neg]
    exact him u hu
  refine (rms_add_le S _ _).trans (add_le_add ((rms_add_le S _ _).trans (add_le_add ?_ ?_)) ?_)
  · have hc : 0 ≤ 1 + |K σ₁| * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ x := by positivity
    refine (rms_le_of_bound hc fun u hu => ?_).trans
      (mul_le_mul_of_nonneg_left (sqrt_card_le hcard) hc)
    obtain ⟨h1, h2⟩ := hre u hu
    have he := hspec.efirst σ₁ hσ₁ (1 - q u) h1 h2
    rw [(hq' u hu).1, show 1 - (1 - x) = x by ring] at he
    calc ‖1 + eZero X.i₀ X.a₀ X.v₀ (1 - q u)‖ ≤ ‖(1 : ℂ)‖ + ‖eZero X.i₀ X.a₀ X.v₀ (1 - q u)‖ :=
          norm_add_le _ _
      _ ≤ 1 + |K σ₁| * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ x := by
          rw [norm_one]
          have : K σ₁ * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ x ≤
              |K σ₁| * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ x := by
            gcongr
            exact le_abs_self _
          linarith
  · refine rms_bms_split hspec hQ hCL hU hlR hF' hq' (by linarith) Ic
      (sum_bnd1_le' (one_le_cutM hlv h3R) (cutL_le_cutM hlv h3R)
        (fun l => cutL_rpow_le h3R l (hE1 l)) (Real.one_le_rpow h3R hE10) Ic _
        (fun i l hc => hc.2))
      (sum_bnd2_le (one_le_cutM hlv h3R) (cutL_le_cutM hlv h3R)
        (fun l => cutL_rpow_le h3R l (hEref l)) (Real.one_le_rpow h3R hEref0) Ic _
        (fun i l hc => hc.2))
  · have htl : 0 ≤ tlB lv Q b (K σ₁) R := by
      unfold tlB
      have := (qTail_lt_one hlv)
      have : 0 < 1 - qTail lv := by linarith
      have : 0 < 3 * R := by linarith
      positivity
    refine (rms_le_of_bound htl fun u hu => ?_).trans
      (mul_le_mul_of_nonneg_left (sqrt_card_le hcard) htl)
    obtain ⟨h1, h2⟩ := hre u hu
    exact tail_bound hspec hlv hQ hσ₁ h1 h2 hR (him' u hu) hIc

theorem rms_H {S : Finset ℕ} {q : ℕ → ℂ}
    {Ic : ℕ} {cut : Fin lv.L → ℝ} {XF Dr Rf : ℝ} (hXF0 : 0 ≤ XF)
    (hXF : ∀ u ∈ S, ‖xFac d Q (q u)‖ ≤ XF)
    (hD : rms S (fun u => ePoly X.i₀ X.a₀ (q u) + eInt X.i₀ X.v₀ (q u) +
        bms X.i₀ Ic cut X.ba X.bv (q u) +
        (bsum X.i₀ X.ba X.bv (q u) - bms X.i₀ Ic cut X.ba X.bv (q u))) ≤ Dr)
    (hR : rms S (fun u => (1 + eZero X.i₀ X.a₀ X.v₀ (1 - q u)) +
        bms X.i₀ Ic cut X.ba X.bv (1 - q u) +
        (bsum X.i₀ X.ba X.bv (1 - q u) - bms X.i₀ Ic cut X.ba X.bv (1 - q u))) ≤ Rf) :
    rms S (fun u => Hf d Q X (q u) - 1) ≤ Dr + XF * Rf := by
  rw [rms_congr (fun u _ => Hf_sub_one (d := d) (Q := Q) X Ic cut (q u))]
  refine (rms_add_le S _ _).trans (add_le_add hD ?_)
  exact (rms_mul_le hXF0 hXF).trans (mul_le_mul_of_nonneg_left hR hXF0)

end Selberg.ZeroCount
