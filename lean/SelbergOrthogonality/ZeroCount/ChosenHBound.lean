module

public import SelbergDefinitions.ZeroCount.ChosenHBound
public import SelbergOrthogonality.ZeroCount.ChosenEInt
public import SelbergOrthogonality.ZeroCount.ChosenTailX
public import SelbergOrthogonality.ZeroCount.ChosenLS

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

def CLc (Cls : ℝ) : ℝ := max Cls (1 + 12 * Real.pi)

theorem CLc_nonneg (Cls : ℝ) : 0 ≤ CLc Cls :=
  le_trans (by have := Real.pi_pos; linarith) (le_max_right _ _)

def tlB (lv : JointLevels) (Q b Kσ R : ℝ) : ℝ :=
  lv.L * (|Kσ| * Q ^ (-(b / 4)) * (3 * R) ^ (-(thTail lv / 2)) * (1 - qTail lv)⁻¹)

theorem ite_split (c : Prop) [Decidable c] (A b1 b2 : ℝ) :
    (if c then A * b1 + b2 else 0) = A * (if c then b1 else 0) + (if c then b2 else 0) := by
  split_ifs <;> ring

theorem sum_ite_split {L : ℕ} (Ic : ℕ) (cond : ℕ → Fin L → Prop) [∀ i l, Decidable (cond i l)]
    (A : ℝ) (f g : ℕ → Fin L → ℝ) :
    ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then A * f i l + g i l else 0) =
      A * ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then f i l else 0) +
        ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then g i l else 0) := by
  simp_rw [ite_split, Finset.sum_add_distrib, Finset.mul_sum]

structure IsoFacts (S : Finset ℕ) (t : ℕ → ℝ) (CL U lR : ℝ) : Prop where
  sep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u'
  sum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ 1
  ls : ∀ i : ℕ, ∀ c : ℕ → ℂ, ∑ u ∈ S,
      ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
    CL * (U + 2 ^ i * lR) * ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2

theorem isoFacts_of (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) {k j : ℕ} {g : Fin 2}
    (hk : X.k₀ ≤ k) (hj1 : 1 ≤ j) (hj2 : j < mScale k) (hL : 8 ≤ Real.log (scaleR k)) :
    IsoFacts (isoSet X.ys X.k₀ k j g) (X.ys k j g) (CLc Cls) (uCount k j)
      (Real.log (scaleR k)) := by
  have hys : ∀ u, Chosen X.k₀ k j u → X.ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g) :=
    fun u hu => hspec.heights_mem k j u g hu
  refine ⟨?_, isoSet_sum hys hk hj1 hj2 hL, fun i c =>
    ls_all hys (fun i hi c => hspec.heights_ls k j g hk hj1 hj2 i hi c) hk hj1 hj2 hL i c⟩
  intro u hu u' hu' hne heq
  have h1 := isoSet_sep hk hj1 hj2 u hu u' hu' hne
  rw [heq, sub_self, abs_zero] at h1
  have : 0 < Real.log (scaleR k) ^ 2 := by nlinarith
  linarith

theorem isoFacts_neg {S : Finset ℕ} {t : ℕ → ℝ} {CL U lR : ℝ} (hF : IsoFacts S t CL U lR) :
    IsoFacts S (fun u => -t u) CL U lR := by
  refine ⟨fun u hu u' hu' hne heq => hF.sep u hu u' hu' hne (by linarith), fun u hu => ?_,
    fun i => ls_neg (hF.ls i)⟩
  have := hF.sum u hu
  refine le_of_eq_of_le (Finset.sum_congr rfl fun u' _ => ?_) this
  rw [show -t u - -t u' = -(t u - t u') by ring, abs_neg]

theorem isoSet_range (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) {k j : ℕ} {g : Fin 2}
    (hk : X.k₀ ≤ k) (hj1 : 1 ≤ j) (hj2 : j < mScale k) :
    ∀ u ∈ isoSet X.ys X.k₀ k j g,
      6 / 5 * scaleR k ≤ X.ys k j g u ∧ X.ys k j g u ≤ 9 / 5 * scaleR k := by
  intro u hu
  rw [mem_isoSet] at hu
  have h := hspec.heights_mem k j u g ⟨hk, hj1, hj2, hu.1⟩
  have hR := scaleR_pos k
  unfold groupLow groupHigh at h
  split_ifs at h <;> constructor <;> linarith [h.1, h.2]

theorem Hf_sub_one {L : ℕ} (X : JointData L) (Ic : ℕ) (cut : Fin L → ℝ) (s : ℂ) :
    Hf d Q X s - 1 =
      (ePoly X.i₀ X.a₀ s + eInt X.i₀ X.v₀ s + bms X.i₀ Ic cut X.ba X.bv s +
          (bsum X.i₀ X.ba X.bv s - bms X.i₀ Ic cut X.ba X.bv s)) +
        xFac d Q s * ((1 + eZero X.i₀ X.a₀ X.v₀ (1 - s)) + bms X.i₀ Ic cut X.ba X.bv (1 - s) +
          (bsum X.i₀ X.ba X.bv (1 - s) - bms X.i₀ Ic cut X.ba X.bv (1 - s))) := by
  unfold Hf
  rw [eFull_eq, eFull_eq, eZero_eq]
  ring

theorem rms_bms_split (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q)
    {S : Finset ℕ} {t : ℕ → ℝ} {CL U lR : ℝ} (hCL : 0 ≤ CL) (hU : 0 ≤ U) (hlR : 0 ≤ lR)
    (hF : IsoFacts S t CL U lR) {q : ℕ → ℂ} {x h : ℝ}
    (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 0 ≤ x) {R : ℝ}
    (Ic : ℕ) {B1 B2 : ℝ} (hB1 : ∑ i ∈ range Ic, ∑ l : Fin lv.L,
        (if X.i₀ ≤ i ∧ (2 : ℝ) ^ i ≤ cutL lv R l then bnd1 (lv.rho l) x i else 0) ≤ B1)
    (hB2 : ∑ i ∈ range Ic, ∑ l : Fin lv.L,
        (if X.i₀ ≤ i ∧ (2 : ℝ) ^ i ≤ cutL lv R l then bnd2 CL lR (lv.rho l) x i else 0) ≤ B2) :
    rms S (fun u => bms X.i₀ Ic (cutL lv R) X.ba X.bv (q u)) ≤
      K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) * (Real.sqrt (CL * U) * B1 + B2) := by
  have hK := kZero_nonneg hspec hQ
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  refine (rms_bms hspec hQ hCL hU hlR hF.ls hF.sep hF.sum hq hx0 Ic (cutL lv R)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_ite_split]
  exact add_le_add (mul_le_mul_of_nonneg_left hB1 (Real.sqrt_nonneg _)) hB2

end Selberg.ZeroCount
