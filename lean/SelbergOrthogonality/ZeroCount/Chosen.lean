module

public import SelbergOrthogonality.ZeroCount.ChosenHeights
public import SelbergOrthogonality.ZeroCount.ChosenHLip
public import SelbergOrthogonality.ZeroCount.Combined
public import SelbergOrthogonality.ZeroCount.ChosenScale
public import SelbergOrthogonality.ZeroCount.Profile

@[expose] public section

noncomputable section

open Complex Finset Filter Topology
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem ball_strip {σ₀ y r : ℝ} (h0 : 0 < σ₀ - 2 * r) (h1 : σ₀ + 2 * r < 1) :
    Metric.closedBall ((σ₀ : ℂ) + (y : ℂ) * I) (2 * r) ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  intro s hs
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have h := (Complex.abs_re_le_norm _).trans hs
  rw [abs_le] at h
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem heights_two (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) (hd : 3 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hη : 0 < η)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hm : mQ b Q Cls K lv ≤ 1 / 16) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ g : Fin 2, ∃ M : ℕ → ℝ,
      (∀ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g, ∀ z : ℂ, ‖z‖ ≤ r →
        ‖Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I + z) -
          Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I)‖ ≤ M u * ‖z‖) ∧
      ∑ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g, M u ^ 2 ≤ C * (uCount k (jSel γ k) : ℝ) := by
  obtain ⟨r, hr, hr2, hev⟩ := H_ev hspec hlv hQ hd hγ0 hγ1
  have hd0 : 0 < d := by linarith
  have hγd : γ / d < 1 / 3 := by rw [div_lt_iff₀ hd0]; linarith
  have hγ2 : γ / (2 * d) = γ / d / 2 := by field_simp
  refine ⟨r, hr, 1 / r ^ 2, ?_⟩
  filter_upwards [hev (1 / 16) (by norm_num)] with k hk g
  have hm0 := mQ_nonneg hspec hQ
  have hB : (mQ b Q Cls K lv + 1 / 16) ^ 2 ≤ 1 := by nlinarith
  obtain ⟨M, hM1, hM2⟩ := lip_of_circle (S := isoSet X.ys X.k₀ k (jSel γ k) g)
    (p := fun u => ((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I)
    (H := Hf d Q X) (U := {s : ℂ | 0 < s.re ∧ s.re < 1}) hr
    (H_diffOn hspec hd hQ hcW hϑ0 hϑ1 hη)
    (fun u _ => ball_strip (by linarith) (by linarith)) (fun w hw => hk g w hw)
  refine ⟨M, hM1, hM2.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hU : (0 : ℝ) ≤ uCount k (jSel γ k) := Nat.cast_nonneg _
  calc (mQ b Q Cls K lv + 1 / 16) ^ 2 * (uCount k (jSel γ k) : ℝ)
      ≤ 1 * (uCount k (jSel γ k) : ℝ) := mul_le_mul_of_nonneg_right hB hU
    _ = 1 / r ^ 2 * (uCount k (jSel γ k) : ℝ) * r ^ 2 := by field_simp

theorem heights_of (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) (hd : 3 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hη : 0 < η)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hm : mQ b Q Cls K lv ≤ 1 / 16) : HHeights d Q X γ :=
  ⟨heights_one hspec hlv hQ hd hγ0 hγ1 hm,
    heights_two hspec hlv hQ hd hcW hϑ0 hϑ1 hη hγ0 hγ1 hm⟩

theorem chosen_theorem : ∀ c ϑ : ℝ, 0 < c → 0 < ϑ → ϑ < 1 → ∀ d : ℝ, 3 < d → ∀ b : ℝ,
    max (1 / d) (1 / (2 * (d - 2))) < b → b < 1 / 2 →
    ∀ (κ η C₂ Cls : ℝ) (K : ℝ → ℝ) (lv : JointLevels), 0 < κ → 0 < η → LevelProps d b lv →
    ∃ Q₁ : ℝ, ∀ Q : ℝ, Q₁ ≤ Q → ∀ X : JointData lv.L, JointSpec d b c ϑ Q κ η C₂ Cls K lv X →
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop,
        T ^ (γ - δ) ≤ ((simpleNear X.g (1 - γ / d) δ T).ncard : ℝ) := by
  intro c ϑ hc hϑ hϑ1 d hd b hb1 hb2 κ η C₂ Cls K lv _ hη hlv
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hb1.le)
  obtain ⟨Q₁, hQ₁⟩ := mQ_small (Cls := Cls) (K := K) (lv := lv) hb0
  refine ⟨max Q₁ 1, fun Q hQ X hspec => ?_⟩
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hQ)
  have hm := hQ₁ Q ((le_max_left _ _).trans hQ)
  obtain ⟨hg, hgs, -⟩ := hspec.lfun
  refine chosen_of_scales hg ⟨2, ne_zero_of_right hspec.selberg.1 hg hgs (by norm_num)⟩ ?_
  intro γ hγ0 hγ1
  exact chosen_rouche hspec hd hQ0 hc hϑ hϑ1 hη hγ0 hγ1
    (heights_of hspec hlv hQ0 hd hc hϑ hϑ1 hη hγ0 hγ1 hm)

end Selberg.ZeroCount

namespace Selberg

theorem combined_with_extra : CombinedTheorem fun _ => True :=
  ZeroCount.combined_of_chosen ZeroCount.chosen_theorem

end Selberg
