module

public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergOrthogonality.RadialEuler.CostBlock

@[expose] public section

noncomputable section

open Complex

namespace Selberg.RadialEuler

theorem zPacket_re_ge {d : ℤ → ℝ} {e : ℝ} (he : -1 ≤ e) (hd0 : ∀ j, 0 ≤ d j)
    (hd : Summable fun j : ℤ => |d j| * (1 + |(j : ℝ)|) ^ e) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2)
    {j : ℤ} {s : ℂ} (hs : s ∈ kBox b j) : d j / 2 ≤ (zPacket d s).re := by
  obtain ⟨h0, h1, hv⟩ := hs
  have hs0 : -2 / 5 ≤ s.re := by linarith
  have hs1 : s.re ≤ 7 / 5 := by linarith
  have hsum := pk_summable_pY he hd hs0 hs1
  have hre : Summable fun k : ℤ => ((d k : ℂ) * pY k s).re := Complex.reCLM.summable hsum
  have hnn : ∀ k, 0 ≤ ((d k : ℂ) * pY k s).re := fun k => by
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (hd0 k) (pY_re_pos k hs0 hs1).le
  unfold zPacket
  rw [Complex.re_tsum hsum]
  calc d j / 2 ≤ ((d j : ℂ) * pY j s).re := by
        rw [Complex.re_ofReal_mul]
        have := pY_re_gt_half hb0 (j : ℝ) h0 h1 hv
        nlinarith [hd0 j]
    _ ≤ ∑' k, ((d k : ℂ) * pY k s).re := hre.le_tsum j fun k _ => hnn k

theorem ratio_re_pos {Z₀ Z e₁ e₂ : ℂ} {dj : ℝ} (hdj : 0 ≤ dj) (hZ₀ : 0 ≤ Z₀.re)
    (hZ : dj / 2 ≤ Z.re) (he₁ : ‖e₁‖ ≤ (1 + dj) / 16) (he₂ : ‖e₂‖ ≤ (1 + dj) / 16) :
    0 < (1 + Z₀ + Z + e₁ + e₂).re := by
  have h1 : -‖e₁‖ ≤ e₁.re := by
    have := Complex.abs_re_le_norm e₁; linarith [neg_abs_le e₁.re]
  have h2 : -‖e₂‖ ≤ e₂.re := by
    have := Complex.abs_re_le_norm e₂; linarith [neg_abs_le e₂.re]
  simp only [Complex.add_re, Complex.one_re]
  linarith

end Selberg.RadialEuler
