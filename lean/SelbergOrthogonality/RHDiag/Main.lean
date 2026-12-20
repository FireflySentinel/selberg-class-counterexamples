module

public import SelbergOrthogonality.RHDiag.Cover
public import SelbergOrthogonality.DensityUpper.Main

@[expose] public section

noncomputable section

open Finset Filter

namespace Selberg

theorem norm_corr_self_le (a : Coeff) (x : ℝ) :
    ‖corr a a x‖ ≤ ∑ p ∈ primesTo x, ‖a p‖ ^ 2 / p := by
  unfold corr
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => ?_))
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast, sq]

theorem rhdiag_of_zeroCount {a : Coeff} (ha : SelbergClass a) {A : Archimedean} {mp : ℕ}
    {g : ℂ → ℂ} (hg : Continuation a A mp g)
    (hz : ∃ T₀ : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → T₀ < s.im → g s ≠ 0)
    (hden : ∃ C₁ : ℝ, ∀ᶠ T : ℝ in atTop, zeroCount g 1 T ≤ C₁ * T ^ (1 / 2 : ℝ)) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖corr a a x‖ ≤ C * loglog x := by
  obtain ⟨θ, C, b, h⟩ := ha.eulerData
  obtain ⟨C₁, hC₁⟩ := hden
  obtain ⟨K, hK⟩ := h.block_bound hg hz (h.zeroCover hg hC₁)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hK
  obtain ⟨C', hC'⟩ := sum_primesTo_le_of_block (f := fun p => ‖a p‖ ^ 2 / p)
    (fun p => by positivity) (le_max_right L₀ 1) (le_max_right K 0)
    (fun L hL => (hL₀ L (le_trans (le_max_left _ _) hL)).trans (le_max_left _ _))
  exact ⟨C', hC'.mono fun x hx => (norm_corr_self_le a x).trans hx⟩

theorem rhDiag_of_densityUpper (hD : DensityUpperTheorem) : RHDiagTheorem := by
  intro a ha A m g hg hz
  refine rhdiag_of_zeroCount ha hg hz ?_
  obtain ⟨C₁, hC₁⟩ := hD a ha A.degree ⟨A, m, g, hg, rfl⟩ A m g hg 1 (by norm_num) le_rfl (1 / 2)
    (by norm_num)
  refine ⟨C₁, hC₁.mono fun T hT => ?_⟩
  have e : min 1 (max 3 A.degree * (1 - 1)) + 1 / 2 = (1 / 2 : ℝ) := by norm_num
  rwa [e] at hT

theorem rhDiag_proved : RHDiagTheorem := rhDiag_of_densityUpper densityUpper_proved

end Selberg
