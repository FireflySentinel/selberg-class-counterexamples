module

public import SelbergOrthogonality.Radial.Strip.MellinBound
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial
theorem integrable_tsum' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Countable ι] {F : ι → α → E}
    (hF : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hl : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i => by
    rw [ofReal_integral_norm_eq_lintegral_enorm (hF i)]
  have hfin : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    simp_rw [hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hm : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i => (hF i).1.enorm
  have hfin' : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by rwa [lintegral_tsum hm]
  have hae : ∀ᵐ a ∂μ, Summable fun i => F i a := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin'] with a ha
    exact (tsum_enorm_ne_top_iff_summable_norm.mp ha.ne).of_norm
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ι))
      (f := fun (S : Finset ι) a => ∑ i ∈ S, F i a)
      (fun S => Finset.aestronglyMeasurable_fun_sum S fun i _ => (hF i).1) ?_
    filter_upwards [hae] with a ha
    exact ha.hasSum
  · unfold HasFiniteIntegral
    calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
          lintegral_mono fun a => enorm_tsum_le_tsum_enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hfin'

theorem mellin_tsum {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {z : ℂ}
    (hc : ∀ i, MellinConvergent (F i) z)
    (hs : Summable fun i => ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (z - 1) • F i y‖) :
    MellinConvergent (fun y => ∑' i, F i y) z ∧
      HasSum (fun i => mellin (F i) z) (mellin (fun y => ∑' i, F i y) z) := by
  have e : ∀ y : ℝ, (y : ℂ) ^ (z - 1) • ∑' i, F i y = ∑' i, (y : ℂ) ^ (z - 1) • F i y :=
    fun y => by simp only [smul_eq_mul]; rw [tsum_mul_left]
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent
    simp_rw [e]
    exact integrable_tsum' hc hs
  · unfold mellin
    simp_rw [e]
    exact hasSum_integral_of_summable_integral_norm hc hs

namespace Scheme

variable {d Q : ℝ} {k : ℕ} {ι : Type*} {σ : Scheme d Q k ι}

theorem thcell_hasSum [Countable ι] (hd : 0 < d) (hQ : 0 < Q) {g : ℝ → ℝ} {e : ℕ → ℝ} {z : ℝ}
    (hgz : IntegrableOn (fun s => exp (-π * z * s^2) * g s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (he0 : e 0 = 0)
    (hA : Summable fun n => (e n - σ.Dr g e n) * exp (-π * z * rad d Q n ^ 2)) :
    HasSum (fun i => thcell d Q k (σ.cell i) g e z)
      (thetaD d g z + thetaA d Q (fun n => e n - σ.Dr g e n) z) := by
  have hAi : HasSum (fun i => thetaD d ((rI d Q (σ.cell i)).indicator g) z) (thetaD d g z) := by
    have := hasSum_integral_iUnion (fun i => rI_meas) (σ.rI_disj hd hQ)
      (by rw [σ.rI_union hd hQ]; exact hgz)
    rw [σ.rI_union hd hQ] at this
    exact this.congr_fun fun i => indicator_theta hQ (σ.good i).a_nonneg g _
  have hBi := σ.regroup hA (by rw [he0, Dr_zero, sub_zero, zero_mul])
  refine (hAi.add hBi).congr_fun fun i => ?_
  rw [indicator_theta hQ (σ.good i).a_nonneg, ← σ.atom_part i]
  unfold thcell
  ring

end Scheme
end Selberg.Radial
