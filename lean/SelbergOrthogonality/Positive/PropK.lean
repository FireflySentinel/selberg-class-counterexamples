module

public import SelbergDefinitions.Positive.PropK
public import SelbergOrthogonality.Positive.SB
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal

namespace Selberg.Positive

theorem measurable_Rop_of_aesm (d : ℕ) (Q : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) : Measurable (Rop d Q f) := by
  rw [Rop_congr d Q hf.ae_eq_mk]
  exact measurable_Rop d Q hf.stronglyMeasurable_mk.measurable

theorem gS_le_small {L σ β ε y : ℝ} (hL : 1 ≤ L) (hy : 0 < y) (hyL : y ≤ L) (hβσ : β ≤ σ)
    (hβ0 : 0 ≤ β) (hε : 0 ≤ ε) : y ^ (-σ) * gS L σ β ε y ≤ y ^ (-β) := by
  have hL0 : 0 < L := by linarith
  have hyL' : y / L ≤ 1 := by rw [div_le_one hL0]; exact hyL
  have hyL0 : 0 < y / L := div_pos hy hL0
  have h1 : gS L σ β ε y ≤ (y / L) ^ (σ - β) :=
    max_le le_rfl (rpow_le_rpow_of_exponent_ge hyL0 hyL' (by linarith))
  have h2 : (y / L) ^ (σ - β) = y ^ (σ - β) * L ^ (-(σ - β)) := by
    rw [div_rpow hy.le hL0.le, rpow_neg hL0.le, div_eq_mul_inv]
  have h3 : L ^ (-(σ - β)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  calc y ^ (-σ) * gS L σ β ε y ≤ y ^ (-σ) * (y ^ (σ - β) * L ^ (-(σ - β))) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ y ^ (-σ) * (y ^ (σ - β) * 1) := by gcongr
    _ = y ^ (-β) := by rw [mul_one, ← rpow_add hy]; ring_nf

theorem gS_le_large {L σ β ε y : ℝ} (hL : 1 ≤ L) (hyL : L ≤ y) (_hβσ : β ≤ σ) (hσε : 0 ≤ σ + ε)
    (hβ0 : 0 ≤ β) (hε : 0 ≤ ε) : y ^ (-σ) * gS L σ β ε y ≤ y ^ ε := by
  have hL0 : 0 < L := by linarith
  have hy : 0 < y := by linarith
  have hyL' : 1 ≤ y / L := by rw [le_div_iff₀ hL0]; linarith
  have h1 : gS L σ β ε y ≤ (y / L) ^ (σ + ε) :=
    max_le (rpow_le_rpow_of_exponent_le hyL' (by linarith)) le_rfl
  have h2 : (y / L) ^ (σ + ε) = y ^ (σ + ε) * L ^ (-(σ + ε)) := by
    rw [div_rpow hy.le hL0.le, rpow_neg hL0.le, div_eq_mul_inv]
  have h3 : L ^ (-(σ + ε)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  calc y ^ (-σ) * gS L σ β ε y ≤ y ^ (-σ) * (y ^ (σ + ε) * L ^ (-(σ + ε))) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ y ^ (-σ) * (y ^ (σ + ε) * 1) := by gcongr
    _ = y ^ ε := by rw [mul_one, ← rpow_add hy]; ring_nf

theorem Rop_small_int (d : ℕ) {Q : ℝ} (hQ : 1 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ} (hf : N0OK f)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ varpi) :
    IntegrableOn (fun x => |Rop d Q f x| * x ^ (-σ)) (Ioc 0 (Q ^ (7/20 : ℝ))) ∧
      ∫ x in Ioc 0 (Q ^ (7/20 : ℝ)), |Rop d Q f x| * x ^ (-σ) ≤ 2 * cAR d * Q ^ (-(1/50 : ℝ)) * N0 f := by
  set L := Q ^ (7/20 : ℝ)
  have hQ0 : 0 < Q := by linarith
  have hL1 : 1 ≤ L := one_le_rpow hQ.le (by norm_num)
  have hL0 : 0 ≤ L := by linarith
  have hv := varpi_lt
  have hv0 := varpi_pos
  have hAR := AR_nonneg d hQ0 f
  have hr : -1 < -varpi - σ := by linarith
  set G : ℝ → ℝ := fun x => AR d Q f * x ^ (-varpi - σ)
  have hG : IntegrableOn G (Ioc 0 L) := (integrableOn_Ioc_rpow hL0 hr).const_mul _
  have hpt : ∀ x ∈ Ioc 0 L, |Rop d Q f x| * x ^ (-σ) ≤ G x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have := abs_Rop_le d hQ0 hd hf hx0
    calc |Rop d Q f x| * x ^ (-σ) ≤ (AR d Q f * x ^ (-varpi)) * x ^ (-σ) := by
          gcongr
          unfold AR; linarith
      _ = G x := by simp only [G]; rw [mul_assoc, ← rpow_add hx0]; ring_nf
  have hm : AEStronglyMeasurable (fun x => |Rop d Q f x| * x ^ (-σ)) (volume.restrict (Ioc 0 L)) :=
    ((measurable_Rop_of_aesm d Q hf.1).norm.mul (measurable_id.pow_const _)).aestronglyMeasurable
  have hint : IntegrableOn (fun x => |Rop d Q f x| * x ^ (-σ)) (Ioc 0 L) := by
    refine hG.mono' hm ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
    have : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt x hx
  refine ⟨hint, (setIntegral_mono_on hint hG measurableSet_Ioc hpt).trans ?_⟩
  have hval : ∫ x in Ioc 0 L, G x = AR d Q f * (L ^ (-varpi - σ + 1) / (-varpi - σ + 1)) := by
    simp only [G]
    rw [MeasureTheory.integral_const_mul, integral_Ioc_rpow hL0 hr]
  rw [hval, AR_eq]
  have h1 : L ^ (-varpi - σ + 1) ≤ L := by
    calc L ^ (-varpi - σ + 1) ≤ L ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := rpow_one L
  have hpos : 0 < -varpi - σ + 1 := by linarith
  have hv4 : varpi ≤ 1/4 := by norm_num [varpi]
  have h2 : 1 / (-varpi - σ + 1) ≤ 2 := by
    rw [div_le_iff₀ hpos]; linarith
  have h3 : Q ^ (-1 + 2 * varpi) * L ≤ Q ^ (-(1/50 : ℝ)) := by
    calc Q ^ (-1 + 2 * varpi) * L = Q ^ (-1 + 2 * varpi + 7/20) := by
          show Q ^ (-1 + 2 * varpi) * Q ^ (7/20 : ℝ) = _
          rw [← rpow_add hQ0]
      _ ≤ Q ^ (-(1/50 : ℝ)) := rpow_le_rpow_of_exponent_le hQ.le (by norm_num [varpi])
  have hc := cAR_nonneg d
  have hN := N0_nonneg f
  have hL0' : 0 ≤ L ^ (-varpi - σ + 1) := by positivity
  calc cAR d * Q ^ (-1 + 2 * varpi) * N0 f * (L ^ (-varpi - σ + 1) / (-varpi - σ + 1))
      = cAR d * N0 f * Q ^ (-1 + 2 * varpi) * (L ^ (-varpi - σ + 1) * (1 / (-varpi - σ + 1))) := by
        ring
    _ ≤ cAR d * N0 f * Q ^ (-1 + 2 * varpi) * (L * 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) hL0) (by positivity)
    _ = 2 * cAR d * N0 f * (Q ^ (-1 + 2 * varpi) * L) := by ring
    _ ≤ 2 * cAR d * N0 f * Q ^ (-(1/50 : ℝ)) := by gcongr
    _ = _ := by ring

theorem ae_of_ae_Ioi {L : ℝ} {p : ℝ → Prop} (_hL : 0 ≤ L) (h : ∀ᵐ x ∂(volume.restrict (Ioi L)), p x) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), L < x → p x := by
  have := (ae_restrict_iff' measurableSet_Ioi).mp h
  exact ae_restrict_of_ae (this.mono fun x hx h' => hx h')

end Selberg.Positive
