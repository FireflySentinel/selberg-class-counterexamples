module

public import SelbergOrthogonality.Automorphic.Measure.One
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Topology ENNReal Function
open scoped Pointwise

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

abbrev Cos (H : Subgroup (GL (Fin n) ℚ)) := Quotient (QuotientGroup.rightRel H)

def rep {H : Subgroup (GL (Fin n) ℚ)} (c : Cos H) : GL (Fin n) ℚ := Quotient.out c

def fundH (H : Subgroup (GL (Fin n) ℚ)) : Set (AdelicGL n) := ⋃ c : Cos H, rep c • fundA n

theorem measurableSet_fundH (H : Subgroup (GL (Fin n) ℚ)) : MeasurableSet (fundH H) :=
  MeasurableSet.iUnion fun c => measurableSet_fundA.const_smul (rep c)

theorem pairwise_disjoint_fundH (H : Subgroup (GL (Fin n) ℚ)) :
    Pairwise (Disjoint on fun c : Cos H => rep c • fundA n) := by
  intro c c' hcc'
  refine disjoint_left.mpr fun x hx hx' => hcc' ?_
  rw [mem_smul_set_iff_inv_smul_mem] at hx hx'
  have e := (existsUnique_smul_mem_fundA x).unique hx hx'
  exact Quotient.out_injective (inv_injective e)

theorem existsUnique_smul_mem_fundH (H : Subgroup (GL (Fin n) ℚ)) (x : AdelicGL n) :
    ∃! h : H, h • x ∈ fundH H := by
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_smul_mem_fundA x
  set c : Cos H := Quotient.mk _ γ⁻¹
  have hc : γ⁻¹ * (rep c)⁻¹ ∈ H := by
    have : QuotientGroup.rightRel H (rep c) γ⁻¹ := Quotient.exact (Quotient.out_eq c)
    rwa [QuotientGroup.rightRel_apply] at this
  have hmem : rep c * γ ∈ H := by
    have := H.inv_mem hc
    rwa [mul_inv_rev, inv_inv, inv_inv] at this
  refine ⟨⟨rep c * γ, hmem⟩, ?_, ?_⟩
  · refine mem_iUnion.mpr ⟨c, ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem, Subgroup.mk_smul, mul_smul, inv_smul_smul]
    exact hγ
  · rintro ⟨h, hh⟩ hx
    obtain ⟨c', hc'⟩ := mem_iUnion.mp hx
    rw [mem_smul_set_iff_inv_smul_mem, Subgroup.mk_smul, ← mul_smul] at hc'
    have e : (rep c')⁻¹ * h = γ := huniq _ hc'
    have hrep : rep c' = h * γ⁻¹ := by rw [← e]; group
    have hcc : c' = c := by
      rw [← Quotient.out_eq c']
      refine Quotient.sound ?_
      show QuotientGroup.rightRel H (rep c') γ⁻¹
      rw [QuotientGroup.rightRel_apply, hrep, mul_inv_rev, inv_inv, inv_mul_cancel_left]
      exact H.inv_mem hh
    subst hcc
    ext
    simp only
    rw [← e]
    group

theorem isFundamentalDomain_fundH (H : Subgroup (GL (Fin n) ℚ)) (μ : Measure (AdelicGL n)) :
    IsFundamentalDomain H (fundH H) μ :=
  IsFundamentalDomain.mk' (measurableSet_fundH H).nullMeasurableSet (existsUnique_smul_mem_fundH H)

variable (μ : Measure (AdelicGL n)) [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ]

theorem setLIntegral_smul (γ : GL (Fin n) ℚ) (s : Set (AdelicGL n)) (f : AdelicGL n → ℝ≥0∞) :
    ∫⁻ x in γ • s, f x ∂μ = ∫⁻ x in s, f (γ • x) ∂μ :=
  ((measurePreserving_smul γ μ).setLIntegral_comp_emb (measurableEmbedding_const_smul γ) f s).symm

theorem setIntegral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : GL (Fin n) ℚ) (s : Set (AdelicGL n)) (f : AdelicGL n → E) :
    ∫ x in γ • s, f x ∂μ = ∫ x in s, f (γ • x) ∂μ :=
  (((measurePreserving_smul γ μ).restrict_image_emb (measurableEmbedding_const_smul γ) s).integral_comp
    (measurableEmbedding_const_smul γ) f).symm

theorem lintegral_fundH_eq_tsum (H : Subgroup (GL (Fin n) ℚ)) (f : AdelicGL n → ℝ≥0∞) :
    ∫⁻ x in fundH H, f x ∂μ = ∑' c : Cos H, ∫⁻ x in fundA n, f (rep c • x) ∂μ := by
  rw [fundH, lintegral_iUnion (fun c => measurableSet_fundA.const_smul (rep c))
    (pairwise_disjoint_fundH H)]
  exact tsum_congr fun c => setLIntegral_smul μ _ _ f

theorem lintegral_unfold (H : Subgroup (GL (Fin n) ℚ)) {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in fundA n, ∑' c : Cos H, f (rep c • x) ∂μ = ∫⁻ x in fundH H, f x ∂μ := by
  rw [lintegral_fundH_eq_tsum, lintegral_tsum (f := fun c x => f (rep c • x)) fun c =>
    (hf.comp (measurable_const_smul (rep c))).aemeasurable]

theorem integral_unfold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : Subgroup (GL (Fin n) ℚ)) {f : AdelicGL n → E} (hf : StronglyMeasurable f)
    (hint : IntegrableOn f (fundH H) μ) :
    (∀ᵐ x ∂μ.restrict (fundA n), Summable fun c : Cos H => f (rep c • x)) ∧
    IntegrableOn (fun x => ∑' c : Cos H, f (rep c • x)) (fundA n) μ ∧
    ∫ x in fundA n, ∑' c : Cos H, f (rep c • x) ∂μ = ∫ x in fundH H, f x ∂μ := by
  have hm : ∀ c : Cos H, StronglyMeasurable fun x => f (rep c • x) :=
    fun c => hf.comp_measurable (measurable_const_smul (rep c))
  have hfin : ∫⁻ x in fundA n, ∑' c : Cos H, ‖f (rep c • x)‖ₑ ∂μ < ∞ := by
    rw [lintegral_unfold μ H hf.enorm]
    exact hint.2
  have hmeas : Measurable fun x => ∑' c : Cos H, ‖f (rep c • x)‖ₑ :=
    Measurable.tsum fun c => (hm c).enorm
  have hsum : ∀ᵐ x ∂μ.restrict (fundA n), Summable fun c : Cos H => f (rep c • x) := by
    filter_upwards [ae_lt_top hmeas hfin.ne] with x hx
    refine Summable.of_norm ?_
    have : (∑' c : Cos H, (‖f (rep c • x)‖₊ : ℝ≥0∞)) ≠ ⊤ := by
      simpa [enorm_eq_nnnorm] using hx.ne
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp this)
  have haesm : AEStronglyMeasurable (fun x => ∑' c : Cos H, f (rep c • x)) (μ.restrict (fundA n)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (s : Finset (Cos H)) x => ∑ c ∈ s, f (rep c • x))
      (fun s => (Finset.stronglyMeasurable_fun_sum s fun c _ => hm c).aestronglyMeasurable) ?_
    filter_upwards [hsum] with x hx
    exact hx.hasSum
  refine ⟨hsum, ⟨haesm, ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) hfin
  · rw [integral_tsum (fun c => (hm c).aestronglyMeasurable) ?_]
    · rw [fundH, integral_iUnion (fun c => measurableSet_fundA.const_smul (rep c))
        (pairwise_disjoint_fundH H) hint]
      exact tsum_congr fun c => (setIntegral_smul μ _ _ f).symm
    · rw [← lintegral_tsum (f := fun c x => ‖f (rep c • x)‖ₑ) fun c => (hm c).enorm.aemeasurable]
      exact hfin.ne

end Selberg.Automorphic.Measure
