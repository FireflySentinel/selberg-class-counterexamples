module

public import SelbergOrthogonality.Positive.PropE
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped Matrix

namespace Selberg.Positive

theorem measurable_iI {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable (fun x => ∫ m in a..b, F x m) := by
  have h1 := (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc a b))).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc b a))).measurable
  exact h1.sub h2

theorem measurable_sInt {α : Type*} [MeasurableSpace α] (c : ℕ → ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (a b : ℝ) {φ : α → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    Measurable (fun x => sInt c ρ a b (φ x)) := by
  unfold sInt
  refine (Finset.measurable_sum _ fun k _ => measurable_const.mul ?_).sub ?_
  · exact hφ.comp (measurable_id.prodMk measurable_const)
  · exact measurable_iI ((hρ.comp measurable_snd).mul hφ) a b

theorem measurable_lineFn {a : ℝ → ℂ} (ha : Measurable a) : Measurable (lineFn a) := by
  have : Measurable (Function.uncurry fun (y t : ℝ) => a t * (y:ℂ) ^ (-sLine t)) :=
    (ha.comp measurable_snd).mul ((Complex.measurable_ofReal.comp measurable_fst).pow
      (continuous_sLine.measurable.comp measurable_snd).neg)
  exact (this.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurable_mline {f : ℝ → ℝ} (hf : Measurable f) : Measurable (mline f) := by
  have : Measurable (Function.uncurry fun (t y : ℝ) => (f y : ℂ) * (y:ℂ) ^ (-sLine t)) :=
    (Complex.measurable_ofReal.comp (hf.comp measurable_snd)).mul
      ((Complex.measurable_ofReal.comp measurable_snd).pow
      (continuous_sLine.measurable.comp measurable_fst).neg)
  exact (this.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable

theorem measurable_coefR (d : ℕ) (Q : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (coefR d Q f) := by
  unfold coefR
  exact ((measurable_const.mul (measurable_const.pow continuous_sLine.measurable)).mul
    (continuous_gq d).measurable).mul (measurable_mline hf)

theorem measurable_Rop (d : ℕ) (Q : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Rop d Q f) :=
  Complex.measurable_re.comp (measurable_lineFn (measurable_coefR d Q hf))

theorem measurable_Ws (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (j0 : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) : Measurable (Ws d Q c ρ j0 f) := by
  unfold Ws
  exact (measurable_sInt c hρ _ _ (φ := fun (x m : ℝ) => Rop d Q f (m * x))
    ((measurable_Rop d Q hf).comp (measurable_snd.mul measurable_fst))).neg

theorem measurable_wK (c : ℕ → ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (j : ℕ) :
    Measurable (fun p : ℝ × ℝ => wK c ρ j p.1 p.2) := by
  unfold wK
  refine (measurable_fst.mul_const _).inv.mul ?_
  refine measurable_sInt c hρ _ _ (φ := fun (p : ℝ × ℝ) (m : ℝ) => kap0 ((p.2 / p.1 - m) / Bk j)) ?_
  exact kap0_contDiff.continuous.measurable.comp
    ((((measurable_snd.comp measurable_fst).div (measurable_fst.comp measurable_fst)).sub
      measurable_snd).div_const _)

theorem measurable_rpart (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) (j : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) : Measurable (rpart d Q c ρ j f) := by
  unfold rpart
  have hR := measurable_Rop d Q hf
  refine measurable_sInt c hρ _ _ (φ := fun (x m : ℝ) =>
    (∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + Bk j * v) * x)) - Rop d Q f (m * x)) ?_
  refine Measurable.sub ?_ (hR.comp (measurable_snd.mul measurable_fst))
  refine measurable_iI (F := fun (p : ℝ × ℝ) (v : ℝ) => kap0 v * Rop d Q f ((p.2 + Bk j * v) * p.1)) ?_ 0 1
  exact (kap0_contDiff.continuous.measurable.comp measurable_snd).mul
    (hR.comp (((measurable_snd.comp measurable_fst).add (measurable_snd.const_mul _)).mul
      (measurable_fst.comp measurable_fst)))

theorem measurable_Dz (L : ℝ) (i : ℕ) (z : Fin JJ → ℝ) : Measurable (Dz L i z) := by
  unfold Dz vv
  exact Finset.measurable_sum _ fun r _ => measurable_const.mul
    (((measurable_id.sub_const _).div_const _).pow_const _)

end Selberg.Positive
