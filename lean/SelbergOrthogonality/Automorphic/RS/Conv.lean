module

public import SelbergOrthogonality.Automorphic.RS.WhitGlobal
public import SelbergOrthogonality.Automorphic.Measure.GLReal
public import SelbergOrthogonality.Automorphic.Cusp.Reduction
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay
public import SelbergOrthogonality.Automorphic.Arch.KirillovFourier
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Reduce (one_le_realHeight realHeight_mul_le continuous_realHeight)

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

def ModGrowth (F : GL (Fin n) ℝ → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ g, ‖F g‖ ≤ C * realHeight g ^ N

theorem realHeight_pos (g : GL (Fin n) ℝ) : 0 < realHeight g :=
  lt_of_lt_of_le one_pos (one_le_realHeight g)

theorem ModGrowth.exists_nonneg {F : GL (Fin n) ℝ → ℂ} (h : ModGrowth F) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ g, ‖F g‖ ≤ C * realHeight g ^ N := by
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N, ?_, hC⟩
  have h1 := hC 1
  have hpos : 0 < realHeight (1 : GL (Fin n) ℝ) ^ N := pow_pos (realHeight_pos 1) N
  nlinarith [norm_nonneg (F 1)]

theorem ModGrowth.mul_le {F : GL (Fin n) ℝ → ℂ} {C : ℝ} {N : ℕ} (hC0 : 0 ≤ C)
    (hC : ∀ g, ‖F g‖ ≤ C * realHeight g ^ N) (a b : GL (Fin n) ℝ) :
    ‖F (a * b)‖ ≤ C * realHeight a ^ N * realHeight b ^ N := by
  rw [mul_assoc, ← mul_pow]
  exact (hC _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (realHeight_pos _).le (realHeight_mul_le a b) N) hC0)

theorem bound_cpt {ι : Type*} [Fintype ι] {c : (ι → ℝ) → GL (Fin n) ℝ} (hc : Continuous c)
    {w : (ι → ℝ) → ℂ} (hw : Continuous w) {F : GL (Fin n) ℝ → ℂ} (hF : ModGrowth F) :
    ∃ (C : ℝ) (N : ℕ), ∀ a ∈ Set.Icc (0 : ι → ℝ) 1, ∀ b,
      ‖F (c a * b) * w a‖ ≤ C * realHeight b ^ N := by
  obtain ⟨C, N, hC0, hC⟩ := hF.exists_nonneg
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((continuous_realHeight.comp hc).pow N).mul hw.norm).continuousOn
  refine ⟨C * D, N, fun a ha b => ?_⟩
  have hDa : realHeight (c a) ^ N * ‖w a‖ ≤ D := by
    have := hD a ha
    simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply] at this
    rwa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (realHeight_pos _).le N) (norm_nonneg _))]
      at this
  rw [norm_mul]
  calc ‖F (c a * b)‖ * ‖w a‖ ≤ C * realHeight (c a) ^ N * realHeight b ^ N * ‖w a‖ :=
        mul_le_mul_of_nonneg_right (ModGrowth.mul_le hC0 hC _ _) (norm_nonneg _)
    _ = C * (realHeight (c a) ^ N * ‖w a‖) * realHeight b ^ N := by ring
    _ ≤ C * D * realHeight b ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDa hC0)
          (pow_nonneg (realHeight_pos _).le N)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : X → ℂ} {u : X → GL (Fin n) ℝ}

structure Kernel (μ : Measure X) (κ : X → ℂ) (u : X → GL (Fin n) ℝ) : Prop where
  meas : AEStronglyMeasurable κ μ
  mu : Measurable u
  int : ∀ N : ℕ, Integrable (fun x => ‖κ x‖ * realHeight (u x) ^ N) μ

def convK (μ : Measure X) (κ : X → ℂ) (u : X → GL (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (y : GL (Fin n) ℝ) : ℂ :=
  ∫ x, κ x * F (y * u x) ∂μ

def conv (μ : Measure X) (κ : X → ℂ) (u : X → GL (Fin n) ℝ) (φ : AdelicGL n → ℂ)
    (g : AdelicGL n) : ℂ :=
  convK μ κ u (fun y => φ (y, g.2)) g.1

theorem Kernel.aesm {F : GL (Fin n) ℝ → ℂ} (hK : Kernel μ κ u) (hF : Continuous F)
    (y : GL (Fin n) ℝ) : AEStronglyMeasurable (fun x => κ x * F (y * u x)) μ :=
  hK.meas.mul ((hF.comp (continuous_const.mul continuous_id)).measurable.comp
    hK.mu).aestronglyMeasurable

theorem continuous_convK {F : GL (Fin n) ℝ → ℂ} (hK : Kernel μ κ u) (hF : Continuous F)
    (hFm : ModGrowth F) : Continuous (convK μ κ u F) := by
  obtain ⟨C, N, hC0, hC⟩ := hFm.exists_nonneg
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds y₀
  obtain ⟨B, hB⟩ := hU.exists_bound_of_continuousOn continuous_realHeight.continuousOn
  refine continuousAt_of_dominated (bound := fun x => C * B ^ N * (‖κ x‖ * realHeight (u x) ^ N))
    (Eventually.of_forall fun y => hK.aesm hF y) ?_ ((hK.int N).const_mul _)
    (Eventually.of_forall fun x => ?_)
  · filter_upwards [hUn] with y hy
    refine Eventually.of_forall fun x => ?_
    have hBy := hB y hy
    rw [Real.norm_of_nonneg (realHeight_pos y).le] at hBy
    rw [norm_mul]
    calc ‖κ x‖ * ‖F (y * u x)‖ ≤ ‖κ x‖ * (C * realHeight y ^ N * realHeight (u x) ^ N) :=
          mul_le_mul_of_nonneg_left (ModGrowth.mul_le hC0 hC _ _) (norm_nonneg _)
      _ ≤ ‖κ x‖ * (C * B ^ N * realHeight (u x) ^ N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (realHeight_pos y).le hBy N) hC0)
            (pow_nonneg (realHeight_pos _).le N)) (norm_nonneg _)
      _ = C * B ^ N * (‖κ x‖ * realHeight (u x) ^ N) := by ring
  · exact (continuous_const.mul (hF.comp (continuous_id.mul continuous_const))).continuousAt

theorem convK_left (μ : Measure X) (κ : X → ℂ) (u : X → GL (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ)
    (a y : GL (Fin n) ℝ) : convK μ κ u (fun z => F (a * z)) y = convK μ κ u F (a * y) := by
  simp only [convK, mul_assoc]

theorem liftT_mem' {ι : Type*} (t : UnitAddTorus ι) : liftT t ∈ Set.Icc (0 : ι → ℝ) 1 := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · exact (AddCircle.equivIco 1 0 (t k)).2.1
  · have := (AddCircle.equivIco 1 0 (t k)).2.2
    simp only [zero_add] at this
    exact this.le

theorem torusAvg_convK [SFinite μ] {ι : Type*} [Fintype ι] (hK : Kernel μ κ u)
    {G : (ι → ℝ) → GL (Fin n) ℝ → ℂ} (hG : Continuous (Function.uncurry G)) {C : ℝ} {N : ℕ}
    (hGb : ∀ a ∈ Set.Icc (0 : ι → ℝ) 1, ∀ b, ‖G a b‖ ≤ C * realHeight b ^ N) :
    torusAvg (fun a => ∫ x, κ x * G a (u x) ∂μ) = ∫ x, κ x * torusAvg (fun a => G a (u x)) ∂μ := by
  unfold torusAvg
  have hint : Integrable (Function.uncurry fun (t : UnitAddTorus ι) (x : X) =>
      κ x * G (liftT t) (u x)) ((volume : Measure (UnitAddTorus ι)).prod μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun (t : UnitAddTorus ι) (x : X) =>
        κ x * G (liftT t) (u x)) ((volume : Measure (UnitAddTorus ι)).prod μ) :=
      hK.meas.comp_snd.mul (hG.measurable.comp
        (measurable_liftT.prodMap hK.mu)).aestronglyMeasurable
    refine ((integrable_const C).mul_prod (hK.int N)).mono' hm
      (Eventually.of_forall fun p => ?_)
    show ‖κ p.2 * G (liftT p.1) (u p.2)‖ ≤ C * (‖κ p.2‖ * realHeight (u p.2) ^ N)
    rw [norm_mul]
    calc ‖κ p.2‖ * ‖G (liftT p.1) (u p.2)‖ ≤ ‖κ p.2‖ * (C * realHeight (u p.2) ^ N) :=
          mul_le_mul_of_nonneg_left (hGb _ (liftT_mem' p.1) _) (norm_nonneg _)
      _ = C * (‖κ p.2‖ * realHeight (u p.2) ^ N) := by ring
  rw [integral_integral_swap hint]
  congr 1
  funext x
  exact integral_const_mul (κ x) _

theorem torusAvg_norm_le {ι : Type*} [Fintype ι] {G : (ι → ℝ) → ℂ} {B : ℝ}
    (hG : ∀ a ∈ Set.Icc (0 : ι → ℝ) 1, ‖G a‖ ≤ B) :
    ‖torusAvg G‖ ≤ B * (volume : Measure (UnitAddTorus ι)).real Set.univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall fun t => hG _ (liftT_mem' t))

theorem colAvg_eq (M j : ℕ) (F : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) :
    colAvg M j F y = torusAvg fun a => F (colGL j ((M : ℝ) • a) * y) * chi j ((M : ℝ) • a) := rfl

theorem continuous_colGL_smul (M j : ℕ) :
    Continuous fun a : Fin n → ℝ => colGL (R := ℝ) j ((M : ℝ) • a) :=
  (continuous_colGL j).comp (continuous_const_smul _)

theorem continuous_chi_smul (M j : ℕ) : Continuous fun a : Fin n → ℝ => chi j ((M : ℝ) • a) :=
  (continuous_chi j).comp (continuous_const_smul _)

theorem modGrowth_colAvg {F : GL (Fin n) ℝ → ℂ} (hFm : ModGrowth F) (M j : ℕ) :
    ModGrowth (colAvg M j F) := by
  obtain ⟨C, N, hb⟩ := bound_cpt (continuous_colGL_smul M j) (continuous_chi_smul M j) hFm
  refine ⟨C * (volume : Measure (UnitAddTorus (Fin n))).real Set.univ, N, fun y => ?_⟩
  rw [colAvg_eq, mul_right_comm]
  exact torusAvg_norm_le fun a ha => hb a ha y

theorem colAvg_convK [SFinite μ] {F : GL (Fin n) ℝ → ℂ} (hK : Kernel μ κ u) (hF : Continuous F)
    (hFm : ModGrowth F) (M j : ℕ) : colAvg M j (convK μ κ u F) = convK μ κ u (colAvg M j F) := by
  funext y
  have hc : Continuous fun a : Fin n → ℝ => colGL (R := ℝ) j ((M : ℝ) • a) * y :=
    (continuous_colGL_smul M j).mul continuous_const
  obtain ⟨C, N, hb⟩ := bound_cpt hc (continuous_chi_smul M j) hFm
  have hH : Continuous (Function.uncurry fun (a : Fin n → ℝ) (b : GL (Fin n) ℝ) =>
      F (colGL j ((M : ℝ) • a) * y * b) * chi j ((M : ℝ) • a)) :=
    (hF.comp ((hc.comp continuous_fst).mul continuous_snd)).mul
      ((continuous_chi_smul M j).comp continuous_fst)
  have e1 : colAvg M j (convK μ κ u F) y = torusAvg (fun a => ∫ x, κ x *
      (F (colGL j ((M : ℝ) • a) * y * u x) * chi j ((M : ℝ) • a)) ∂μ) := by
    rw [colAvg_eq]
    congr 1
    funext a
    simp only [convK]
    rw [← integral_mul_const]
    congr 1
    funext x
    ring
  have e2 : convK μ κ u (colAvg M j F) y = ∫ x, κ x * torusAvg (fun a =>
      F (colGL j ((M : ℝ) • a) * y * u x) * chi j ((M : ℝ) • a)) ∂μ := by
    simp only [convK, colAvg_eq, mul_assoc]
  rw [e1, e2, torusAvg_convK hK hH hb]

theorem continuous_stage {F : GL (Fin n) ℝ → ℂ} (hF : Continuous F) (M : ℕ) :
    ∀ d, Continuous (stage M F d)
  | 0 => hF
  | d + 1 => continuous_colAvg M _ (continuous_stage hF M d)

theorem modGrowth_stage {F : GL (Fin n) ℝ → ℂ} (hFm : ModGrowth F) (M : ℕ) :
    ∀ d, ModGrowth (stage M F d)
  | 0 => hFm
  | d + 1 => modGrowth_colAvg (modGrowth_stage hFm M d) M _

theorem stage_convK [SFinite μ] {F : GL (Fin n) ℝ → ℂ} (hK : Kernel μ κ u) (hF : Continuous F)
    (hFm : ModGrowth F) (M : ℕ) : ∀ d, stage M (convK μ κ u F) d = convK μ κ u (stage M F d)
  | 0 => rfl
  | d + 1 => by
    simp only [stage]
    rw [stage_convK hK hF hFm M d,
      colAvg_convK hK (continuous_stage hF M d) (modGrowth_stage hFm M d)]

theorem perR_convK {M : ℕ} {F : GL (Fin n) ℝ → ℂ} (hF : PerR M F) (μ : Measure X) (κ : X → ℂ)
    (u : X → GL (Fin n) ℝ) : PerR M (convK μ κ u F) := by
  intro j k y
  rw [← convK_left]
  simp only [convK]
  congr 1
  funext z
  rw [hF]

theorem conv_rightFinite (μ : Measure X) (κ : X → ℂ) (u : X → GL (Fin n) ℝ)
    (φ : AdelicGL n → ℂ) (h : GL (Fin n) FiniteAdeles) :
    conv μ κ u (rightFinite h φ) = rightFinite h (conv μ κ u φ) := rfl

def FormGrowth (φ : AdelicGL n → ℂ) : Prop := ∀ h, ModGrowth fun y => φ (y, h)

theorem _root_.Selberg.IsAutomorphicForm.formGrowth {φ : AdelicGL n → ℂ}
    (hφ : IsAutomorphicForm φ) : FormGrowth φ := fun h => by
  obtain ⟨C, N, hC⟩ := hφ.moderate h
  exact ⟨C, N, hC⟩

theorem WhitOK.conv {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hm : FormGrowth φ)
    (hK : Kernel μ κ u) : WhitOK (conv μ κ u φ) where
  rat γ g := by
    simp only [RS.conv, convK]
    congr 1
    funext x
    have e : ((rationalPoint γ * g).1 * u x, (rationalPoint γ * g).2) =
        rationalPoint γ * (g.1 * u x, g.2) :=
      Prod.ext (by simp only [Prod.fst_mul, mul_assoc]) (by simp only [Prod.snd_mul])
    rw [e, hφ.rat]
  loc := by
    obtain ⟨U, hU, hinv⟩ := hφ.loc
    exact ⟨U, hU, fun h hh => by rw [← conv_rightFinite, hinv h hh]⟩
  cont h := continuous_convK hK (hφ.cont h) (hm h)

theorem whit_conv [SFinite μ] {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hm : FormGrowth φ)
    (hK : Kernel μ κ u) (g : AdelicGL n) :
    whit (conv μ κ u φ) g = convK μ κ u (fun y => whit φ (y, g.2)) g.1 := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  have hc := hφ.cont g.2
  rw [whit_eq ((hφ.conv hm hK).cont g.2) hM (perR_convK hP μ κ u)]
  simp only [RS.conv]
  rw [whitR, stage_convK hK hc (hm g.2) M n]
  simp only [convK]
  congr 1
  funext x
  rw [whit_eq (g := (g.1 * u x, g.2)) hc hM hP]
  rfl

end Selberg.Automorphic.RS
