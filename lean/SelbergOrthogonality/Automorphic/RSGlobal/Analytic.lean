module

public import SelbergOrthogonality.Automorphic.Eisenstein.Continuity
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap
open Selberg.Automorphic.Reduce Selberg.Automorphic.Eisenstein

namespace Selberg.Automorphic.RSGlobal

variable {n : ℕ} [MeasurableSpace (AdelicGL n)] [OpensMeasurableSpace (AdelicGL n)]

def rsInt (μ : Measure (AdelicGL n)) (F : AdelicGL n → ℂ) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n)
    (s : ℂ) : ℂ :=
  ∫ g, F g * eisenstein Φ Φf g s ∂μ

def rsInt₀ (μ : Measure (AdelicGL n)) (F : AdelicGL n → ℂ) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n)
    (s : ℂ) : ℂ :=
  ∫ g, F g * eisenstein₀ Φ Φf g s ∂μ

def rsRes (μ : Measure (AdelicGL n)) (F : AdelicGL n → ℂ) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) :
    ℂ :=
  ∫ g, F g * eisResidue Φ Φf g ∂μ

structure Admissible (μ : Measure (AdelicGL n)) (F : AdelicGL n → ℂ) : Prop where
  kf : ∀ᵐ g ∂μ, g.2 ∈ Kf n
  meas : AEStronglyMeasurable F μ
  int : ∀ A : ℕ, Integrable (fun g => ‖F g‖ * realHeight g.1 ^ A) μ

variable {μ : Measure (AdelicGL n)} {F : AdelicGL n → ℂ}

omit [OpensMeasurableSpace (AdelicGL n)] in
lemma Admissible.integrable (hF : Admissible μ F) : Integrable F μ := by
  refine (hF.int 0).mono' hF.meas (Eventually.of_forall fun g => ?_)
  simp

omit [OpensMeasurableSpace (AdelicGL n)] in
lemma Admissible.integrable_mul {G : AdelicGL n → ℂ} (hF : Admissible μ F)
    (hG : AEStronglyMeasurable G μ) {C : ℝ} {A : ℕ}
    (hb : ∀ᵐ g ∂μ, ‖G g‖ ≤ C * realHeight g.1 ^ A) :
    Integrable (fun g => F g * G g) μ := by
  refine ((hF.int A).const_mul C).mono' (hF.meas.mul hG) ?_
  filter_upwards [hb] with g hg
  rw [norm_mul]
  calc ‖F g‖ * ‖G g‖ ≤ ‖F g‖ * (C * realHeight g.1 ^ A) :=
        mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ = C * (‖F g‖ * realHeight g.1 ^ A) := by ring

lemma Admissible.integrable_eisenstein₀ (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) (s : ℂ) : Integrable (fun g => F g * eisenstein₀ Φ Φf g s) μ := by
  obtain ⟨C, A, hC⟩ := norm_eisenstein₀_le hn Φ Φf |s.re|
  refine hF.integrable_mul (C := C) (A := A)
    (continuous_eisenstein₀ hn Φ Φf s).aestronglyMeasurable ?_
  filter_upwards [hF.kf] with g hg
  exact hC g.1 g.2 hg s le_rfl

lemma Admissible.integrable_eisResidue (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) : Integrable (fun g => F g * eisResidue Φ Φf g) μ := by
  obtain ⟨C, hC⟩ := norm_eisResidue_le hn Φ Φf
  refine hF.integrable_mul (C := C) (A := n)
    (continuous_eisResidue hn Φ Φf).aestronglyMeasurable ?_
  filter_upwards [hF.kf] with g hg
  exact hC g.1 g.2 hg

theorem Admissible.rsInt_eq (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n)
    (s : ℂ) :
    rsInt μ F Φ Φf s = rsInt₀ μ F Φ Φf s - Φ 0 * Φf.Φ 0 / (n * s) * ∫ g, F g ∂μ +
      rsRes μ F Φ Φf / (s - 1) := by
  have e : (fun g => F g * eisenstein Φ Φf g s) = fun g =>
      (F g * eisenstein₀ Φ Φf g s - Φ 0 * Φf.Φ 0 / (n * s) * F g) +
        (s - 1)⁻¹ * (F g * eisResidue Φ Φf g) := by
    funext g
    rw [eisenstein_eq_eisenstein₀]
    ring
  have h1 : Integrable (fun g => F g * eisenstein₀ Φ Φf g s - Φ 0 * Φf.Φ 0 / (n * s) * F g) μ :=
    (hF.integrable_eisenstein₀ hn Φ Φf s).sub (hF.integrable.const_mul _)
  have h2 : Integrable (fun g => (s - 1)⁻¹ * (F g * eisResidue Φ Φf g)) μ :=
    (hF.integrable_eisResidue hn Φ Φf).const_mul _
  unfold rsInt rsInt₀ rsRes
  rw [e, integral_add h1 h2,
    integral_sub (hF.integrable_eisenstein₀ hn Φ Φf s) (hF.integrable.const_mul _),
    integral_const_mul, integral_const_mul, div_eq_inv_mul (∫ g, F g * eisResidue Φ Φf g ∂μ)]

omit [MeasurableSpace (AdelicGL n)] [OpensMeasurableSpace (AdelicGL n)] in
lemma norm_deriv_eisenstein₀_le (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (b : ℝ) :
    ∃ C : ℝ, ∃ A : ℕ, ∀ h : GL (Fin n) ℝ, ∀ k ∈ Kf n, ∀ s : ℂ, |s.re| ≤ b →
      ‖deriv (fun w => eisenstein₀ Φ Φf (h, k) w) s‖ ≤ C * realHeight h ^ A := by
  obtain ⟨C, A, hC⟩ := norm_eisenstein₀_le hn Φ Φf (b + 1)
  refine ⟨C, A, fun h k hk s hs => ?_⟩
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := 1) one_pos
    (differentiable_eisenstein₀ hn Φ Φf (h, k)).diffContOnCl fun z hz => hC h k hk z ?_
  · simpa using this
  · have h1 : ‖z - s‖ = 1 := by simpa [dist_eq_norm] using hz
    have h2 : |(z - s).re| ≤ 1 := (abs_re_le_norm _).trans h1.le
    rw [sub_re] at h2
    have := abs_sub_abs_le_abs_sub z.re s.re
    linarith [abs_le.1 h2]

lemma tendsto_seq (s₀ : ℂ) :
    Tendsto (fun k : ℕ => s₀ + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] s₀) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
  · have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h
  · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero]
    positivity

theorem Admissible.differentiable_rsInt₀ (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) : Differentiable ℂ (rsInt₀ μ F Φ Φf) := by
  intro s₀
  obtain ⟨C, A, hC⟩ := norm_deriv_eisenstein₀_le hn Φ Φf (|s₀.re| + 1)
  set D : AdelicGL n → ℂ → ℂ := fun g s => deriv (fun w => eisenstein₀ Φ Φf g w) s
  have hD : ∀ g s, HasDerivAt (fun w => eisenstein₀ Φ Φf g w) (D g s) s := fun g s =>
    ((differentiable_eisenstein₀ hn Φ Φf g) s).hasDerivAt
  have hDm : AEStronglyMeasurable (fun g => F g * D g s₀) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (k : ℕ) g => F g *
      slope (fun w => eisenstein₀ Φ Φf g w) s₀ (s₀ + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)))
      (fun k => hF.meas.mul ?_) (Eventually.of_forall fun g => ?_)
    · simp only [slope_def_field]
      exact (((continuous_eisenstein₀ hn Φ Φf _).sub
        (continuous_eisenstein₀ hn Φ Φf _)).div_const _).aestronglyMeasurable
    · exact tendsto_const_nhds.mul
        ((hasDerivAt_iff_tendsto_slope.1 (hD g s₀)).comp (tendsto_seq s₀))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s g => F g * eisenstein₀ Φ Φf g s) (F' := fun s g => F g * D g s)
    (x₀ := s₀) (s := ball s₀ 1) (bound := fun g => C * (‖F g‖ * realHeight g.1 ^ A))
    (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hF.integrable_eisenstein₀ hn Φ Φf s).aestronglyMeasurable)
    (hF.integrable_eisenstein₀ hn Φ Φf s₀) hDm ?_ ((hF.int A).const_mul C)
    (Eventually.of_forall fun g s _ => (hD g s).const_mul (F g))
  · exact key.2.differentiableAt
  · filter_upwards [hF.kf] with g hg s hs
    have hs' : |s.re| ≤ |s₀.re| + 1 := by
      have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have h2 : |(s - s₀).re| ≤ ‖s - s₀‖ := abs_re_le_norm _
      rw [sub_re] at h2
      have := abs_sub_abs_le_abs_sub s.re s₀.re
      linarith
    rw [norm_mul]
    calc ‖F g‖ * ‖D g s‖ ≤ ‖F g‖ * (C * realHeight g.1 ^ A) :=
          mul_le_mul_of_nonneg_left (hC g.1 g.2 hg s hs') (norm_nonneg _)
      _ = C * (‖F g‖ * realHeight g.1 ^ A) := by ring

theorem Admissible.differentiableAt_rsInt (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (rsInt μ F Φ Φf) s := by
  have e : rsInt μ F Φ Φf = fun s => rsInt₀ μ F Φ Φf s -
      Φ 0 * Φf.Φ 0 / (n * s) * (∫ g, F g ∂μ) + rsRes μ F Φ Φf / (s - 1) :=
    funext (hF.rsInt_eq hn Φ Φf)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [e]
  refine ((hF.differentiable_rsInt₀ hn Φ Φf s).sub ?_).add ?_
  · exact ((differentiableAt_const _).div (differentiableAt_id.const_mul _)
      (mul_ne_zero hn' hs0)).mul (differentiableAt_const _)
  · exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
      (sub_ne_zero.2 hs1)

theorem Admissible.meromorphicAt_rsInt (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) (s : ℂ) : MeromorphicAt (rsInt μ F Φ Φf) s := by
  have e : rsInt μ F Φ Φf = fun s => rsInt₀ μ F Φ Φf s -
      Φ 0 * Φf.Φ 0 / (n * s) * (∫ g, F g ∂μ) + rsRes μ F Φ Φf / (s - 1) :=
    funext (hF.rsInt_eq hn Φ Φf)
  rw [e]
  have h₀ : AnalyticAt ℂ (rsInt₀ μ F Φ Φf) s :=
    (hF.differentiable_rsInt₀ hn Φ Φf).analyticAt s
  refine (h₀.meromorphicAt.sub ?_).add ?_
  · exact ((MeromorphicAt.const _ s).div ((MeromorphicAt.const _ s).mul (MeromorphicAt.id s))).mul
      (MeromorphicAt.const _ s)
  · exact (MeromorphicAt.const _ s).div ((MeromorphicAt.id s).sub (MeromorphicAt.const _ s))

theorem Admissible.residue_one_rsInt (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) :
    Tendsto (fun s => (s - 1) * rsInt μ F Φ Φf s) (𝓝[≠] 1) (𝓝 (rsRes μ F Φ Φf)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set c := Φ 0 * Φf.Φ 0 / n * ∫ g, F g ∂μ
  set G : ℂ → ℂ := fun s => (s - 1) * (rsInt₀ μ F Φ Φf s - c / s) + rsRes μ F Φ Φf
  have hG : ContinuousAt G 1 := by
    refine ((continuousAt_id.sub continuousAt_const).mul
      ((hF.differentiable_rsInt₀ hn Φ Φf 1).continuousAt.sub
        (continuousAt_const.div continuousAt_id one_ne_zero))).add continuousAt_const
  have hG1 : G 1 = rsRes μ F Φ Φf := by simp [G]
  refine (hG1 ▸ hG.tendsto).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  simp only [G, hF.rsInt_eq hn Φ Φf s, c]
  field_simp

omit [OpensMeasurableSpace (AdelicGL n)] in
theorem Admissible.rsRes_eq (hn : 0 < n) (hF : Admissible μ F) (Φ : 𝓢(Euc n, ℂ))
    (Φf : FinSB n) (hdet : ∀ᵐ g ∂μ, |(g.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1) :
    rsRes μ F Φ Φf = (∫ v, Φ v) * finMass Φf 1 / n * ∫ g, F g ∂μ := by
  unfold rsRes
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hF.kf, hdet] with g hk hd
  rw [eisResidue_eq hn, finMass_Kf hn Φf hk, hd]
  simp only [inv_one, ofReal_one, mul_one]
  ring

end Selberg.Automorphic.RSGlobal
