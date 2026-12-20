module

public import SelbergOrthogonality.Automorphic.RS.C1Exact

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped SchwartzMap ComplexOrder ENNReal ComplexConjugate
open Selberg.Automorphic.Arch (rsArch iwPt iwMeas lastRowE rhoB continuous_iwPt expDiag)
open Selberg.Automorphic.Measure (Ksub haarK)

namespace Selberg.Automorphic.RS

section K0

variable {r : ℕ}

def kirQ (W : GL (Fin (r + 1)) ℝ → ℂ) (k : Ksub (r + 1)) : ℝ≥0∞ :=
  ∫⁻ q, ‖W (Arch.blkGL r 1 (iwPt q) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂iwMeas r

def rayQ (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) (k : Ksub (r + 1)) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
    ENNReal.ofReal (Real.exp ((r + 1) * t))

theorem measurable_wgt {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) {g : X → GL (Fin (r + 1)) ℝ}
    (hg : Continuous g) {a : X → Fin r → ℝ} (ha : Continuous a) :
    Measurable fun x => ‖W (g x)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB (a x))) :=
  ((hW.comp hg).enorm.measurable.pow_const 2).mul (ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp ((Arch.continuous_rhoB r).comp ha).neg)).measurable

theorem measurable_rayQ {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ : Continuous Φ) :
    Measurable (rayQ Φ) := by
  have : Measurable fun z : Ksub (r + 1) × ℝ =>
      ‖Φ (Real.exp z.2 • lastRowE (z.1 : GL (Fin (r + 1)) ℝ))‖ₑ *
        ENNReal.ofReal (Real.exp ((r + 1) * z.2)) :=
    (hΦ.comp ((Real.continuous_exp.comp continuous_snd).smul
      (continuous_lastRowE.comp (continuous_subtype_val.comp continuous_fst)))).enorm.measurable.mul
      (ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).measurable
  exact this.lintegral_prod_right'

theorem lastRowE_blk_mul (q : GL (Fin r) ℝ) (g : GL (Fin (r + 1)) ℝ) :
    lastRowE (Arch.blkGL r 1 q * g) = lastRowE g :=
  congrArg (WithLp.toLp 2) (Arch.Mackey.lastRow_blk_mul q g)

theorem rayQ_blkK (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) (c : Ksub r) (k : Ksub (r + 1)) :
    rayQ Φ (blkK c * k) = rayQ Φ k := by
  unfold rayQ
  rw [show ((blkK c * k : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ) =
    Arch.blkGL r 1 (c : GL (Fin r) ℝ) * k from rfl, lastRowE_blk_mul]

theorem kirQ_eq_avg {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) (k : Ksub (r + 1)) :
    kirQ W k = ∫⁻ k' : Ksub r, ∫⁻ a : Fin r → ℝ, ‖W (Arch.blkGL r 1 (expDiag a) * (blkK k' * k))‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB a)) ∂volume ∂haarK r := by
  unfold kirQ
  have hm4 : Measurable fun q : (Fin r → ℝ) × Ksub r =>
      ‖W (Arch.blkGL r 1 (iwPt q) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB q.1)) :=
    measurable_wgt hW (((Arch.continuous_blkGL r 1).comp (continuous_iwPt r)).mul continuous_const)
      continuous_fst
  rw [show iwMeas r = (volume : Measure (Fin r → ℝ)).prod (haarK r) from rfl,
    lintegral_prod_symm _ hm4.aemeasurable]
  refine lintegral_congr fun k' => lintegral_congr fun a => ?_
  simp only [blkK, iwPt, map_mul, mul_assoc]

theorem lintegral_archF_eq {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) (hcen : CenUnit W)
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ : Continuous Φ) :
    ∫⁻ p, ‖archF W Φ 1 p‖ₑ ∂iwMeas (r + 1) = ∫⁻ k, kirQ W k * rayQ Φ k ∂haarK (r + 1) := by
  set G : Ksub (r + 1) → (Fin r → ℝ) → ℝ≥0∞ := fun k a =>
    ‖W (Arch.blkGL r 1 (expDiag a) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB a)) with hG
  have hcE : Continuous fun a : Fin r → ℝ => Arch.blkGL r 1 (expDiag a) :=
    (Arch.continuous_blkGL r 1).comp (Arch.continuous_expDiag r)
  have hFc : Continuous fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) => ‖archF W Φ 1 p‖ₑ :=
    (continuous_archF hW hΦ 1).enorm
  have hRm := measurable_rayQ hΦ
  have hfm : Measurable fun k : Ksub (r + 1) => ∫⁻ a, G k a := by
    have : Measurable fun z : Ksub (r + 1) × (Fin r → ℝ) => G z.1 z.2 :=
      measurable_wgt hW ((hcE.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst))
        continuous_snd
    exact this.lintegral_prod_right'
  have step2 : ∀ k : Ksub (r + 1), ∫⁻ x, ‖archF W Φ 1 (x, k)‖ₑ = (∫⁻ a, G k a) * rayQ Φ k := by
    intro k
    have hYm : Measurable fun t : ℝ => ‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
        ENNReal.ofReal (Real.exp ((r + 1) * t)) :=
      ((hΦ.comp (Real.continuous_exp.smul continuous_const)).enorm).measurable.mul
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
          continuous_id))).measurable
    rw [lintegral_shear (F := fun x => ‖archF W Φ 1 (x, k)‖ₑ)
      (hFc.comp (continuous_id.prodMk continuous_const)).measurable]
    simp only [enorm_archF_shear hcen]
    calc ∫⁻ t : ℝ, ∫⁻ a : Fin r → ℝ, G k a * (‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
          ENNReal.ofReal (Real.exp ((r + 1) * t)))
        = ∫⁻ t : ℝ, (∫⁻ a, G k a) * (‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
          ENNReal.ofReal (Real.exp ((r + 1) * t))) :=
          lintegral_congr fun t =>
            lintegral_mul_const' _ _ (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top)
      _ = (∫⁻ a, G k a) * rayQ Φ k := lintegral_const_mul _ hYm
  have hcKs : Continuous (blkK (r := r)) :=
    ((Arch.continuous_blkGL r 1).comp continuous_subtype_val).subtype_mk _
  have hjm : Measurable fun z : Ksub r × Ksub (r + 1) => (∫⁻ a, G (blkK z.1 * z.2) a) * rayQ Φ z.2 :=
    (hfm.comp ((hcKs.comp continuous_fst).mul continuous_snd).measurable).mul
      (hRm.comp measurable_snd)
  have hiw : iwMeas (r + 1) = (volume : Measure (Fin (r + 1) → ℝ)).prod (haarK (r + 1)) := rfl
  calc ∫⁻ p, ‖archF W Φ 1 p‖ₑ ∂iwMeas (r + 1)
      = ∫⁻ k, ∫⁻ x, ‖archF W Φ 1 (x, k)‖ₑ ∂volume ∂haarK (r + 1) := by
        rw [hiw, lintegral_prod_symm _ hFc.aemeasurable]
    _ = ∫⁻ k, (∫⁻ a, G k a) * rayQ Φ k ∂haarK (r + 1) := lintegral_congr step2
    _ = ∫⁻ k' : Ksub r, ∫⁻ k, (∫⁻ a, G k a) * rayQ Φ k ∂haarK (r + 1) ∂haarK r := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k' : Ksub r, ∫⁻ k, (∫⁻ a, G (blkK k' * k) a) * rayQ Φ k ∂haarK (r + 1) ∂haarK r := by
        refine lintegral_congr fun k' => ?_
        rw [← lintegral_mul_left_eq_self _ (blkK k')]
        exact lintegral_congr fun k => by rw [rayQ_blkK]
    _ = ∫⁻ k, ∫⁻ k' : Ksub r, (∫⁻ a, G (blkK k' * k) a) * rayQ Φ k ∂haarK r ∂haarK (r + 1) :=
        lintegral_lintegral_swap hjm.aemeasurable
    _ = ∫⁻ k, kirQ W k * rayQ Φ k ∂haarK (r + 1) := by
        refine lintegral_congr fun k => ?_
        have hm : Measurable fun k' : Ksub r => ∫⁻ a, G (blkK k' * k) a :=
          hfm.comp (hcKs.mul continuous_const).measurable
        rw [lintegral_mul_const _ hm, kirQ_eq_avg hW]
        rfl

theorem rsArch_one_eq {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) (hcen : CenUnit W)
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ : Continuous Φ) (hΦ0 : ∀ x, 0 ≤ Φ x) :
    rsArch r 1 W W Φ = (((∫⁻ k, kirQ W k * rayQ Φ k ∂haarK (r + 1)).toReal : ℝ) : ℂ) := by
  have h0 : ∀ p, archF W Φ 1 p = ((‖archF W Φ 1 p‖ : ℝ) : ℂ) := fun p => by
    have h := archF_nonneg (W := W) hΦ0 1 p
    rw [Complex.ofReal_one] at h
    exact Complex.eq_coe_norm_of_nonneg h
  rw [rsArch_eq_archF, ← lintegral_archF_eq hW hcen hΦ, integral_congr_ae (ae_of_all _ h0),
    integral_complex_ofReal,
    integral_norm_eq_lintegral_enorm (continuous_archF hW hΦ 1).aestronglyMeasurable]

theorem exists_schwartz_ball {m : ℕ} (c : Eisenstein.Euc m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : 𝓢(Eisenstein.Euc m, ℂ), (∀ x, 0 ≤ Φ x) ∧ (∀ x, Φ x ≠ 0 ↔ dist x c < δ) ∧
      ∫ v, Φ v = 1 := by
  let f : ContDiffBump c := ⟨δ / 2, δ, by positivity, by linarith⟩
  let F : Eisenstein.Euc m → ℂ := fun x => ((f.normed volume x : ℝ) : ℂ)
  have h1 : HasCompactSupport F := f.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F :=
    Complex.ofRealCLM.contDiff.comp f.contDiff_normed
  refine ⟨h1.toSchwartzMap h2, fun x => ?_, fun x => ?_, ?_⟩
  · change 0 ≤ F x
    exact Complex.zero_le_real.mpr (f.nonneg_normed x)
  · change F x ≠ 0 ↔ _
    rw [Ne, Complex.ofReal_eq_zero, ← Ne, ← Function.mem_support, f.support_normed_eq]
    exact Metric.mem_ball
  · change ∫ v, F v = 1
    simp only [F]
    rw [integral_complex_ofReal, f.integral_normed, Complex.ofReal_one]

theorem dist_le_two_mul {u e : EuclideanSpace ℝ (Fin (r + 1))} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (t : ℝ) : dist u e ≤ 2 * dist (Real.exp t • u) e := by
  have h1 : dist u (Real.exp t • u) = |1 - Real.exp t| := by
    rw [dist_eq_norm, show u - Real.exp t • u = (1 - Real.exp t) • u by rw [sub_smul, one_smul],
      norm_smul, hu, mul_one, Real.norm_eq_abs]
  have h2 : |1 - Real.exp t| ≤ dist (Real.exp t • u) e := by
    have := abs_norm_sub_norm_le (Real.exp t • u) e
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), he,
      abs_sub_comm] at this
    rwa [dist_eq_norm]
  linarith [dist_triangle u (Real.exp t • u) e]

theorem mackeyLastRow_one :
    Arch.Mackey.lastRow (1 : GL (Fin (r + 1)) ℝ) = Arch.Mackey.eL := by
  funext j
  simp only [Arch.Mackey.lastRow, Arch.Mackey.eL, Units.val_one, Matrix.one_apply,
    Pi.single_apply, eq_comm]

theorem conc_pos {h : Ksub (r + 1) → ℝ} (hc : Continuous h) (hinv : ∀ c k, h (blkK c * k) = h k)
    (hI : ∀ Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ), (∀ x, 0 ≤ Φ x) → ∫ v, Φ v = 1 →
      ∫ k, h k * (rayQ Φ k).toReal ∂haarK (r + 1) = 0) : ¬ 0 < h 1 := by
  intro h1
  set ε := h 1 / 2 with hε
  set e : EuclideanSpace ℝ (Fin (r + 1)) := lastRowE (1 : GL (Fin (r + 1)) ℝ) with hedef
  set f : Ksub (r + 1) → ℝ := fun k => dist (lastRowE (k : GL (Fin (r + 1)) ℝ)) e with hfdef
  have hfc : Continuous f := (continuous_lastRowE.comp continuous_subtype_val).dist continuous_const
  set C := {k : Ksub (r + 1) | h k ≤ ε} with hCdef
  have hCc : IsCompact C := (isClosed_le hc continuous_const).isCompact
  have he1 : ‖e‖ = 1 := norm_lastRowE_of_mem (one_mem (Ksub (r + 1)))
  have hpos : ∀ k ∈ C, 0 < f k := by
    intro k hk
    refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
    have he : lastRowE (k : GL (Fin (r + 1)) ℝ) = e := dist_eq_zero.mp h0.symm
    have hl : Arch.Mackey.lastRow (k : GL (Fin (r + 1)) ℝ) = Arch.Mackey.eL := by
      rw [← mackeyLastRow_one]
      exact congrArg WithLp.ofLp he
    obtain ⟨c, hcK⟩ := Arch.Mackey.exists_blk k hl
    have hb : (blkK c : Ksub (r + 1)) = Arch.Mackey.blkK c := Subtype.ext rfl
    have hk1 : h k = h 1 := by
      rw [← hcK, ← hb, ← mul_one (blkK c), hinv]
    have : h k ≤ h 1 / 2 := hk
    linarith
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ k ∈ C, δ ≤ f k := by
    rcases C.eq_empty_or_nonempty with hC0 | hne
    · exact ⟨1, one_pos, fun k hk => by rw [hC0] at hk; exact absurd hk (Set.notMem_empty k)⟩
    · obtain ⟨k₀, hk₀, hmin⟩ := hCc.exists_isMinOn hne hfc.continuousOn
      exact ⟨f k₀, hpos k₀ hk₀, fun k hk => hmin hk⟩
  obtain ⟨Φ, hΦ0, hΦs, hΦ1⟩ := exists_schwartz_ball e (half_pos hδ)
  have hΦc : Continuous fun x => Φ x := Φ.continuous
  have hsupp : ∀ k, rayQ Φ k ≠ 0 → f k < δ := by
    intro k hk
    by_contra hge
    push Not at hge
    apply hk
    unfold rayQ
    have hz : ∀ t : ℝ, Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ)) = 0 := by
      intro t
      by_contra hne
      have h2 := (hΦs _).mp hne
      have h3 := dist_le_two_mul (norm_lastRowE_of_mem k.2) he1 t
      have : f k = dist (lastRowE (k : GL (Fin (r + 1)) ℝ)) e := rfl
      linarith
    simp [hz]
  have hge : ∀ k, ε * (rayQ Φ k).toReal ≤ h k * (rayQ Φ k).toReal := by
    intro k
    by_cases h0 : rayQ Φ k = 0
    · simp [h0]
    · have hk : k ∉ C := fun hk => absurd (hsupp k h0) (not_lt.mpr (hδC k hk))
      have : ε < h k := lt_of_not_ge hk
      exact mul_le_mul_of_nonneg_right this.le ENNReal.toReal_nonneg
  obtain ⟨A, hA, hAb⟩ := exists_schwartz_ray Φ
  have hrb : ∀ k, rayQ Φ k ≤ A := fun k => hAb _ (norm_lastRowE_of_mem k.2)
  have hRm := measurable_rayQ hΦc
  have hRi : Integrable (fun k => (rayQ Φ k).toReal) (haarK (r + 1)) :=
    Integrable.of_bound hRm.ennreal_toReal.aestronglyMeasurable A.toReal
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hA (hrb k))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hHi : Integrable (fun k => h k * (rayQ Φ k).toReal) (haarK (r + 1)) :=
    hRi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun k => hM k (Set.mem_univ k))
  have hle := integral_mono (hRi.const_mul ε) hHi hge
  rw [hI Φ hΦ0 hΦ1, integral_const_mul] at hle
  have hO : IsOpen {k : Ksub (r + 1) | f k < δ / 2} := isOpen_lt hfc continuous_const
  have h1O : (1 : Ksub (r + 1)) ∈ {k : Ksub (r + 1) | f k < δ / 2} := by
    show dist (lastRowE ((1 : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ)) e < δ / 2
    rw [OneMemClass.coe_one, dist_self]
    exact half_pos hδ
  have hsub : {k : Ksub (r + 1) | f k < δ / 2} ⊆ Function.support (rayQ Φ) := by
    intro k hk
    rw [Function.mem_support]
    unfold rayQ
    set u := lastRowE (k : GL (Fin (r + 1)) ℝ)
    have hgm : Measurable fun t : ℝ => ‖Φ (Real.exp t • u)‖ₑ *
        ENNReal.ofReal (Real.exp ((r + 1) * t)) :=
      ((hΦc.comp (Real.continuous_exp.smul continuous_const)).enorm).measurable.mul
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
          continuous_id))).measurable
    rw [← pos_iff_ne_zero, lintegral_pos_iff_support hgm]
    have hsub' : {t : ℝ | Φ (Real.exp t • u) ≠ 0} ⊆ Function.support fun t : ℝ =>
        ‖Φ (Real.exp t • u)‖ₑ * ENNReal.ofReal (Real.exp ((r + 1) * t)) := fun t ht =>
      mul_ne_zero (enorm_ne_zero.mpr ht) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hop : IsOpen {t : ℝ | Φ (Real.exp t • u) ≠ 0} :=
      isOpen_ne_fun (hΦc.comp (Real.continuous_exp.smul continuous_const)) continuous_const
    have h0 : (0 : ℝ) ∈ {t : ℝ | Φ (Real.exp t • u) ≠ 0} := by
      show Φ (Real.exp 0 • u) ≠ 0
      rw [Real.exp_zero, one_smul, hΦs]
      exact hk
    exact (hop.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono hsub')
  have hRpos : 0 < ∫ k, (rayQ Φ k).toReal ∂haarK (r + 1) := by
    rw [integral_toReal hRm.aemeasurable (ae_of_all _ fun k => (hrb k).trans_lt hA.lt_top)]
    refine ENNReal.toReal_pos ?_ ?_
    · exact ((lintegral_pos_iff_support hRm).mpr
        ((hO.measure_pos _ ⟨1, h1O⟩).trans_le (measure_mono hsub))).ne'
    · refine ne_top_of_le_ne_top ?_ (lintegral_mono hrb)
      rw [lintegral_const, measure_univ, mul_one]
      exact hA
  have : 0 < ε * ∫ k, (rayQ Φ k).toReal ∂haarK (r + 1) := mul_pos (half_pos h1) hRpos
  linarith

theorem conc_zero {h : Ksub (r + 1) → ℝ} (hc : Continuous h) (hinv : ∀ c k, h (blkK c * k) = h k)
    (hI : ∀ Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ), (∀ x, 0 ≤ Φ x) → ∫ v, Φ v = 1 →
      ∫ k, h k * (rayQ Φ k).toReal ∂haarK (r + 1) = 0) : h 1 = 0 := by
  rcases lt_trichotomy (h 1) 0 with hl | he | hg
  · exfalso
    refine conc_pos (h := fun k => -h k) hc.neg (fun c k => by simp only [hinv]) (fun Φ hΦ0 hΦ1 => ?_)
      (by simpa using hl)
    simp only [neg_mul, integral_neg, hI Φ hΦ0 hΦ1, neg_zero]
  · exact he
  · exact absurd hg (conc_pos hc hinv hI)

theorem ratio_of_res {I₁ I₂ A₁ A₂ L : ℝ → ℂ} {R₁ R₂ a₁ a₂ : ℂ}
    (h1 : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * I₁ σ) (𝓝[>] 1) (𝓝 R₁))
    (h2 : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * I₂ σ) (𝓝[>] 1) (𝓝 R₂))
    (hA1 : Tendsto A₁ (𝓝[>] 1) (𝓝 a₁)) (hA2 : Tendsto A₂ (𝓝[>] 1) (𝓝 a₂))
    (hf : ∀ᶠ σ : ℝ in 𝓝[>] 1, I₁ σ = L σ * A₁ σ ∧ I₂ σ = L σ * A₂ σ) : R₁ * a₂ = R₂ * a₁ := by
  refine tendsto_nhds_unique ((h1.mul hA2).congr' ?_) (h2.mul hA1)
  filter_upwards [hf] with σ hσ
  rw [hσ.1, hσ.2]
  ring

end K0

section K0Main

open Selberg.Automorphic.Cusp Selberg.Automorphic.Local Selberg.Automorphic.Reduce

variable {r : ℕ}

def wOne (Z : AdelicGL (r + 1) → ℂ) : GL (Fin (r + 1)) ℝ → ℂ := fun y => whit Z (y, 1)

end K0Main

end Selberg.Automorphic.RS
