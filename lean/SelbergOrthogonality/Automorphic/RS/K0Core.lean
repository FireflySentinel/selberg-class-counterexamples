module

public import SelbergOrthogonality.Automorphic.RS.C1K0
public import SelbergOrthogonality.Automorphic.RS.KirAssemble

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped SchwartzMap ComplexOrder ENNReal ComplexConjugate
open Selberg.Automorphic.Arch (rsArch iwPt iwMeas lastRowE rhoB continuous_iwPt expDiag)
open Selberg.Automorphic.Measure (Ksub haarK)

namespace Selberg.Automorphic.RS

section Trans

open Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp

variable {n : ℕ}

theorem act_smul' (c : ℂ) (P : List (Cusp.Idx n) →₀ ℂ) (f : Fn n) : wact (c • P) f = c • wact P f := by
  unfold wact
  rw [Finsupp.sum_smul_index (h := fun b d => d • bword b f) (fun _ => zero_smul ℂ _), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [mul_smul]

theorem bword_rightReal (g : GL (Fin n) ℝ) {φ : Fn n} (hφ : RealSmooth φ) :
    ∀ b : List (Cusp.Idx n), ∃ P : List (Cusp.Idx n) →₀ ℂ,
      bword b (Selberg.rightReal g φ) = Selberg.rightReal g (wact P φ)
  | [] => ⟨Finsupp.single [] 1, by rw [act_single, one_smul]; rfl⟩
  | e :: b => by
    obtain ⟨P, hP⟩ := bword_rightReal g hφ b
    refine ⟨∑ e' : Cusp.Idx n, (((((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.single e.1 e.2 (1 : ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)) e'.1 e'.2 : ℝ) : ℂ) •
        P.mapDomain (e' :: ·), ?_⟩
    rw [bword_cons, hP, RSGlobal.lieDeriv_rightReal, lieDeriv_expand' (realSmooth_act P hφ),
      act_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [act_smul', ← lieDeriv_act e' P hφ]
    rfl

theorem umg_rightReal (g : GL (Fin n) ℝ) {φ : Fn n} (hφ : RealSmooth φ)
    {h : GL (Fin n) FiniteAdeles} {N : ℕ}
    (hU : ∀ b : List (Cusp.Idx n), ∃ C : ℝ, ∀ y : GL (Fin n) ℝ, ‖bword b φ (y, h)‖ ≤ C * realHeight y ^ N) :
    ∀ b : List (Cusp.Idx n), ∃ C : ℝ, ∀ y : GL (Fin n) ℝ,
      ‖bword b (Selberg.rightReal g φ) (y, h)‖ ≤ C * realHeight y ^ N := by
  intro b
  obtain ⟨P, hP⟩ := bword_rightReal g hφ b
  choose C hC using hU
  refine ⟨(∑ b' ∈ P.support, ‖P b'‖ * max (C b') 0) * realHeight g ^ N, fun y => ?_⟩
  rw [hP]
  show ‖wact P φ (y * g, h)‖ ≤ _
  rw [act_eq, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun b' _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  have hy := one_le_realHeight y
  have hg := one_le_realHeight g
  have h2 : realHeight (y * g) ^ N ≤ (realHeight y * realHeight g) ^ N :=
    pow_le_pow_left₀ (le_trans zero_le_one (one_le_realHeight (y * g))) (realHeight_mul_le y g) N
  have h1 : ‖bword b' φ (y * g, h)‖ ≤ max (C b') 0 * (realHeight y * realHeight g) ^ N :=
    (hC b' (y * g)).trans (mul_le_mul (le_max_left _ _) h2 (pow_nonneg (le_trans zero_le_one (one_le_realHeight (y * g))) _)
      (le_max_right _ _))
  calc ‖P b'‖ * ‖bword b' φ (y * g, h)‖
      ≤ ‖P b'‖ * (max (C b') 0 * (realHeight y * realHeight g) ^ N) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖P b'‖ * max (C b') 0 * realHeight g ^ N * realHeight y ^ N := by ring

theorem siegelRapid_of_decay {φ φ' : Fn n} (hφ : RSGlobal.IsSmoothAuto φ)
    (hφ' : RSGlobal.IsSmoothAuto φ')
    (hdec : ∀ (h : GL (Fin n) FiniteAdeles) (M : ℕ), ∃ C : ℝ, ∀ y ∈ siegel n,
      |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 → ‖φ (y, h)‖ * realHeight y ^ M ≤ C) :
    RSGlobal.SiegelRapid fun g => φ g * starRingEnd ℂ (φ' g) := by
  obtain ⟨U, hUo, hU⟩ := hφ.locallyConstant
  obtain ⟨U', hUo', hU'⟩ := hφ'.locallyConstant
  refine RSGlobal.siegelRapid_of_uniform ?_ ?_
  · obtain ⟨t, ht⟩ := Cusp.isCompact_Kf.elim_finite_subcover
      (fun i : GL (Fin n) FiniteAdeles =>
        (fun g => i⁻¹ * g) ⁻¹' ((U ⊓ U' : Subgroup _) : Set (GL (Fin n) FiniteAdeles)))
      (fun i => (hUo.inter hUo').preimage (by fun_prop))
      (fun k _ => mem_iUnion.mpr ⟨k, by
        show k⁻¹ * k ∈ U ⊓ U'
        rw [inv_mul_cancel]
        exact (U ⊓ U').one_mem⟩)
    refine ⟨t, fun k hk => ?_⟩
    obtain ⟨i, hi, hki⟩ := mem_iUnion₂.mp (ht hk)
    refine ⟨i, hi, fun g => ?_⟩
    have e1 := congrFun (hU _ (Subgroup.mem_inf.mp hki).1) (g, i)
    have e2 := congrFun (hU' _ (Subgroup.mem_inf.mp hki).2) (g, i)
    simp only [rightFinite, mul_inv_cancel_left] at e1 e2
    rw [e1, e2]
  · intro h K
    obtain ⟨C₁, N, h₁⟩ := hφ'.moderate h
    obtain ⟨C, hC⟩ := hdec h (K + N)
    refine ⟨max C 0 * max C₁ 0, fun y hy hdet => ?_⟩
    have hb := hC y hy hdet
    have hHy : 0 ≤ realHeight y := by linarith [one_le_realHeight y]
    rw [norm_mul, Complex.norm_conj, pow_add] at *
    calc ‖φ (y, h)‖ * ‖φ' (y, h)‖ * realHeight y ^ K
        = (‖φ (y, h)‖ * (realHeight y ^ K * realHeight y ^ N)) *
            (‖φ' (y, h)‖ / realHeight y ^ N) := by
          have : realHeight y ^ N ≠ 0 := pow_ne_zero _ (by linarith [one_le_realHeight y])
          field_simp
      _ ≤ max C 0 * max C₁ 0 := by
          refine mul_le_mul (hb.trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
          rw [div_le_iff₀ (pow_pos (by linarith [one_le_realHeight y]) N)]
          exact (h₁ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hHy _))

theorem admissible_rightReal {V W' : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W') (hn : 2 ≤ n)
    {φ : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (g : GL (Fin n) ℝ) :
    RSGlobal.Admissible (Measure.rsMeasure n) fun x =>
      Selberg.rightReal g φ x * starRingEnd ℂ (Selberg.rightReal g φ x) := by
  have hA := hVW.1 φ hφ
  have hS : RSGlobal.IsSmoothAuto (Selberg.rightReal g φ) := hA.toSmoothAuto.rightReal g
  have hW : WhitOK (Selberg.rightReal g φ) := hA.whitOK.rightReal g
  have hcg : IsCuspForm (Selberg.rightReal g φ) := fun a ha han => by
    rw [ct_rightReal (hA.whitOK.nice a) g, hc a ha han]
    rfl
  have hdec : ∀ (h : GL (Fin n) FiniteAdeles) (M : ℕ), ∃ C : ℝ, ∀ y ∈ siegel n,
      |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 → ‖Selberg.rightReal g φ (y, h)‖ * realHeight y ^ M ≤ C := by
    intro h M
    obtain ⟨hAll, ⟨_, hK, hL⟩, _⟩ := hVW
    obtain ⟨N, hN⟩ := umg hn hAll hK hL hφ h
    have hU := umg_rightReal g hA.realSmooth hN
    obtain ⟨C, hC⟩ := decay_det_of hn (φ := Selberg.rightReal g φ) (h := h)
      ⟨N, fun a ha han m => cusp_decay hS.realSmooth ha han (fun h' => hW.per a h') (hcg a ha han) h
        hU m⟩ (r := 1) one_pos M
    exact ⟨C, fun y hy hdet => hC y hy (by rw [hdet]; norm_num) hdet.le⟩
  have hcont := RSGlobal.continuous_of_isSmoothAuto hS
  exact RSGlobal.admissible_rsMeasure (hcont.mul (Complex.continuous_conj.comp hcont)).measurable
    (siegelRapid_of_decay hS hS hdec)

theorem rs_residue_pair {V W' : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W') (hn : 2 ≤ n)
    {x b : Fn n} (hx : x ∈ V) (hc : IsCuspForm x) (hb : RSGlobal.IsSmoothAuto b)
    (Φ : 𝓢(Eisenstein.Euc n, ℂ)) (Φf : Eisenstein.FinSB n) :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) *
        RSGlobal.rsInt (Measure.rsMeasure n) (fun g => x g * starRingEnd ℂ (b g)) Φ Φf σ)
      (𝓝[>] 1) (𝓝 ((∫ v, Φ v) * Eisenstein.finMass Φf 1 / n *
        ∫ g, x g * starRingEnd ℂ (b g) ∂Measure.rsMeasure n)) := by
  have h := (RSGlobal.rs_global hVW hn hx hc hb Φ Φf).2.2
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro e
      have : σ = 1 := by exact_mod_cast (Set.mem_singleton_iff.mp e)
      exact (ne_of_gt (show (1 : ℝ) < σ from hσ)) this
  exact h.comp hof

end Trans

section Pol

theorem pol_id (u v : ℂ) : u * starRingEnd ℂ v = 1 / 4 * ((u + 1 * v) * starRingEnd ℂ (u + 1 * v) -
    (u + -1 * v) * starRingEnd ℂ (u + -1 * v) + Complex.I * ((u + Complex.I * v) *
      starRingEnd ℂ (u + Complex.I * v)) - Complex.I * ((u + -Complex.I * v) *
        starRingEnd ℂ (u + -Complex.I * v))) := by
  simp only [map_add, map_mul, map_neg, map_one, Complex.conj_I]
  linear_combination (1 / 2 * u * starRingEnd ℂ v - 1 / 2 * v * starRingEnd ℂ u) * Complex.I_sq

theorem integral_pol {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : ℂ → X → ℂ) {G : X → ℂ}
    (hG : ∀ x, G x = 1 / 4 * (F 1 x - F (-1) x + Complex.I * F Complex.I x -
      Complex.I * F (-Complex.I) x))
    (h1 : Integrable (F 1) μ) (h2 : Integrable (F (-1)) μ) (h3 : Integrable (F Complex.I) μ)
    (h4 : Integrable (F (-Complex.I)) μ) :
    ∫ x, G x ∂μ = 1 / 4 * (∫ x, F 1 x ∂μ - ∫ x, F (-1) x ∂μ + Complex.I * ∫ x, F Complex.I x ∂μ -
      Complex.I * ∫ x, F (-Complex.I) x ∂μ) := by
  have hA : Integrable (fun x => F 1 x - F (-1) x) μ := h1.sub h2
  have hB : Integrable (fun x => Complex.I * F Complex.I x) μ := h3.const_mul _
  have hC : Integrable (fun x => F 1 x - F (-1) x + Complex.I * F Complex.I x) μ := hA.add hB
  have hD : Integrable (fun x => Complex.I * F (-Complex.I) x) μ := h4.const_mul _
  rw [integral_congr_ae (ae_of_all _ hG), integral_const_mul, integral_sub hC hD, integral_add hA hB,
    integral_sub h1 h2, integral_const_mul, integral_const_mul]

end Pol

section ArchPair

variable {r : ℕ}

theorem norm_archF_eq (U : GL (Fin (r + 1)) ℝ → ℂ) (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) (s : ℂ)
    (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) :
    ‖archF U Φ s p‖ = ‖U (iwPt p)‖ ^ 2 * (‖Φ (lastRowE (iwPt p))‖ *
      ‖Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))‖) := by
  simp only [archF, norm_mul, Complex.norm_conj]
  ring

theorem integrable_archF_add {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ : Continuous Φ) {s : ℂ}
    (h : Integrable (archF W Φ s) (iwMeas (r + 1))) (h' : Integrable (archF W' Φ s) (iwMeas (r + 1)))
    (c : ℂ) : Integrable (archF (W + c • W') Φ s) (iwMeas (r + 1)) := by
  refine Integrable.mono' ((h.norm.const_mul 2).add (h'.norm.const_mul (2 * ‖c‖ ^ 2)))
    (continuous_archF (hW.add (hW'.const_smul c)) hΦ _).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  show _ ≤ 2 * ‖archF W Φ s p‖ + 2 * ‖c‖ ^ 2 * ‖archF W' Φ s p‖
  rw [norm_archF_eq, norm_archF_eq, norm_archF_eq]
  set A := ‖Φ (lastRowE (iwPt p))‖ * ‖Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))‖
  have hA : 0 ≤ A := by positivity
  have hu : ‖(W + c • W') (iwPt p)‖ ≤ ‖W (iwPt p)‖ + ‖c‖ * ‖W' (iwPt p)‖ := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← norm_mul]
    exact norm_add_le _ _
  have h0 := norm_nonneg ((W + c • W') (iwPt p))
  have hu2 : ‖(W + c • W') (iwPt p)‖ ^ 2 ≤ 2 * ‖W (iwPt p)‖ ^ 2 + 2 * ‖c‖ ^ 2 * ‖W' (iwPt p)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖W (iwPt p)‖ - ‖c‖ * ‖W' (iwPt p)‖), norm_nonneg (W (iwPt p)),
      norm_nonneg c, norm_nonneg (W' (iwPt p))]
  nlinarith [mul_le_mul_of_nonneg_right hu2 hA]

theorem integrable_archF_mid {U : GL (Fin (r + 1)) ℝ → ℂ} (hU : Continuous U)
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ : Continuous Φ) {σ₀ : ℝ}
    (h1 : Integrable (archF U Φ 1) (iwMeas (r + 1))) (h0 : Integrable (archF U Φ σ₀) (iwMeas (r + 1)))
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ : σ ≤ σ₀) : Integrable (archF U Φ σ) (iwMeas (r + 1)) := by
  refine Integrable.mono' (h1.norm.add h0.norm) (continuous_archF hU hΦ _).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  show _ ≤ ‖archF U Φ 1 p‖ + ‖archF U Φ σ₀ p‖
  have e1 := norm_archF (W := U) (Φ := Φ) 1 p
  rw [Complex.ofReal_one] at e1
  rw [norm_archF, e1, norm_archF]
  have hb := exp_mul_le_add hσ1 hσ (x := ∑ i, p.1 i) (rhoB p.1)
  have ha : 0 ≤ ‖U (iwPt p)‖ ^ 2 * ‖Φ (lastRowE (iwPt p))‖ := by positivity
  nlinarith

theorem rsArch_polar {W W' : GL (Fin (r + 1)) ℝ → ℂ} (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) (s : ℂ)
    (h : ∀ c : ℂ, Integrable (archF (W + c • W') Φ s) (iwMeas (r + 1))) :
    rsArch r s W W' Φ = 1 / 4 * (rsArch r s (W + (1 : ℂ) • W') (W + (1 : ℂ) • W') Φ -
      rsArch r s (W + (-1 : ℂ) • W') (W + (-1 : ℂ) • W') Φ +
        Complex.I * rsArch r s (W + Complex.I • W') (W + Complex.I • W') Φ -
          Complex.I * rsArch r s (W + (-Complex.I) • W') (W + (-Complex.I) • W') Φ) := by
  refine integral_pol (fun c => archF (W + c • W') Φ s) (fun p => ?_) (h 1) (h (-1)) (h _) (h _)
  simp only [archF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (Φ (lastRowE (iwPt p)) * Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))) *
    pol_id (W (iwPt p)) (W' (iwPt p))

theorem rsArch_pair_tendsto {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ : Continuous Φ)
    (h1 : Integrable (archF W Φ 1) (iwMeas (r + 1))) (h1' : Integrable (archF W' Φ 1) (iwMeas (r + 1)))
    {σ₀ : ℝ} (hσ₀ : 1 < σ₀) (h0 : Integrable (archF W Φ σ₀) (iwMeas (r + 1)))
    (h0' : Integrable (archF W' Φ σ₀) (iwMeas (r + 1))) :
    Tendsto (fun σ : ℝ => rsArch r σ W W' Φ) (𝓝[>] 1) (𝓝 (rsArch r 1 W W' Φ)) := by
  have hUc : ∀ c : ℂ, Continuous (W + c • W') := fun c => hW.add (hW'.const_smul c)
  have hint : ∀ c : ℂ, ∀ σ : ℝ, 1 ≤ σ → σ ≤ σ₀ → Integrable (archF (W + c • W') Φ σ) (iwMeas (r + 1)) :=
    fun c σ h1σ hσ => integrable_archF_mid (hUc c) hΦ (integrable_archF_add hW hW' hΦ h1 h1' c)
      (integrable_archF_add hW hW' hΦ h0 h0' c) h1σ hσ
  have hint1 : ∀ c : ℂ, Integrable (archF (W + c • W') Φ 1) (iwMeas (r + 1)) := fun c => by
    have := hint c 1 le_rfl hσ₀.le
    rwa [Complex.ofReal_one] at this
  have hT : ∀ c : ℂ, Tendsto (fun σ : ℝ => rsArch r σ (W + c • W') (W + c • W') Φ) (𝓝[>] 1)
      (𝓝 (rsArch r 1 (W + c • W') (W + c • W') Φ)) := fun c =>
    rsArch_tendsto_one' (hUc c) hΦ (hint1 c) hσ₀ (hint c σ₀ hσ₀.le le_rfl)
  rw [rsArch_polar Φ 1 hint1]
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 1, 1 / 4 * (rsArch r σ (W + (1 : ℂ) • W') (W + (1 : ℂ) • W') Φ -
      rsArch r σ (W + (-1 : ℂ) • W') (W + (-1 : ℂ) • W') Φ +
        Complex.I * rsArch r σ (W + Complex.I • W') (W + Complex.I • W') Φ -
          Complex.I * rsArch r σ (W + (-Complex.I) • W') (W + (-Complex.I) • W') Φ) =
        rsArch r σ W W' Φ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hσ₀)] with σ hσ1 hσ2
    exact (rsArch_polar Φ σ fun c => hint c σ (le_of_lt hσ1) (le_of_lt hσ2)).symm
  refine Tendsto.congr' hev ?_
  exact ((((hT 1).sub (hT (-1))).add ((hT Complex.I).const_mul Complex.I)).sub
    ((hT (-Complex.I)).const_mul Complex.I)).const_mul (1 / 4)

theorem integrable_archF_of_bound {U : GL (Fin (r + 1)) ℝ → ℂ} (hU : Continuous U) (hcen : CenUnit U)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin (r + 1)), ℂ)) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hb : ∀ k, kirQ U k ≤ M) :
    Integrable (archF U Φ 1) (iwMeas (r + 1)) := by
  refine ⟨(continuous_archF hU Φ.continuous 1).aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖archF U Φ 1 p‖ₑ ∂iwMeas (r + 1) < ⊤
  obtain ⟨A, hA, hAb⟩ := exists_schwartz_ray Φ
  rw [lintegral_archF_eq hU hcen Φ.continuous]
  calc ∫⁻ k, kirQ U k * rayQ Φ k ∂haarK (r + 1) ≤ ∫⁻ _k, M * A ∂haarK (r + 1) :=
        lintegral_mono fun k => mul_le_mul' (hb k) (hAb _ (norm_lastRowE_of_mem k.2))
    _ = M * A := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.mul_lt_top hM.lt_top hA.lt_top

end ArchPair

section KirC

variable {m : ℕ}

def kv (W : GL (Fin (m + 2)) ℝ → ℂ) (k : Ksub (m + 2)) (p : (Fin (m + 1) → ℝ) × Ksub (m + 1)) : ℂ :=
  W (Arch.blkGL (m + 1) 1 (iwPt p) * k)

def kirC (W W' : GL (Fin (m + 2)) ℝ → ℂ) (k : Ksub (m + 2)) : ℂ :=
  ∫ p, kv W k p * starRingEnd ℂ (kv W' k p) ∂Arch.μK m

def kbox (R : ℕ) : Set ((Fin (m + 1) → ℝ) × Ksub (m + 1)) :=
  (univ.pi fun _ : Fin (m + 1) => Icc (-(R : ℝ)) R) ×ˢ (univ : Set (Ksub (m + 1)))

theorem continuous_kv2 {W : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) :
    Continuous fun z : ((Fin (m + 1) → ℝ) × Ksub (m + 1)) × Ksub (m + 2) => kv W z.2 z.1 :=
  hW.comp (((Arch.continuous_blkGL (m + 1) 1).comp ((continuous_iwPt (m + 1)).comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd))

theorem continuous_kv {W : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (k : Ksub (m + 2)) :
    Continuous (kv W k) :=
  hW.comp (((Arch.continuous_blkGL (m + 1) 1).comp (continuous_iwPt (m + 1))).mul continuous_const)

theorem continuous_kv_k {W : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W)
    (p : (Fin (m + 1) → ℝ) × Ksub (m + 1)) : Continuous fun k : Ksub (m + 2) => kv W k p :=
  hW.comp (continuous_const.mul continuous_subtype_val)

theorem measurable_dens : Measurable fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
    ENNReal.ofReal (Real.exp (-rhoB p.1)) :=
  (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    ((Arch.continuous_rhoB (m + 1)).comp continuous_fst).neg)).measurable

theorem kirQ_eq_μK {W : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (k : Ksub (m + 2)) :
    kirQ W k = ∫⁻ p, ‖kv W k p‖ₑ ^ 2 ∂Arch.μK m := by
  rw [Arch.μK, lintegral_withDensity_eq_lintegral_mul _ measurable_dens
    ((continuous_kv hW k).enorm.measurable.pow_const 2)]
  unfold kirQ
  refine lintegral_congr fun p => ?_
  rw [Pi.mul_apply, mul_comm]
  rfl

theorem kirC_self {W : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (k : Ksub (m + 2)) :
    kirC W W k = ((kirQ W k).toReal : ℂ) := by
  have e : ∀ p, kv W k p * starRingEnd ℂ (kv W k p) = ((‖kv W k p‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hm : AEStronglyMeasurable (fun p => ‖kv W k p‖ ^ 2) (Arch.μK m) :=
    ((continuous_kv hW k).norm.pow 2).aestronglyMeasurable
  have hq : ∫⁻ p, ENNReal.ofReal (‖kv W k p‖ ^ 2) ∂Arch.μK m = ∫⁻ p, ‖kv W k p‖ₑ ^ 2 ∂Arch.μK m :=
    lintegral_congr fun p => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  unfold kirC
  rw [integral_congr_ae (ae_of_all _ e), integral_complex_ofReal,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => by positivity) hm, hq, kirQ_eq_μK hW]

theorem memLp_kv_iff {W : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (k : Ksub (m + 2)) :
    MemLp (kv W k) 2 (Arch.μK m) ↔ kirQ W k ≠ ⊤ := by
  have hm : AEStronglyMeasurable (kv W k) (Arch.μK m) := (continuous_kv hW k).aestronglyMeasurable
  have key := eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := Arch.μK m) (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top hm
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at key
  rw [kirQ_eq_μK hW]
  constructor
  · intro h
    exact (key.mp h).ne
  · intro h
    exact key.mpr h.lt_top

theorem integrable_kv {W W' : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    {k : Ksub (m + 2)} (hk : kirQ W k ≠ ⊤) (hk' : kirQ W' k ≠ ⊤) :
    Integrable (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) (Arch.μK m) :=
  integrable_mul_conj ((memLp_kv_iff hW k).mpr hk) ((memLp_kv_iff hW' k).mpr hk')

theorem kirQ_comb_ne_top {W W' : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    (c : ℂ) {k : Ksub (m + 2)} (hk : kirQ W k ≠ ⊤) (hk' : kirQ W' k ≠ ⊤) :
    kirQ (W + c • W') k ≠ ⊤ := by
  rw [← memLp_kv_iff (hW.add (hW'.const_smul c))]
  exact ((memLp_kv_iff hW k).mpr hk).add (((memLp_kv_iff hW' k).mpr hk').const_smul c)

theorem kirC_polar {W W' : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    {k : Ksub (m + 2)} (hk : kirQ W k ≠ ⊤) (hk' : kirQ W' k ≠ ⊤) :
    kirC W W' k = 1 / 4 * (kirC (W + (1 : ℂ) • W') (W + (1 : ℂ) • W') k -
      kirC (W + (-1 : ℂ) • W') (W + (-1 : ℂ) • W') k +
        Complex.I * kirC (W + Complex.I • W') (W + Complex.I • W') k -
          Complex.I * kirC (W + (-Complex.I) • W') (W + (-Complex.I) • W') k) := by
  have hI : ∀ c : ℂ, Integrable (fun p => kv (W + c • W') k p *
      starRingEnd ℂ (kv (W + c • W') k p)) (Arch.μK m) := fun c =>
    integrable_kv (hW.add (hW'.const_smul c)) (hW.add (hW'.const_smul c))
      (kirQ_comb_ne_top hW hW' c hk hk') (kirQ_comb_ne_top hW hW' c hk hk')
  refine integral_pol (fun c p => kv (W + c • W') k p * starRingEnd ℂ (kv (W + c • W') k p))
    (fun p => ?_) (hI 1) (hI (-1)) (hI _) (hI _)
  simp only [kv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact pol_id _ _

theorem kirC_eq_iw (W W' : GL (Fin (m + 2)) ℝ → ℂ) (k : Ksub (m + 2)) :
    kirC W W' k = ∫ q, kv W k q * starRingEnd ℂ (kv W' k q) * (Real.exp (-rhoB q.1) : ℂ)
      ∂iwMeas (m + 1) := by
  unfold kirC
  rw [Arch.μK, integral_withDensity_eq_integral_toReal_smul measurable_dens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  ring

theorem kv_blkK (W : GL (Fin (m + 2)) ℝ → ℂ) (c : Ksub (m + 1)) (k : Ksub (m + 2))
    (q : (Fin (m + 1) → ℝ) × Ksub (m + 1)) : kv W (blkK c * k) q = kv W k (q.1, q.2 * c) := by
  simp only [kv, iwPt, Subgroup.coe_mul, map_mul, mul_assoc]
  rfl

theorem kirC_blkK (W W' : GL (Fin (m + 2)) ℝ → ℂ) (c : Ksub (m + 1)) (k : Ksub (m + 2)) :
    kirC W W' (blkK c * k) = kirC W W' k := by
  rw [kirC_eq_iw, kirC_eq_iw]
  have hmp : MeasurePreserving (Prod.map id (· * c)) (iwMeas (m + 1)) (iwMeas (m + 1)) :=
    (MeasurePreserving.id (volume : Measure (Fin (m + 1) → ℝ))).prod
      (measurePreserving_mul_right (haarK (m + 1)) c)
  have hme : MeasurableEmbedding (Prod.map id (· * c) :
      (Fin (m + 1) → ℝ) × Ksub (m + 1) → (Fin (m + 1) → ℝ) × Ksub (m + 1)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.mulRight c)).measurableEmbedding
  rw [← hmp.integral_comp hme (fun q => kv W k q * starRingEnd ℂ (kv W' k q) *
    (Real.exp (-rhoB q.1) : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [kv_blkK, Prod.map, id]

theorem measurableSet_kbox (R : ℕ) : MeasurableSet (kbox (m := m) R) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod MeasurableSet.univ

theorem continuous_kirC {W W' : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    {G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∫⁻ p, G p ∂Arch.μK m ≠ ⊤) (hb : ∀ k p, ‖kv W k p‖ₑ ^ 2 ≤ G p)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hM' : ∀ k, kirQ W' k ≤ M) : Continuous (kirC W W') := by
  have hfc : Continuous fun z : ((Fin (m + 1) → ℝ) × Ksub (m + 1)) × Ksub (m + 2) =>
      kv W z.2 z.1 * starRingEnd ℂ (kv W' z.2 z.1) :=
    (continuous_kv2 hW).mul (Complex.continuous_conj.comp (continuous_kv2 hW'))
  have hfin : ∀ k, kirQ W k ≠ ⊤ := fun k => by
    rw [kirQ_eq_μK hW]
    exact ne_top_of_le_ne_top hG (lintegral_mono fun p => hb k p)
  have hint : ∀ k, Integrable (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) (Arch.μK m) := fun k =>
    integrable_kv hW hW' (hfin k) (ne_top_of_le_ne_top hM (hM' k))
  have hFc : ∀ R : ℕ, Continuous fun k => ∫ p, (kbox R).indicator
      (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) p ∂Arch.μK m := by
    intro R
    have hcpt : IsCompact (kbox (m := m) R ×ˢ (univ : Set (Ksub (m + 2)))) :=
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ).prod isCompact_univ
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hfc.continuousOn
    refine continuous_of_dominated (bound := (kbox R).indicator fun _ => C)
      (fun k => (hint k).aestronglyMeasurable.indicator (measurableSet_kbox R))
      (fun k => ae_of_all _ fun p => ?_) ?_ (ae_of_all _ fun p => ?_)
    · by_cases hp : p ∈ kbox R
      · rw [indicator_of_mem hp, indicator_of_mem hp]
        exact hC (p, k) ⟨hp, mem_univ _⟩
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, norm_zero]
    · exact (integrable_indicator_iff (measurableSet_kbox R)).mpr
        (integrableOn_const (Arch.KirR.μK_box_lt_top _).ne)
    · by_cases hp : p ∈ kbox R
      · simp only [indicator_of_mem hp]
        exact (continuous_kv_k hW p).mul (Complex.continuous_conj.comp (continuous_kv_k hW' p))
      · simp only [indicator_of_notMem hp]
        exact continuous_const
  have hdiff : ∀ (R : ℕ) k, kirC W W' k - ∫ p, (kbox R).indicator
      (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) p ∂Arch.μK m =
        ∫ p, (kbox R)ᶜ.indicator (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) p ∂Arch.μK m := by
    intro R k
    rw [kirC, ← integral_sub (hint k) ((hint k).indicator (measurableSet_kbox R))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    by_cases hp : p ∈ kbox R
    · rw [indicator_of_mem hp, indicator_of_notMem (show p ∉ (kbox R)ᶜ from fun h => h hp), sub_self]
    · rw [indicator_of_notMem hp, indicator_of_mem (show p ∈ (kbox R)ᶜ from hp), sub_zero]
  have hbd : ∀ (R : ℕ) k, ‖kirC W W' k - ∫ p, (kbox R).indicator
      (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) p ∂Arch.μK m‖ₑ ≤
        (∫⁻ p, (kbox R)ᶜ.indicator G p ∂Arch.μK m) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    intro R k
    rw [hdiff]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hpt : ∀ p, ‖(kbox R)ᶜ.indicator (fun p => kv W k p * starRingEnd ℂ (kv W' k p)) p‖ₑ =
        (kbox R)ᶜ.indicator (fun p => ‖kv W k p‖ₑ) p * ‖kv W' k p‖ₑ := by
      intro p
      by_cases hp : p ∈ (kbox R)ᶜ
      · rw [indicator_of_mem hp, indicator_of_mem hp, enorm_mul]
        congr 1
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, enorm_zero, zero_mul]
    rw [lintegral_congr hpt]
    have hm1 : AEMeasurable (fun p => (kbox R)ᶜ.indicator (fun p => ‖kv W k p‖ₑ) p) (Arch.μK m) :=
      ((continuous_kv hW k).enorm.measurable.indicator (measurableSet_kbox R).compl).aemeasurable
    have hm2 : AEMeasurable (fun p => ‖kv W' k p‖ₑ) (Arch.μK m) :=
      (continuous_kv hW' k).enorm.measurable.aemeasurable
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hm1 hm2).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun p => ?_) (by norm_num))
      (ENNReal.rpow_le_rpow ?_ (by norm_num))
    · by_cases hp : p ∈ (kbox R)ᶜ
      · rw [indicator_of_mem hp, indicator_of_mem hp, ENNReal.rpow_two]
        exact hb k p
      · rw [indicator_of_notMem hp, indicator_of_notMem hp,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    · simp_rw [ENNReal.rpow_two]
      rw [← kirQ_eq_μK hW']
      exact hM' k
  have hlim : Tendsto (fun R : ℕ => ∫⁻ p, (kbox R)ᶜ.indicator G p ∂Arch.μK m) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) (μ := Arch.μK m)
      (F := fun R : ℕ => (kbox R)ᶜ.indicator G) G
      (fun R => hGm.indicator (measurableSet_kbox R).compl)
      (fun R => ae_of_all _ fun p => indicator_le_self _ _ p) hG (ae_of_all _ fun p => ?_)
    · rwa [lintegral_zero] at h
    · obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖p.1‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hpb : p ∈ kbox R := by
        refine ⟨mem_univ_pi.mpr fun i => ?_, mem_univ _⟩
        have h1 : |p.1 i| ≤ R := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm p.1 i).trans (hR₀.trans (Nat.cast_le.mpr hR))
        exact abs_le.mp h1
      rw [indicator_of_notMem (show p ∉ (kbox R)ᶜ from fun h => h hpb)]
  have hlim2 : Tendsto (fun R : ℕ => (∫⁻ p, (kbox R)ᶜ.indicator G p ∂Arch.μK m) ^ (1 / 2 : ℝ) *
      M ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hM))
    rwa [zero_mul] at h2
  refine TendstoUniformly.continuous (p := atTop) ?_ (Frequently.of_forall hFc)
  rw [EMetric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim2.eventually (gt_mem_nhds hε)] with R hR k
  rw [edist_eq_enorm_sub]
  exact (hbd R k).trans_lt hR

end KirC

section PairMain

open Selberg.Automorphic.Measure Selberg.Automorphic.Cusp Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce IsDedekindDomain Rat.HeightOneSpectrum

theorem measurable_kirQ {r : ℕ} {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) :
    Measurable (kirQ W) := by
  have : Measurable fun z : Ksub (r + 1) × ((Fin r → ℝ) × Ksub r) =>
      ‖W (Arch.blkGL r 1 (iwPt z.2) * z.1)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB z.2.1)) :=
    measurable_wgt hW (((Arch.continuous_blkGL r 1).comp ((continuous_iwPt r).comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)) (continuous_fst.comp continuous_snd)
  exact this.lintegral_prod_right'

theorem continuous_wOne {r : ℕ} {Z : AdelicGL (r + 1) → ℂ} (hZ : WhitOK Z) : Continuous (wOne Z) :=
  (continuous_whit hZ).comp (continuous_id.prodMk continuous_const)

theorem wOne_comb {r : ℕ} {Z Y : AdelicGL (r + 1) → ℂ} (hZ : WhitOK Z) (hY : WhitOK Y) (c : ℂ) :
    wOne Z + c • wOne Y = wOne (Z + c • Y) := funext fun y => by
  show whit Z (y, 1) + c * whit Y (y, 1) = whit (Z + c • Y) (y, 1)
  rw [whit_add hZ (hY.smul c), whit_smul hY]

theorem isCuspForm_rightReal {n : ℕ} {φ : AdelicGL n → ℂ} (hW : WhitOK φ) (hc : IsCuspForm φ)
    (g : GL (Fin n) ℝ) : IsCuspForm (Selberg.rightReal g φ) := fun j hj hjn => by
  rw [ct_rightReal (hW.nice j) g, hc j hj hjn]
  rfl

variable {m : ℕ}

theorem rsArch_one_pair {W W' : GL (Fin (m + 2)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W')
    (hcen : ∀ c : ℂ, CenUnit (W + c • W')) {Φ : EuclideanSpace ℝ (Fin (m + 2)) → ℂ}
    (hΦ : Continuous Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (h1 : Integrable (archF W Φ 1) (iwMeas (m + 2))) (h1' : Integrable (archF W' Φ 1) (iwMeas (m + 2)))
    (hfin : ∀ k, kirQ W k ≠ ⊤) (hfin' : ∀ k, kirQ W' k ≠ ⊤) :
    rsArch (m + 1) 1 W W' Φ = ∫ k, kirC W W' k * ((rayQ Φ k).toReal : ℂ) ∂haarK (m + 2) := by
  have hUc : ∀ c : ℂ, Continuous (W + c • W') := fun c => hW.add (hW'.const_smul c)
  have hI : ∀ c : ℂ, Integrable (archF (W + c • W') Φ 1) (iwMeas (m + 2)) := fun c =>
    integrable_archF_add hW hW' hΦ h1 h1' c
  have hLf : ∀ c : ℂ, ∫⁻ k, kirQ (W + c • W') k * rayQ Φ k ∂haarK (m + 2) ≠ ⊤ := fun c => by
    rw [← lintegral_archF_eq (hUc c) (hcen c) hΦ]
    exact (hI c).2.ne
  have hLm : ∀ c : ℂ, Measurable fun k => kirQ (W + c • W') k * rayQ Φ k := fun c =>
    (measurable_kirQ (hUc c)).mul (measurable_rayQ hΦ)
  have hJ : ∀ c : ℂ, Integrable (fun k => kirC (W + c • W') (W + c • W') k *
      ((rayQ Φ k).toReal : ℂ)) (haarK (m + 2)) := fun c => by
    have h := (integrable_toReal_of_lintegral_ne_top (hLm c).aemeasurable (hLf c)).ofReal (𝕜 := ℂ)
    refine h.congr (ae_of_all _ fun k => ?_)
    simp [kirC_self (hUc c), ENNReal.toReal_mul]
  have hD : ∀ c : ℂ, rsArch (m + 1) 1 (W + c • W') (W + c • W') Φ =
      ∫ k, kirC (W + c • W') (W + c • W') k * ((rayQ Φ k).toReal : ℂ) ∂haarK (m + 2) := fun c => by
    rw [rsArch_one_eq (hUc c) (hcen c) hΦ hΦ0,
      ← integral_toReal (hLm c).aemeasurable (ae_lt_top (hLm c) (hLf c)), ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp [kirC_self (hUc c), ENNReal.toReal_mul]
  rw [rsArch_polar Φ 1 hI, hD 1, hD (-1), hD Complex.I, hD (-Complex.I)]
  symm
  refine integral_pol (fun c k => kirC (W + c • W') (W + c • W') k * ((rayQ Φ k).toReal : ℂ))
    (fun k => ?_) (hJ 1) (hJ (-1)) (hJ _) (hJ _)
  simp only [kirC_polar hW hW' (hfin k) (hfin' k)]
  ring

theorem dom_μK {W : GL (Fin (m + 2)) ℝ → ℂ}
    (h : ∃ G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞, Measurable G ∧
      ∫⁻ q, G q ∂iwMeas (m + 1) ≠ ⊤ ∧ ∀ (k : Ksub (m + 2)) q,
        ‖W (Arch.blkGL (m + 1) 1 (iwPt q) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB q.1)) ≤ G q) :
    ∃ G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞, Measurable G ∧ ∫⁻ p, G p ∂Arch.μK m ≠ ⊤ ∧
      ∀ k p, ‖kv W k p‖ₑ ^ 2 ≤ G p := by
  obtain ⟨G, hGm, hG, hb⟩ := h
  have hem : Measurable fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ENNReal.ofReal (Real.exp (rhoB p.1)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((Arch.continuous_rhoB (m + 1)).comp continuous_fst))).measurable
  have hone : ∀ p : (Fin (m + 1) → ℝ) × Ksub (m + 1),
      ENNReal.ofReal (Real.exp (-rhoB p.1)) * ENNReal.ofReal (Real.exp (rhoB p.1)) = 1 := fun p => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  refine ⟨fun p => G p * ENNReal.ofReal (Real.exp (rhoB p.1)), hGm.mul hem, ?_, fun k p => ?_⟩
  · have e : ∫⁻ p, G p * ENNReal.ofReal (Real.exp (rhoB p.1)) ∂Arch.μK m = ∫⁻ q, G q ∂iwMeas (m + 1) := by
      rw [Arch.μK, lintegral_withDensity_eq_lintegral_mul _ measurable_dens
        (show Measurable fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
          G p * ENNReal.ofReal (Real.exp (rhoB p.1)) from hGm.mul hem)]
      refine lintegral_congr fun p => ?_
      simp only [Pi.mul_apply]
      rw [mul_left_comm, hone, mul_one]
    rw [e]
    exact hG
  · calc ‖kv W k p‖ₑ ^ 2 = ‖kv W k p‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB p.1)) *
          ENNReal.ofReal (Real.exp (rhoB p.1)) := by rw [mul_assoc, hone, mul_one]
      _ ≤ G p * ENNReal.ofReal (Real.exp (rhoB p.1)) := by
          gcongr
          exact hb k p

theorem kirQ_shift {Z : AdelicGL (m + 2) → ℂ} (hZ : WhitOK Z) (k : Ksub (m + 2)) :
    kirQ (wOne (Selberg.rightReal (k : GL (Fin (m + 2)) ℝ) Z)) 1 = kirQ (wOne Z) k := by
  unfold kirQ
  refine lintegral_congr fun q => ?_
  have e := congrFun (Arch.whit_rightReal hZ (k : GL (Fin (m + 2)) ℝ) 1)
    (Arch.blkGL (m + 1) 1 (iwPt q) * ((1 : Ksub (m + 2)) : GL (Fin (m + 2)) ℝ))
  simp only [wOne]
  rw [e]
  simp only [Arch.rTr, OneMemClass.coe_one, mul_one]

theorem kirQ_rightReal_le {a' : AdelicGL (m + 2) → ℂ} (hW : WhitOK a') {τ : ℝ}
    (hu : UnitCentral τ a') {G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞}
    (hb : ∀ k p, ‖kv (wOne a') k p‖ₑ ^ 2 ≤ G p) (g : GL (Fin (m + 2)) ℝ) (k : Ksub (m + 2)) :
    kirQ (wOne (Selberg.rightReal g a')) k ≤ ∫⁻ p, G p ∂Arch.μK m := by
  obtain ⟨c, hc, X, A, k', hk', e⟩ := exists_dec ((k : GL (Fin (m + 2)) ℝ) * g)
  have hk'W : WhitOK (Selberg.rightReal k' a') := hW.rightReal k'
  have hk'u : UnitCentral τ (Selberg.rightReal k' a') := hu.rightReal k'
  have hpt : ∀ p, ‖kv (wOne (Selberg.rightReal g a')) k p‖ₑ =
      ‖kv (wOne a') ⟨k', hk'⟩ (Arch.KirR.act A p)‖ₑ := by
    intro p
    have e1 : kv (wOne (Selberg.rightReal g a')) k p =
        kirF (Selberg.rightReal ((k : GL (Fin (m + 2)) ℝ) * g) a') (iwPt p) := by
      have h1 := congrFun (Arch.whit_rightReal hW g 1)
        (Arch.blkGL (m + 1) 1 (iwPt p) * (k : GL (Fin (m + 2)) ℝ))
      have h2 := congrFun (Arch.whit_rightReal hW ((k : GL (Fin (m + 2)) ℝ) * g) 1)
        (Arch.blkGL (m + 1) 1 (iwPt p))
      simp only [Arch.rTr] at h1 h2
      show whit (Selberg.rightReal g a') (Arch.blkGL (m + 1) 1 (iwPt p) * (k : GL (Fin (m + 2)) ℝ), 1) =
        whit (Selberg.rightReal ((k : GL (Fin (m + 2)) ℝ) * g) a') (Arch.blkGL (m + 1) 1 (iwPt p), 1)
      rw [h1, h2, mul_assoc]
    have e2 : kv (wOne a') ⟨k', hk'⟩ (Arch.KirR.act A p) =
        kirF (Selberg.rightReal k' a') (iwPt (Arch.KirR.act A p)) := by
      have h3 := congrFun (Arch.whit_rightReal hW k' 1) (Arch.blkGL (m + 1) 1 (iwPt (Arch.KirR.act A p)))
      simp only [Arch.rTr] at h3
      show whit a' (Arch.blkGL (m + 1) 1 (iwPt (Arch.KirR.act A p)) * k', 1) =
        whit (Selberg.rightReal k' a') (Arch.blkGL (m + 1) 1 (iwPt (Arch.KirR.act A p)), 1)
      rw [h3]
    have ht : ‖thet τ c X A p‖ₑ = 1 := by
      rw [← ofReal_norm, norm_thet hc, ENNReal.ofReal_one]
    rw [e1, e2, e, ← rightReal_rightReal, kirF_dec hk'W hk'u hc, enorm_mul, ht, one_mul]
  have hWg := continuous_wOne (hW.rightReal g)
  calc kirQ (wOne (Selberg.rightReal g a')) k
      = ∫⁻ p, ‖kv (wOne (Selberg.rightReal g a')) k p‖ₑ ^ 2 ∂Arch.μK m := kirQ_eq_μK hWg k
    _ = ∫⁻ p, ‖kv (wOne a') ⟨k', hk'⟩ (Arch.KirR.act A p)‖ₑ ^ 2 ∂Arch.μK m :=
        lintegral_congr fun p => by rw [hpt]
    _ = ∫⁻ p, ‖kv (wOne a') ⟨k', hk'⟩ p‖ₑ ^ 2 ∂Arch.μK m :=
        (Arch.KirR.mp_act m A).lintegral_comp
          ((continuous_kv (continuous_wOne hW) _).enorm.measurable.pow_const 2)
    _ ≤ ∫⁻ p, G p ∂Arch.μK m := lintegral_mono fun p => hb _ p

structure PairOK (N : ℕ) (β : ℕ → Fin (m + 2) → ℂ) (L J : Place → ℕ) (τ : ℝ)
    (b : AdelicGL (m + 2) → ℂ) : Prop where
  cusp : IsCuspForm b
  cent : UnitCentral τ b
  adm : RSGlobal.Admissible (rsMeasure (m + 2)) fun g => b g * starRingEnd ℂ (b g)
  exa : ∀ v : Place, N ≤ pr v → ExactAt b (pr v) (β (pr v))
  cls : BadCls (JPSS.smallS N) L J b
  smooth : RSGlobal.IsSmoothAuto b
  bnd : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ k, kirQ (wOne b) k ≤ M

theorem pair_ident {V W' : Submodule ℂ (AdelicGL (m + 2) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ m + 2) {N : ℕ} {β : ℕ → Fin (m + 2) → ℂ} {L J : Place → ℕ} {τ : ℝ}
    (hdβ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (hJ : ∀ v ∈ JPSS.smallS N, 1 ≤ J v) (hJL : ∀ v ∈ JPSS.smallS N, J v ≤ L v)
    {φ a b : AdelicGL (m + 2) → ℂ} (hφV : φ ∈ V) (haV : a ∈ V)
    (hφ : PairOK N β L J τ φ) (ha : PairOK N β L J τ a) (hb : PairOK N β L J τ b)
    (hdφ : ∃ G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞, Measurable G ∧
      ∫⁻ p, G p ∂Arch.μK m ≠ ⊤ ∧ ∀ k p, ‖kv (wOne φ) k p‖ₑ ^ 2 ≤ G p)
    (hda : ∃ G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞, Measurable G ∧
      ∫⁻ p, G p ∂Arch.μK m ≠ ⊤ ∧ ∀ k p, ‖kv (wOne a) k p‖ₑ ^ 2 ≤ G p) :
    (∫ x, φ x * starRingEnd ℂ (φ x) ∂rsMeasure (m + 2)) * kirC (wOne a) (wOne b) 1 =
      (∫ x, a x * starRingEnd ℂ (b x) ∂rsMeasure (m + 2)) * kirC (wOne φ) (wOne φ) 1 := by
  set Φf := finSBS (r := m + 1) (JPSS.smallS N) L with hΦf
  have hm0 : Eisenstein.finMass Φf 1 ≠ 0 := finMass_finSBS_ne_zero _ L
  have hWφ := continuous_wOne hφ.cls.whitOK
  have hWa := continuous_wOne ha.cls.whitOK
  have hWb := continuous_wOne hb.cls.whitOK
  have hcen : ∀ (Z Y : AdelicGL (m + 2) → ℂ), PairOK N β L J τ Z → PairOK N β L J τ Y →
      ∀ c : ℂ, CenUnit (wOne Z + c • wOne Y) := fun Z Y hZ hY c => by
    rw [wOne_comb hZ.cls.whitOK hY.cls.whitOK c]
    exact cenUnit_whit (hZ.cent.add (hY.cent.smul c)) 1
  obtain ⟨Mφ, hMφ, hMφ'⟩ := hφ.bnd
  obtain ⟨Mb, hMb, hMb'⟩ := hb.bnd
  obtain ⟨Gφ, hGφm, hGφ, hbφ⟩ := hdφ
  obtain ⟨Ga, hGam, hGa, hba⟩ := hda
  have hfin : ∀ {Z : AdelicGL (m + 2) → ℂ}, PairOK N β L J τ Z → ∀ k, kirQ (wOne Z) k ≠ ⊤ :=
    fun hZ k => by
      obtain ⟨M, hM, hM'⟩ := hZ.bnd
      exact ne_top_of_le_ne_top hM (hM' k)
  have hI1 : ∀ {Z : AdelicGL (m + 2) → ℂ}, PairOK N β L J τ Z → ∀ Φ : 𝓢(Eisenstein.Euc (m + 2), ℂ),
      Integrable (archF (wOne Z) Φ 1) (iwMeas (m + 2)) := fun hZ Φ => by
    obtain ⟨M, hM, hM'⟩ := hZ.bnd
    exact integrable_archF_of_bound (continuous_wOne hZ.cls.whitOK) (cenUnit_whit hZ.cent 1) Φ hM hM'
  have hI2 : ∀ {Z : AdelicGL (m + 2) → ℂ}, PairOK N β L J τ Z → ∀ Φ : 𝓢(Eisenstein.Euc (m + 2), ℂ),
      (∀ x, 0 ≤ Φ x) → Integrable (archF (wOne Z) Φ (2 : ℝ)) (iwMeas (m + 2)) := fun hZ Φ hΦ0 =>
    integrable_archF_sigma hΦ0 (finSBS_nonneg (JPSS.smallS N) L) (finPart_finSBS_one (JPSS.smallS N) L)
      (by norm_num)
      hZ.cls.whitOK hZ.cusp hZ.cent hZ.adm
  have hRi : ∀ Φ : 𝓢(Eisenstein.Euc (m + 2), ℂ),
      Integrable (fun k => (rayQ Φ k).toReal) (haarK (m + 2)) := fun Φ => by
    obtain ⟨A, hA, hAb⟩ := exists_schwartz_ray Φ
    exact Integrable.of_bound (measurable_rayQ Φ.continuous).ennreal_toReal.aestronglyMeasurable
      A.toReal (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hA (hAb _ (norm_lastRowE_of_mem k.2)))
  have hKi : ∀ f : Ksub (m + 2) → ℂ, Continuous f → ∀ Φ : 𝓢(Eisenstein.Euc (m + 2), ℂ),
      Integrable (fun k => f k * ((rayQ Φ k).toReal : ℂ)) (haarK (m + 2)) := fun f hf Φ => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact (hRi Φ).ofReal.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun k => hC k (mem_univ k))
  have hCab : Continuous (kirC (wOne a) (wOne b)) := continuous_kirC hWa hWb hGam hGa hba hMb hMb'
  have hCφ : Continuous (kirC (wOne φ) (wOne φ)) := continuous_kirC hWφ hWφ hGφm hGφ hbφ hMφ hMφ'
  set ipφ := ∫ x, φ x * starRingEnd ℂ (φ x) ∂rsMeasure (m + 2) with hipφ
  set ipab := ∫ x, a x * starRingEnd ℂ (b x) ∂rsMeasure (m + 2) with hipab
  set hC : Ksub (m + 2) → ℂ := fun k => ipφ * kirC (wOne a) (wOne b) k -
    ipab * kirC (wOne φ) (wOne φ) k with hhC
  have hCc : Continuous hC := (continuous_const.mul hCab).sub (continuous_const.mul hCφ)
  have hCinv : ∀ c k, hC (blkK c * k) = hC k := fun c k => by simp only [hhC, kirC_blkK]
  have hint : ∀ Φ : 𝓢(Eisenstein.Euc (m + 2), ℂ), (∀ x, 0 ≤ Φ x) → ∫ v, Φ v = 1 →
      ∫ k, hC k * ((rayQ Φ k).toReal : ℂ) ∂haarK (m + 2) = 0 := by
    intro Φ hΦ0 hΦ1
    have hres1 := rs_residue_pair hVW hn haV ha.cusp hb.smooth Φ Φf
    have hres2 := rs_residue_pair hVW hn hφV hφ.cusp hφ.smooth Φ Φf
    have hT1 := rsArch_pair_tendsto hWa hWb Φ.continuous (hI1 ha Φ) (hI1 hb Φ)
      (by norm_num : (1 : ℝ) < 2) (hI2 ha Φ hΦ0) (hI2 hb Φ hΦ0)
    have hT2 := rsArch_pair_tendsto hWφ hWφ Φ.continuous (hI1 hφ Φ) (hI1 hφ Φ)
      (by norm_num : (1 : ℝ) < 2) (hI2 hφ Φ hΦ0) (hI2 hφ Φ hΦ0)
    have key := ratio_of_res (L := fun σ : ℝ => (∏' p : primesFrom N,
        rankinFactor (sysOf β) (sysOf β) p σ) * CSof (r := m + 1) (JPSS.smallS N) L J)
      hres1 hres2 hT1 hT2 (by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact ⟨(g1_cls ha.cusp hb.cusp ha.cent hb.cent ha.adm hb.adm ha.exa hb.exa hdβ hJ hJL
          ha.cls hb.cls hΦ0 hσ).2, (g1_cls hφ.cusp hφ.cusp hφ.cent hφ.cent hφ.adm hφ.adm hφ.exa
          hφ.exa hdβ hJ hJL hφ.cls hφ.cls hΦ0 hσ).2⟩)
    rw [hΦ1] at key
    have hc0 : (1 : ℂ) * Eisenstein.finMass Φf 1 / ((m + 2 : ℕ) : ℂ) ≠ 0 := by
      rw [one_mul]
      exact div_ne_zero hm0 (Nat.cast_ne_zero.mpr (by omega))
    have key2 : ipab * rsArch (m + 1) 1 (wOne φ) (wOne φ) Φ =
        ipφ * rsArch (m + 1) 1 (wOne a) (wOne b) Φ := by
      apply mul_left_cancel₀ hc0
      linear_combination key
    rw [rsArch_one_pair hWφ hWφ (hcen φ φ hφ hφ) Φ.continuous hΦ0 (hI1 hφ Φ) (hI1 hφ Φ) (hfin hφ)
      (hfin hφ), rsArch_one_pair hWa hWb (hcen a b ha hb) Φ.continuous hΦ0 (hI1 ha Φ) (hI1 hb Φ)
      (hfin ha) (hfin hb)] at key2
    have e : ∀ k, hC k * ((rayQ Φ k).toReal : ℂ) = ipφ * (kirC (wOne a) (wOne b) k *
        ((rayQ Φ k).toReal : ℂ)) - ipab * (kirC (wOne φ) (wOne φ) k * ((rayQ Φ k).toReal : ℂ)) :=
      fun k => by simp only [hhC]; ring
    rw [integral_congr_ae (ae_of_all _ e), integral_sub ((hKi _ hCab Φ).const_mul _)
      ((hKi _ hCφ Φ).const_mul _), integral_const_mul, integral_const_mul, key2, sub_self]
  have hre := conc_zero (h := fun k => (hC k).re) (Complex.continuous_re.comp hCc)
    (fun c k => by simp only [hCinv]) (fun Φ hΦ0 hΦ1 => by
      have e2 : ∀ k, RCLike.re (hC k * ((rayQ Φ k).toReal : ℂ)) = (hC k).re * (rayQ Φ k).toReal :=
        fun k => by simp
      calc ∫ k, (hC k).re * (rayQ Φ k).toReal ∂haarK (m + 2)
          = ∫ k, RCLike.re (hC k * ((rayQ Φ k).toReal : ℂ)) ∂haarK (m + 2) :=
            integral_congr_ae (ae_of_all _ fun k => (e2 k).symm)
        _ = RCLike.re (∫ k, hC k * ((rayQ Φ k).toReal : ℂ) ∂haarK (m + 2)) :=
            integral_re (hKi hC hCc Φ)
        _ = 0 := by rw [hint Φ hΦ0 hΦ1, map_zero])
  have him := conc_zero (h := fun k => (hC k).im) (Complex.continuous_im.comp hCc)
    (fun c k => by simp only [hCinv]) (fun Φ hΦ0 hΦ1 => by
      have e2 : ∀ k, RCLike.im (hC k * ((rayQ Φ k).toReal : ℂ)) = (hC k).im * (rayQ Φ k).toReal :=
        fun k => by simp
      calc ∫ k, (hC k).im * (rayQ Φ k).toReal ∂haarK (m + 2)
          = ∫ k, RCLike.im (hC k * ((rayQ Φ k).toReal : ℂ)) ∂haarK (m + 2) :=
            integral_congr_ae (ae_of_all _ fun k => (e2 k).symm)
        _ = RCLike.im (∫ k, hC k * ((rayQ Φ k).toReal : ℂ) ∂haarK (m + 2)) :=
            integral_im (hKi hC hCc Φ)
        _ = 0 := by rw [hint Φ hΦ0 hΦ1, map_zero])
  have h1 : hC 1 = 0 := Complex.ext hre him
  simp only [hhC] at h1
  linear_combination h1

theorem k0Core (m : ℕ) : K0Core m := by
  intro V W' φ τ N β L J hK hE hJL hcl hex hL
  classical
  have hVW := hK.rep
  have hn : 2 ≤ m + 2 := hK.two
  have hc := hK.cusp
  have hφV := hK.mem
  have hτ := hK.cent
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    obtain ⟨g, hg⟩ := hex
    exact hg (whit_zero _)
  have hJ : ∀ v ∈ JPSS.smallS N, 1 ≤ J v := fun v hv => (hJL v hv).1
  have hJL' : ∀ v ∈ JPSS.smallS N, J v ≤ L v := fun v hv => (hJL v hv).2
  have hTV : ∀ Z ∈ ArchSpan φ, Z ∈ V ∧ UnitCentral τ Z := fun Z hZ =>
    archSpan_le_ucSub hVW hφV hτ hZ
  have hTE : ∀ Z ∈ ArchSpan φ, ∀ v : Place, N ≤ pr v → ExactAt Z (pr v) (β (pr v)) :=
    fun Z hZ => exactAt_archSpan hVW hφV hE hZ
  have hTB : ∀ Z ∈ ArchSpan φ, BadCls (JPSS.smallS N) L J Z := fun Z hZ =>
    (badCls_archSpan hVW hφV hcl Z hZ).2
  have hr : 1 ≤ m + 1 := by omega
  have hC1 : ∀ χ ∈ V, UnitCentral τ χ → (∀ v : Place, N ≤ pr v → ExactAt χ (pr v) (β (pr v))) →
      Integrable (fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
        ‖whit χ (Arch.blkGL (m + 1) 1 (iwPt p), 1)‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas (m + 1)) :=
    fun χ h1 h2 h3 => c1_exact' hr hVW hc h1 h2 h3
  have hdom : ∀ Z ∈ ArchSpan φ, ∃ G : (Fin (m + 1) → ℝ) × Ksub (m + 1) → ℝ≥0∞, Measurable G ∧
      ∫⁻ p, G p ∂Arch.μK m ≠ ⊤ ∧ ∀ k p, ‖kv (wOne Z) k p‖ₑ ^ 2 ≤ G p := fun Z hZ =>
    dom_μK (W := wOne Z) (c1_dom_of_V hVW hC1 (hTV Z hZ).1 (hTV Z hZ).2 (hTE Z hZ))
  have hOK : ∀ a' ∈ ArchSpan φ, ∀ g : GL (Fin (m + 2)) ℝ,
      PairOK N β L J τ (Selberg.rightReal g a') := by
    intro a' ha' g
    have haV := (hTV a' ha').1
    have hA := hVW.1 a' haV
    obtain ⟨G, -, hG, hb⟩ := hdom a' ha'
    exact {
      cusp := isCuspForm_rightReal hA.whitOK (hc a' haV) g
      cent := (hTV a' ha').2.rightReal g
      adm := admissible_rightReal hVW hn haV (hc a' haV) g
      exa := fun v hv => exactAt_rightReal (hTE a' ha' v hv) g
      cls := (hTB a' ha').rightReal g
      smooth := hA.toSmoothAuto.rightReal g
      bnd := ⟨_, hG, fun k => kirQ_rightReal_le hA.whitOK (hTV a' ha').2 hb g k⟩ }
  have hOK1 : ∀ a ∈ ArchSpan φ, PairOK N β L J τ a := fun a ha => by
    have := hOK a ha 1
    rwa [rightReal_one] at this
  have hgood : ∀ v : Place, N ≤ pr v → GoodPhi (finSBS (r := m + 1) (JPSS.smallS N) L) v :=
    fun v hv => finSBS_good L (fun h => by have := JPSS.mem_smallS.mp h; omega)
  have hdβ := hd_of_ne hVW hn hc hφV hφ0 hτ hE (finSBS_nonneg _ L) hgood (finMass_finSBS_ne_zero _ L)
  have hφT : φ ∈ ArchSpan φ := self_mem_archSpan φ
  have hpair : ∀ a ∈ ArchSpan φ, ∀ a' ∈ ArchSpan φ, ∀ g : GL (Fin (m + 2)) ℝ,
      (∫ x, φ x * starRingEnd ℂ (φ x) ∂rsMeasure (m + 2)) *
          kirC (wOne a) (wOne (Selberg.rightReal g a')) 1 =
        (∫ x, a x * starRingEnd ℂ (Selberg.rightReal g a' x) ∂rsMeasure (m + 2)) *
          kirC (wOne φ) (wOne φ) 1 := fun a ha a' ha' g =>
    pair_ident hVW hn hdβ hJ hJL' hφV (hTV a ha).1 (hOK1 φ hφT) (hOK1 a ha) (hOK a' ha' g)
      (hdom φ hφT) (hdom a ha)
  set nrm : ℝ := ∫ x, Complex.normSq (φ x) ∂rsMeasure (m + 2) with hnrmdef
  have hnrm : ∫ x, φ x * starRingEnd ℂ (φ x) ∂rsMeasure (m + 2) = (nrm : ℂ) := by
    simp_rw [Complex.mul_conj]
    exact integral_ofReal
  have hWφ := continuous_wOne (hVW.1 φ hφV).whitOK
  set kn : ℝ := (kirQ (wOne φ) 1).toReal with hkndef
  have hkn : kirC (wOne φ) (wOne φ) 1 = (kn : ℂ) := kirC_self hWφ 1
  have hnpos : 0 < nrm := by
    have hA := hVW.1 φ hφV
    have hip := ip_self_ne_zero (by omega) (RSGlobal.continuous_of_isAutomorphicForm hA) hA.rational
      hτ.realCentral (RSGlobal.admissible_cusp hVW hn hφV (hc φ hφV) hA.toSmoothAuto).integrable hφ0
    have hne : nrm ≠ 0 := fun h => hip (by
      show ∫ g, φ g * starRingEnd ℂ (φ g) ∂rsMeasure (m + 2) = 0
      rw [hnrm, h, Complex.ofReal_zero])
    exact lt_of_le_of_ne (integral_nonneg fun g => Complex.normSq_nonneg _) hne.symm
  have hkpos : 0 < kn := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun hz => ?_
    obtain ⟨Mφ, hMφ, hMφ'⟩ := (hOK1 φ hφT).bnd
    have hk0 : ∀ k : Ksub (m + 2), kirQ (wOne φ) k = 0 := by
      intro k
      have hRT : Selberg.rightReal (k : GL (Fin (m + 2)) ℝ) φ ∈ ArchSpan φ :=
        rightReal_mem_archSpan hφT k.2
      have h := hpair _ hRT _ hRT 1
      rw [rightReal_one, hnrm, hkn, ← hz, Complex.ofReal_zero, mul_zero] at h
      have h2 := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hnpos.ne')
      rw [kirC_self (continuous_wOne ((hVW.1 _ (hTV _ hRT).1).whitOK)),
        kirQ_shift (hVW.1 φ hφV).whitOK k] at h2
      have h3 : (kirQ (wOne φ) k).toReal = 0 := by exact_mod_cast h2
      exact ((ENNReal.toReal_eq_zero_iff _).mp h3).resolve_right (ne_top_of_le_ne_top hMφ (hMφ' k))
    obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_schwartz_pos (m + 2)
    have hres := rs_residue_pair hVW hn hφV (hc φ hφV) (hOK1 φ hφT).smooth Φ
      (finSBS (r := m + 1) (JPSS.smallS N) L)
    have hR0 : (∫ v, Φ v) * Eisenstein.finMass (finSBS (r := m + 1) (JPSS.smallS N) L) 1 /
        ((m + 2 : ℕ) : ℂ) * ∫ x, φ x * starRingEnd ℂ (φ x) ∂rsMeasure (m + 2) ≠ 0 := by
      rw [hΦ1, one_mul, hnrm]
      exact mul_ne_zero (div_ne_zero (finMass_finSBS_ne_zero _ L) (Nat.cast_ne_zero.mpr (by omega)))
        (Complex.ofReal_ne_zero.mpr hnpos.ne')
    obtain ⟨σ, hσne, hσ1⟩ := ((hres.eventually_ne hR0).and self_mem_nhdsWithin).exists
    have hφOK := hOK1 φ hφT
    have hσ : rsArch (m + 1) σ (wOne φ) (wOne φ) Φ ≠ 0 := by
      intro hA0
      apply hσne
      rw [(g1_cls hφOK.cusp hφOK.cusp hφOK.cent hφOK.cent hφOK.adm hφOK.adm hφOK.exa hφOK.exa hdβ hJ
        hJL' hφOK.cls hφOK.cls hΦ0 hσ1).2]
      have hA0' : rsArch (m + 1) σ (fun y => whit φ (y, 1)) (fun y => whit φ (y, 1)) Φ = 0 := hA0
      rw [hA0', mul_zero, mul_zero]
    have h1 := integrable_archF_of_bound hWφ (cenUnit_whit hτ 1) Φ hMφ hMφ'
    apply rsArch_one_ne_zero hΦ0 h1 hσ
    rw [rsArch_one_eq hWφ (cenUnit_whit hτ 1) Φ.continuous hΦ0]
    simp only [hk0, zero_mul, lintegral_zero, ENNReal.toReal_zero, Complex.ofReal_zero]
  set κ := kn / nrm with hκ
  refine ⟨κ, div_pos hkpos hnpos, ?_⟩
  have hn0 : (nrm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnpos.ne'
  have hgen : ∀ a ∈ ArchSpan φ, ∀ a' ∈ ArchSpan φ, ∀ g : GL (Fin (m + 2)) ℝ,
      kirC (wOne a) (wOne (Selberg.rightReal g a')) 1 =
        κ * ∫ x, a x * starRingEnd ℂ (Selberg.rightReal g a' x) ∂rsMeasure (m + 2) := by
    intro a ha a' ha' g
    have h := hpair a ha a' ha' g
    rw [hnrm, hkn] at h
    calc kirC (wOne a) (wOne (Selberg.rightReal g a')) 1
        = (nrm : ℂ)⁻¹ * ((nrm : ℂ) * kirC (wOne a) (wOne (Selberg.rightReal g a')) 1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      _ = _ := by
          rw [h, hκ]
          push_cast
          field_simp
  have hkirF : ∀ a ψ : AdelicGL (m + 2) → ℂ,
      ∫ p, kirF a (iwPt p) * starRingEnd ℂ (kirF ψ (iwPt p)) ∂Arch.μK m = kirC (wOne a) (wOne ψ) 1 :=
    fun a ψ => by simp only [kirC, kv, wOne, kirF, OneMemClass.coe_one, mul_one]
  intro a ha ψ hψ
  have haT : a ∈ TrSpan φ := mem_trSpan_of_archSpan ha
  have hLa := hL a haT
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, a', ha', rfl⟩ := hx
    rw [hkirF]
    exact hgen a ha a' ha' g
  | zero =>
    simp [kirF, whit_zero]
  | add x y hx hy ihx ihy =>
    have e1 : ∀ p, kirF a (iwPt p) * starRingEnd ℂ (kirF (x + y) (iwPt p)) =
        kirF a (iwPt p) * starRingEnd ℂ (kirF x (iwPt p)) +
          kirF a (iwPt p) * starRingEnd ℂ (kirF y (iwPt p)) := fun p => by
      rw [show kirF (x + y) (iwPt p) = kirF x (iwPt p) + kirF y (iwPt p) from
        whit_add (hK.whitOK hx) (hK.whitOK hy) _, map_add, mul_add]
    have e2 : ∀ g, a g * starRingEnd ℂ ((x + y) g) =
        a g * starRingEnd ℂ (x g) + a g * starRingEnd ℂ (y g) := fun g => by
      rw [Pi.add_apply, map_add, mul_add]
    rw [integral_congr_ae (ae_of_all _ e1), integral_add (integrable_mul_conj hLa (hL x hx))
      (integrable_mul_conj hLa (hL y hy)), ihx, ihy, integral_congr_ae (ae_of_all _ e2),
      integral_add (integrable_mul_conj (hK.memLp haT) (hK.memLp hx))
        (integrable_mul_conj (hK.memLp haT) (hK.memLp hy)), mul_add]
  | smul c x hx ih =>
    have e1 : ∀ p, kirF a (iwPt p) * starRingEnd ℂ (kirF (c • x) (iwPt p)) =
        starRingEnd ℂ c * (kirF a (iwPt p) * starRingEnd ℂ (kirF x (iwPt p))) := fun p => by
      rw [show kirF (c • x) (iwPt p) = c * kirF x (iwPt p) from whit_smul (hK.whitOK hx) c _,
        map_mul]
      ring
    have e2 : ∀ g, a g * starRingEnd ℂ ((c • x) g) = starRingEnd ℂ c * (a g * starRingEnd ℂ (x g)) :=
      fun g => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul]
        ring
    rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul, ih, integral_congr_ae (ae_of_all _ e2),
      integral_const_mul]
    ring

end PairMain

end Selberg.Automorphic.RS
