module

public import SelbergOrthogonality.Automorphic.Arch.WhitL2Loc
public import SelbergOrthogonality.Automorphic.Arch.WhitU
public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp
public import SelbergOrthogonality.Automorphic.RS.Orth
public import SelbergOrthogonality.Automorphic.RS.Bridge
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.Arch.TatePhi

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory Filter Topology Selberg.Automorphic.Arch Selberg.Automorphic.Measure
open scoped ENNReal SchwartzMap
open Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.Arch.WhitL2

open Selberg.Automorphic.Arch.KirMul

section Glob

variable {n : ℕ} {V : Submodule ℂ (AdelicGL n → ℂ)}

theorem whit_evalL (hA : ∀ ψ ∈ V, IsAutomorphicForm ψ)
    (hL : ∀ ψ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X ψ ∈ V)
    (w : Op n) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) (h : GL (Fin n) FiniteAdeles) :
    (fun y => RS.whit (w.evalL ψ) (y, h)) = w.evalR fun y => RS.whit ψ (y, h) := by
  induction w generalizing ψ with
  | lie X => exact whit_lieDeriv (hA ψ hψ).realSmooth (hA ψ hψ).whitOK h X
  | one => rfl
  | comp a b iha ihb =>
    simp only [Op.evalL, Op.evalR]
    rw [iha (evalL_mem hL b hψ), ihb hψ]
  | add a b iha ihb =>
    simp only [Op.evalL, Op.evalR]
    funext y
    rw [RS.whit_add (hA _ (evalL_mem hL a hψ)).whitOK (hA _ (evalL_mem hL b hψ)).whitOK,
      Pi.add_apply, ← congrFun (iha hψ) y, ← congrFun (ihb hψ) y]
  | smul c a iha =>
    simp only [Op.evalL, Op.evalR]
    funext y
    rw [RS.whit_smul (hA _ (evalL_mem hL a hψ)).whitOK, Pi.smul_apply, ← congrFun (iha hψ) y,
      smul_eq_mul]

theorem continuous_whit_one {ψ : AdelicGL n → ℂ} (hψ : RS.WhitOK ψ) :
    Continuous fun g : GL (Fin n) ℝ => RS.whit ψ (g, 1) :=
  (RS.continuous_whit hψ).comp (continuous_id.prodMk continuous_const)

theorem exists_E {W₀ : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W₀)
    {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) :
    ∃ E : Submodule ℂ (GL (Fin n) ℝ → ℂ), FiniteDimensional ℂ E ∧ (∀ F ∈ E, Continuous F) ∧
      ∀ k ∈ Ksub n, (fun g => RS.whit ψ (g * k, 1)) ∈ E := by
  set S := Submodule.span ℂ {φ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ φ = rightReal k ψ} with hS
  have hSfin : FiniteDimensional ℂ S := (hVW.1 ψ hψ).kFinite
  have hSV : S ≤ V := Submodule.span_le.mpr fun φ ⟨k, hk, hφ⟩ => hφ ▸ hVW.2.1.2.1 ψ hψ k hk
  have hok : ∀ φ ∈ S, RS.WhitOK φ := fun φ hφ => (hVW.1 φ (hSV hφ)).whitOK
  let L : S →ₗ[ℂ] (GL (Fin n) ℝ → ℂ) :=
    { toFun := fun φ => fun g => RS.whit (φ : AdelicGL n → ℂ) (g, 1)
      map_add' := fun a b => by
        funext g
        exact RS.whit_add (hok _ a.2) (hok _ b.2) _
      map_smul' := fun c a => by
        funext g
        exact RS.whit_smul (hok _ a.2) c _ }
  refine ⟨LinearMap.range L, inferInstance, ?_, fun k hk => ?_⟩
  · rintro F ⟨φ, rfl⟩
    exact continuous_whit_one (hok _ φ.2)
  · have hmem : rightReal k ψ ∈ S := Submodule.subset_span ⟨k, hk, rfl⟩
    refine ⟨⟨_, hmem⟩, ?_⟩
    funext g
    show RS.whit (rightReal k ψ) (g, 1) = RS.whit ψ (g * k, 1)
    have := congrFun (whit_rightReal (hVW.1 ψ hψ).whitOK k 1) g
    simpa [rTr] using this

theorem eq_zero_of_ip {W₀ : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W₀)
    (hn : 2 ≤ n) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) (hc : IsCuspForm ψ) {τ : ℝ}
    (hτ : RS.UnitCentral τ ψ) (h0 : ∫ g, ψ g * starRingEnd ℂ (ψ g) ∂rsMeasure n = 0) : ψ = 0 := by
  by_contra hne
  have hA := hVW.1 ψ hψ
  exact RS.ip_self_ne_zero (by omega) (RSGlobal.continuous_of_isAutomorphicForm hA) hA.rational
    hτ.realCentral (RSGlobal.admissible_cusp hVW hn hψ hc hA.toSmoothAuto).integrable hne h0

theorem hcen_whit {ψ : AdelicGL n → ℂ} {τ : ℝ} (hτ : RS.UnitCentral τ ψ)
    (c : ℝ) (hc : 0 < c) (g g' : GL (Fin n) ℝ)
    (hg : (g' : Matrix (Fin n) (Fin n) ℝ) = c • (g : Matrix (Fin n) (Fin n) ℝ)) :
    ‖RS.whit ψ (g', 1)‖ = ‖RS.whit ψ (g, 1)‖ := by
  have hg' : g' = scal c g := by
    apply Units.ext
    rw [hg]
    simp [scal, hc.ne']
  have h := RS.whit_scal (φ := ψ) (t := c) (c := (c : ℂ) ^ ((τ : ℂ) * Complex.I))
    (fun y h => hτ c hc (y, h)) (g, 1)
  rw [hg', h, norm_mul, RS.norm_cpow_I hc, one_mul]

end Glob

section Aux

variable {m : ℕ}

theorem continuous_lastRowE' : Continuous fun g : GL (Fin (m + 1 + 1)) ℝ => lastRowE g :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (m + 1 + 1) => ℝ)).comp
    (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last (m + 1)) j)

theorem measurable_AI_integrand {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hVc : Continuous V)
    {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦc : Continuous Φ) (σ : ℝ) :
    Measurable fun p : (Fin (m + 1 + 1) → ℝ) × Ksub (m + 1 + 1) =>
      ENNReal.ofReal (Real.exp (σ * ∑ i, p.1 i - rhoB p.1)) * ‖V (iwPt p)‖ₑ ^ 2 *
        ENNReal.ofReal (Φ (lastRowE (iwPt p))) :=
  ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)).sub
    ((continuous_rhoB _).comp continuous_fst))).measurable).mul
    ((hVc.comp (continuous_iwPt _)).enorm.measurable.pow_const 2)).mul
    (ENNReal.measurable_ofReal.comp ((hΦc.comp (continuous_lastRowE'.comp
      (continuous_iwPt _))).measurable))

theorem AI_shift_le {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hVc : Continuous V)
    {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦc : Continuous Φ) {a b s : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) : AI s V Φ ≤ AI a V Φ + AI b V Φ := by
  unfold AI
  refine le_trans ?_ (le_of_eq (lintegral_add_left (measurable_AI_integrand hVc hΦc a) _))
  refine lintegral_mono fun p => ?_
  rw [← add_mul, ← add_mul]
  gcongr
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set t := ∑ i, p.1 i
  rcases le_total 0 t with ht | ht
  · have : s * t - rhoB p.1 ≤ b * t - rhoB p.1 := by nlinarith
    linarith [Real.exp_le_exp.mpr this, Real.exp_pos (a * t - rhoB p.1)]
  · have : s * t - rhoB p.1 ≤ a * t - rhoB p.1 := by nlinarith
    linarith [Real.exp_le_exp.mpr this, Real.exp_pos (b * t - rhoB p.1)]

theorem TI_bounds {φ₀ : ℝ → ℝ} (hφc : Continuous φ₀) (hφs : HasCompactSupport φ₀)
    (hφ0 : ∀ z, 0 ≤ φ₀ z) (hsupp : ∀ z, φ₀ z ≠ 0 → 1 ≤ z ∧ z ≤ 2) {σ : ℝ} (h1 : 1 ≤ σ) (h4 : σ ≤ 4) :
    ENNReal.ofReal ((∫ z, φ₀ z) / 2) ≤ TI (m := m) σ φ₀ ∧
      TI (m := m) σ φ₀ ≤ ENNReal.ofReal (Real.exp (4 * ((m + 1 + 1 : ℕ) : ℝ) * Real.log 2) * ∫ z, φ₀ z) := by
  have hint : Integrable φ₀ := hφc.integrable_of_hasCompactSupport hφs
  have hK0 : 0 ≤ Real.exp (4 * ((m + 1 + 1 : ℕ) : ℝ) * Real.log 2) := (Real.exp_pos _).le
  unfold TI
  constructor
  · rw [show (∫ z, φ₀ z) / 2 = ∫ z, φ₀ z / 2 by rw [integral_div],
      ofReal_integral_eq_lintegral_ofReal (hint.div_const 2) (ae_of_all _ fun z => by
        have := hφ0 z
        positivity)]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    by_cases hz : φ₀ z = 0
    · simp [hz]
    obtain ⟨hz1, hz2⟩ := hsupp z hz
    have hz0 : 0 < z := by linarith
    rw [abs_of_pos hz0]
    have hlog : 0 ≤ Real.log z := Real.log_nonneg hz1
    have he : 1 ≤ Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log z)) :=
      Real.one_le_exp (by positivity)
    have hinv : 1 / 2 ≤ z⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hz0 hz2
    have hφ := hφ0 z
    calc φ₀ z / 2 = (1 / 2) * φ₀ z * 1 := by ring
      _ ≤ z⁻¹ * φ₀ z * Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log z)) := by gcongr
  · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun z => mul_nonneg hK0 (hφ0 z))]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    by_cases hz : φ₀ z = 0
    · simp [hz]
    obtain ⟨hz1, hz2⟩ := hsupp z hz
    have hz0 : 0 < z := by linarith
    rw [abs_of_pos hz0]
    have hlog : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hlog2 : Real.log z ≤ Real.log 2 := Real.log_le_log hz0 hz2
    have hm : (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have he : Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log z)) ≤
        Real.exp (4 * ((m + 1 + 1 : ℕ) : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      calc σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log z) ≤ 4 * (((m + 1 + 1 : ℕ) : ℝ) * Real.log 2) := by
            gcongr
        _ = _ := by ring
    have hinv : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
    have hφ := hφ0 z
    calc z⁻¹ * φ₀ z * Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log z))
        ≤ 1 * φ₀ z * Real.exp (4 * ((m + 1 + 1 : ℕ) : ℝ) * Real.log 2) := by gcongr
      _ = _ := by ring

end Aux

section Test

variable {m : ℕ}

theorem exists_phi0 : ∃ φ₀ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧ HasCompactSupport φ₀ ∧
    (0 : ℝ) ∉ tsupport φ₀ ∧ (∀ z, 0 ≤ φ₀ z) ∧ (∀ z, φ₀ z ≠ 0 → 1 ≤ z ∧ z ≤ 2) ∧ 0 < φ₀ (3 / 2) := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun z => f.nonneg, fun z hz => ?_, ?_⟩
  · rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
    norm_num
  · have hzs : z ∈ Function.support f := hz
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq] at hzs
    have := abs_lt.mp hzs
    constructor <;> linarith [this.1, this.2]
  · rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
    norm_num

theorem exists_tate_test {φ₀ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hφc : HasCompactSupport φ₀)
    (h0 : (0 : ℝ) ∉ tsupport φ₀) (hφ0 : ∀ z, 0 ≤ φ₀ z) (hφ32 : 0 < φ₀ (3 / 2))
    {η : (Fin (m + 1) → ℝ) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hη0 : ∀ y, 0 ≤ η y) (hηi : 0 < ∫ y, η y) :
    ∃ (Φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1 + 1)), ℂ)) (Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ),
      (∀ x, Φ x = Φr x) ∧ Continuous Φr ∧ (∀ x, 0 ≤ Φr x) ∧
      (∀ z : ℝ, z ≠ 0 → ∀ y : Fin (m + 1) → ℝ,
        Φr (WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j) = φ₀ z * η y) ∧
      0 < ∫ x, Φr x := by
  set Φ := (hasCompactSupport_tateFn hφc h0 hηc).toSchwartzMap (contDiff_tateFn hφ h0 hη) with hΦ
  set Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ := fun x =>
    φ₀ (x (Fin.last (m + 1))) * η (fun j => x j.castSucc / x (Fin.last (m + 1))) with hΦr
  have hval : ∀ x, Φ x = Φr x := fun x => rfl
  have hcont : Continuous Φr := by
    have : Φr = fun x => (Φ x).re := by
      funext x
      rw [hval, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp Φ.continuous
  have hsnoc : ∀ z : ℝ, z ≠ 0 → ∀ y : Fin (m + 1) → ℝ,
      Φr (WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j) = φ₀ z * η y := by
    intro z hz y
    have := tateFn_snoc (r := m + 1) φ₀ η hz y
    rw [← Complex.ofReal_mul] at this
    exact Complex.ofReal_injective this
  have hcs : HasCompactSupport Φr := by
    have h1 := (hasCompactSupport_tateFn (r := m + 1) hφc h0 hηc)
    refine h1.mono fun x hx => ?_
    intro h2
    apply hx
    show φ₀ (x (Fin.last (m + 1))) * η (fun j => x j.castSucc / x (Fin.last (m + 1))) = 0
    have h3 : tateFn φ₀ η x = 0 := h2
    simpa [tateFn] using h3
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, η y₀ ≠ 0 := by
    by_contra h
    push Not at h
    have : (fun y => η y) = fun _ => 0 := funext h
    rw [this, integral_zero] at hηi
    exact lt_irrefl _ hηi
  refine ⟨Φ, Φr, hval, hcont, fun x => mul_nonneg (hφ0 _) (hη0 _), hsnoc, ?_⟩
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs
    (fun x => mul_nonneg (hφ0 _) (hη0 _))
    (x := WithLp.toLp 2 fun j => (3 / 2 : ℝ) * Fin.snoc (α := fun _ => ℝ) y₀ 1 j) ?_
  rw [hsnoc _ (by norm_num) y₀]
  exact mul_ne_zero hφ32.ne' hy₀

theorem lastRowE_ne_zero (k : GL (Fin (m + 1 + 1)) ℝ) : lastRowE k ≠ 0 := by
  intro h
  have h0 : ∀ j, (k : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) (Fin.last (m + 1)) j = 0 := by
    intro j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1 + 1)) => v j) h
    simpa [lastRowE] using this
  exact ((Matrix.isUnit_iff_isUnit_det _).mp k.isUnit).ne_zero
    (Matrix.det_eq_zero_of_row_eq_zero (Fin.last (m + 1)) h0)

theorem exists_G_test : ∃ (Φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1 + 1)), ℂ))
    (Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ),
    (∀ x, Φ x = Φr x) ∧ Continuous Φr ∧ (∀ x, 0 ≤ Φr x) ∧
      (∀ k : GL (Fin (m + 1 + 1)) ℝ, TK Φr k 1 ≠ 0) ∧ 0 < ∫ x, Φr x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) := ⟨1, 2, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ (⊤ : ℕ∞) fun x => ((b x : ℝ) : ℂ) :=
    (Complex.ofRealCLM.contDiff).comp b.contDiff
  have hbs : HasCompactSupport fun x => ((b x : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hbs.toSchwartzMap hbc, b, fun x => rfl, b.continuous, fun x => b.nonneg,
    fun k => ?_, b.integral_pos⟩
  set ℓ := lastRowE k
  have hℓ : 0 < ‖ℓ‖ := norm_pos_iff.mpr (lastRowE_ne_zero k)
  set a := Real.log (1 / ‖ℓ‖)
  have hpt : ∀ t ∈ Set.Icc (a - 1) a,
      ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * (a - 1))) ≤
        ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * 1 * t) * b (Real.exp t • ℓ)) := by
    intro t ht
    have hb1 : b (Real.exp t • ℓ) = 1 := by
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t)]
      have : Real.exp t ≤ 1 / ‖ℓ‖ := by
        calc Real.exp t ≤ Real.exp a := Real.exp_le_exp.mpr ht.2
          _ = 1 / ‖ℓ‖ := Real.exp_log (by positivity)
      calc Real.exp t * ‖ℓ‖ ≤ 1 / ‖ℓ‖ * ‖ℓ‖ := by gcongr
        _ = 1 := by field_simp
    rw [hb1, mul_one, mul_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hm : (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    nlinarith [ht.1]
  have hle : (Set.Icc (a - 1) a).indicator
      (fun _ => ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * (a - 1)))) ≤
      fun t => ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * 1 * t) * b (Real.exp t • ℓ)) := by
    intro t
    by_cases ht : t ∈ Set.Icc (a - 1) a
    · rw [Set.indicator_of_mem ht]
      exact hpt t ht
    · rw [Set.indicator_of_notMem ht]
      exact bot_le
  have h1 := lintegral_mono (μ := (volume : Measure ℝ)) hle
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc] at h1
  intro h0
  unfold TK at h0
  rw [h0] at h1
  have : ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * (a - 1))) * ENNReal.ofReal (a - (a - 1)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    · rw [ENNReal.ofReal_ne_zero_iff]
      norm_num
  exact this (le_antisymm h1 bot_le)

end Test

section Main1

variable {m : ℕ}

structure S6 (V : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)) (φ : AdelicGL (m + 1 + 1) → ℂ)
    (gf : GL (Fin (m + 1 + 1)) FiniteAdeles) (τ : ℝ) where
  T : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)
  le : T ≤ V
  lie : ∀ ψ ∈ T, ∀ X : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, lieDeriv X ψ ∈ T
  φ' : AdelicGL (m + 1 + 1) → ℂ
  mem : φ' ∈ T
  eq : ∀ g, RS.whit φ' (g, 1) = RS.whit φ (g, gf)
  cen : ∀ ψ ∈ T, RS.UnitCentral τ ψ
  Φf : Eisenstein.FinSB (m + 1 + 1)
  fm : Eisenstein.finMass Φf 1 ≠ 0
  L : ℝ → ℝ
  Lpos : ∀ σ : ℝ, 1 < σ → 0 < L σ
  rel : ∀ Z ∈ T, ∀ (Φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1 + 1)), ℂ))
    (Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ), (∀ x, Φ x = Φr x) → (∀ x, 0 ≤ Φr x) →
      ∀ σ : ℝ, 1 < σ → AI σ (fun g => RS.whit Z (g, 1)) Φr < ⊤ ∧
        RSGlobal.rsInt (rsMeasure (m + 1 + 1)) (fun g => Z g * starRingEnd ℂ (Z g)) Φ Φf σ =
          (L σ : ℂ) * ((AI σ (fun g => RS.whit Z (g, 1)) Φr).toReal : ℂ)

theorem tendsto_re_of {f : ℝ → ℝ} {F : ℂ → ℂ} {R : ℂ} (hF : Tendsto F (𝓝[≠] 1) (𝓝 R))
    (hfF : ∀ σ : ℝ, 1 < σ → F σ = f σ) : Tendsto f (𝓝[>] 1) (𝓝 R.re) ∧ R.im = 0 := by
  have hc : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h
      have h' : (σ : ℂ) = 1 := h
      exact (ne_of_gt hσ) (by exact_mod_cast h')
  have h1 : Tendsto (fun σ : ℝ => ((f σ : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 R) :=
    (hF.comp hc).congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact hfF σ hσ)
  refine ⟨?_, ?_⟩
  · have := (Complex.continuous_re.tendsto R).comp h1
    simp only [Function.comp_def, Complex.ofReal_re] at this
    exact this
  · have h2 := (Complex.continuous_im.tendsto R).comp h1
    simp only [Function.comp_def, Complex.ofReal_im] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds

theorem integral_mul_conj_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) (Z : X → ℂ) :
    ∫ g, Z g * starRingEnd ℂ (Z g) ∂μ = ((∫ g, ‖Z g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem integrable_iff_PI {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hWc : Continuous W) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ‖W (blkGL (m + 1) 1 (iwPt p))‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas (m + 1)) ↔ PI 1 W 1 < ⊤ := by
  have hc : Continuous fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ‖W (blkGL (m + 1) 1 (iwPt p))‖ ^ 2 * Real.exp (-rhoB p.1) :=
    ((hWc.comp ((continuous_blkGL (m + 1) 1).comp (continuous_iwPt _))).norm.pow 2).mul
      (Real.continuous_exp.comp ((continuous_rhoB _).comp continuous_fst).neg)
  rw [Integrable, and_iff_right hc.aestronglyMeasurable, HasFiniteIntegral]
  unfold PI
  have : ∀ p : (Fin (m + 1) → ℝ) × Ksub (m + 1),
      ‖‖W (blkGL (m + 1) 1 (iwPt p))‖ ^ 2 * Real.exp (-rhoB p.1)‖ₑ =
        ENNReal.ofReal (Real.exp ((1 - 1) * ∑ i, p.1 i - rhoB p.1)) *
          ‖W (blkGL (m + 1) 1 (iwPt p) * 1)‖ₑ ^ 2 := by
    intro p
    rw [Real.enorm_eq_ofReal (by positivity), mul_one, mul_comm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    ring_nf
  simp only [this]

end Main1

section Main2

variable {m : ℕ} {V W₀ : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)} {φ : AdelicGL (m + 1 + 1) → ℂ}
  {gf : GL (Fin (m + 1 + 1)) FiniteAdeles} {τ : ℝ}

theorem F_lim (hVW : IsAutomorphicRep V W₀) (hcV : ∀ ψ ∈ V, IsCuspForm ψ) (h6 : S6 V φ gf τ)
    {Z : AdelicGL (m + 1 + 1) → ℂ} (hZ : Z ∈ h6.T) {Φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1 + 1)), ℂ)}
    {Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦ : ∀ x, Φ x = Φr x) (hΦ0 : ∀ x, 0 ≤ Φr x) :
    Tendsto (fun σ : ℝ => (σ - 1) * h6.L σ * (AI σ (fun g => RS.whit Z (g, 1)) Φr).toReal) (𝓝[>] 1)
      (𝓝 ((∫ x, Φr x) * (Eisenstein.finMass h6.Φf 1 / ((m + 1 + 1 : ℕ) : ℂ)).re *
        ∫ g, ‖Z g‖ ^ 2 ∂rsMeasure (m + 1 + 1))) ∧
    (∫ x, Φr x) * (Eisenstein.finMass h6.Φf 1 / ((m + 1 + 1 : ℕ) : ℂ)).im *
      ∫ g, ‖Z g‖ ^ 2 ∂rsMeasure (m + 1 + 1) = 0 := by
  have hZV := h6.le hZ
  obtain ⟨-, -, hlim⟩ := RSGlobal.rs_global hVW (by omega) hZV (hcV _ hZV)
    (hVW.1 _ hZV).toSmoothAuto Φ h6.Φf
  set c₀ := Eisenstein.finMass h6.Φf 1 / ((m + 1 + 1 : ℕ) : ℂ)
  have hIΦ : ∫ v, Φ v = ((∫ x, Φr x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ hΦ)
  rw [hIΦ, integral_mul_conj_eq] at hlim
  have hR : ((∫ x, Φr x : ℝ) : ℂ) * Eisenstein.finMass h6.Φf 1 / ((m + 1 + 1 : ℕ) : ℂ) *
      ((∫ g, ‖Z g‖ ^ 2 ∂rsMeasure (m + 1 + 1) : ℝ) : ℂ) =
      ((∫ x, Φr x : ℝ) : ℂ) * c₀ * ((∫ g, ‖Z g‖ ^ 2 ∂rsMeasure (m + 1 + 1) : ℝ) : ℂ) := by
    simp only [c₀]
    ring
  rw [hR] at hlim
  obtain ⟨h1, h2⟩ := tendsto_re_of
    (f := fun σ : ℝ => (σ - 1) * h6.L σ * (AI σ (fun g => RS.whit Z (g, 1)) Φr).toReal) hlim
    (fun σ hσ => by
      rw [(h6.rel Z hZ Φ Φr hΦ hΦ0 σ hσ).2]
      push_cast
      ring)
  refine ⟨?_, ?_⟩
  · convert h1 using 2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
  · convert h2 using 1
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, add_zero, sub_zero]
    ring

theorem eps_lim (hVW : IsAutomorphicRep V W₀) (hcV : ∀ ψ ∈ V, IsCuspForm ψ) (h6 : S6 V φ gf τ)
    {Φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1 + 1)), ℂ)}
    {Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦ : ∀ x, Φ x = Φr x) (hΦ0 : ∀ x, 0 ≤ Φr x)
    (htop : ∀ M : ℝ≥0∞, M < ⊤ → ∀ᶠ σ in 𝓝[>] (1 : ℝ),
      M < AI σ (fun g => RS.whit h6.φ' (g, 1)) Φr) :
    Tendsto (fun σ : ℝ => (σ - 1) * h6.L σ) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨hF, -⟩ := F_lim hVW hcV h6 h6.mem hΦ hΦ0
  set a : ℝ → ℝ := fun σ => (AI σ (fun g => RS.whit h6.φ' (g, 1)) Φr).toReal
  have ha : Tendsto a (𝓝[>] 1) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [htop (ENNReal.ofReal b) ENNReal.ofReal_lt_top, self_mem_nhdsWithin] with σ hσ hσ1
    have hfin := (h6.rel _ h6.mem Φ Φr hΦ hΦ0 σ hσ1).1
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hσ.le
  have hdiv := hF.div_atTop ha
  refine squeeze_zero' ?_ ?_ hdiv
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact mul_nonneg (by linarith [show (1 : ℝ) < σ from hσ]) (h6.Lpos σ hσ).le
  · filter_upwards [self_mem_nhdsWithin, ha.eventually_gt_atTop 0] with σ hσ hapos
    rw [le_div_iff₀ hapos]

end Main2

section Main3

variable {m : ℕ}

def HCen (V : GL (Fin (m + 1 + 1)) ℝ → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ g g' : GL (Fin (m + 1 + 1)) ℝ,
    (g' : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
      c • (g : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) → ‖V g'‖ = ‖V g‖

theorem AI_local {ε : ℂ} (hε : starRingEnd ℂ ε = -ε) (hε0 : ε ≠ 0) :
    ∃ (mp : Blk m → ℝ) (w : Op (m + 1 + 1)) (ιA ιB : Type) (_ : Fintype ιA) (_ : Fintype ιB)
      (A : ιA → Op (m + 1 + 1)) (B : ιB → Op (m + 1 + 1)) (K : ℝ),
      Mult ε (fun x => x.det * mp x) w ∧
      (∀ x : Blk m, {t : ℝ | mp (x + t • (1 : Blk m)) = 0}.Finite) ∧
      ∀ e : ℝ, 0 < e → ∃ (Φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1 + 1)), ℂ))
        (Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ),
        (∀ x, Φ x = Φr x) ∧ Continuous Φr ∧ (∀ x, 0 ≤ Φr x) ∧ 0 < ∫ x, Φr x ∧
        ∀ (W : GL (Fin (m + 1 + 1)) ℝ → ℂ), Smooth W → Whit ε W →
          (∀ o : Op (m + 1 + 1), HCen (o.evalR W)) → ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
          AI σ (w.evalR W) Φr ≤ ENNReal.ofReal K * ∑ a, AI (σ + 2) ((A a).evalR W) Φr +
            ENNReal.ofReal e * ∑ b, AI σ ((B b).evalR W) Φr := by
  obtain ⟨mp, w, w', ιA, ιB, _, _, A, B, C, hw, -, hfin, hloc⟩ := local_ineq (m := m) hε0
  obtain ⟨φ₀, hφs, hφc, h0, hφ0, hsupp, hφ32⟩ := exists_phi0
  have hI : 0 < ∫ z, φ₀ z :=
    hφs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hφc (fun z => hφ0 z) hφ32.ne'
  set I := ∫ z, φ₀ z
  set Kφ := Real.exp (4 * ((m + 1 + 1 : ℕ) : ℝ) * Real.log 2)
  refine ⟨mp, w, ιA, ιB, inferInstance, inferInstance, A, B, 2 * Kφ * C, hw, hfin, fun e he => ?_⟩
  obtain ⟨δ, hδ, hδloc⟩ := hloc e he
  obtain ⟨η, hηs, hη0, hηt, hηi⟩ := exists_bump_eta (r := m + 1) (half_pos hδ)
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hηt
  have hηδ : ∀ y, η y ≠ 0 → ‖y‖ < δ := by
    intro y hy
    have := hηt (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  obtain ⟨Φ, Φr, hΦ, hΦc, hΦ0, hsnoc, hΦi⟩ :=
    exists_tate_test hφs hφc h0 hφ0 hφ32 hηs hηc hη0 hηi
  refine ⟨Φ, Φr, hΦ, hΦc, hΦ0, hΦi, fun W hWs hWw hcen σ hσ1 hσ2 => ?_⟩
  have hpos : ∀ z, φ₀ z ≠ 0 → 0 < z := fun z hz => by linarith [(hsupp z hz).1]
  have tate : ∀ (o : Op (m + 1 + 1)) (s : ℝ),
      (iwC (haarB (m + 1 + 1)) : ℝ≥0∞) * AI s (o.evalR W) Φr =
        (iwC (haarB (m + 1)) : ℝ≥0∞) * (TI (m := m) s φ₀ * QI s (o.evalR W) η) := fun o s =>
    AI_tate hε (continuous_of_smooth' (smooth_evalR o hWs)) (whit_evalR o hWw) (hcen o) hΦc
      hφs.continuous.measurable hφ0 hpos hηs.continuous.measurable hsnoc s
  set c1 : ℝ≥0∞ := (iwC (haarB (m + 1)) : ℝ≥0∞)
  set c2 : ℝ≥0∞ := (iwC (haarB (m + 1 + 1)) : ℝ≥0∞)
  obtain ⟨hT1, -⟩ := TI_bounds (m := m) hφs.continuous hφc hφ0 hsupp
    (σ := σ + 2) (by linarith) (by linarith)
  obtain ⟨-, hT2⟩ := TI_bounds (m := m) hφs.continuous hφc hφ0 hsupp hσ1 (by linarith)
  have hA : ∀ a, ENNReal.ofReal (I / 2) * (c1 * QI (σ + 2) ((A a).evalR W) η) ≤
      c2 * AI (σ + 2) ((A a).evalR W) Φr := by
    intro a
    rw [tate]
    calc ENNReal.ofReal (I / 2) * (c1 * QI (σ + 2) ((A a).evalR W) η)
        ≤ TI (m := m) (σ + 2) φ₀ * (c1 * QI (σ + 2) ((A a).evalR W) η) := by gcongr
      _ = c1 * (TI (m := m) (σ + 2) φ₀ * QI (σ + 2) ((A a).evalR W) η) := by ring
  have hloc' := hδloc W hWs hWw σ η hηs.continuous.measurable hη0 hηδ
  have hc2 : c2 ≠ 0 := iwC_coe_ne_zero
  have hc2' : c2 ≠ ⊤ := ENNReal.coe_ne_top
  have hI2 : ENNReal.ofReal (I / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hI)).ne'
  have hI2' : ENNReal.ofReal (I / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKC : ENNReal.ofReal (Kφ * I) * ENNReal.ofReal C =
      ENNReal.ofReal (I / 2) * ENNReal.ofReal (2 * Kφ * C) := by
    have hK0 : 0 ≤ Kφ := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero hI2 hc2) (ENNReal.mul_ne_top hI2' hc2')).mp ?_
  calc ENNReal.ofReal (I / 2) * c2 * AI σ (w.evalR W) Φr
      = ENNReal.ofReal (I / 2) * (c1 * (TI (m := m) σ φ₀ * QI σ (w.evalR W) η)) := by
        rw [← tate, mul_assoc]
    _ ≤ ENNReal.ofReal (I / 2) * (c1 * (TI (m := m) σ φ₀ *
        (ENNReal.ofReal C * ∑ a, QI (σ + 2) ((A a).evalR W) η +
          ENNReal.ofReal e * ∑ b, QI σ ((B b).evalR W) η))) := by gcongr
    _ = TI (m := m) σ φ₀ * ENNReal.ofReal C *
          ∑ a, ENNReal.ofReal (I / 2) * (c1 * QI (σ + 2) ((A a).evalR W) η) +
        ENNReal.ofReal (I / 2) * ENNReal.ofReal e *
          ∑ b, c1 * (TI (m := m) σ φ₀ * QI σ ((B b).evalR W) η) := by
        simp only [Finset.mul_sum]
        ring_nf
        simp only [Finset.mul_sum]
        ring_nf
    _ ≤ ENNReal.ofReal (Kφ * I) * ENNReal.ofReal C * ∑ a, c2 * AI (σ + 2) ((A a).evalR W) Φr +
        ENNReal.ofReal (I / 2) * ENNReal.ofReal e * ∑ b, c2 * AI σ ((B b).evalR W) Φr := by
        exact add_le_add (mul_le_mul' (mul_le_mul' hT2 le_rfl) (Finset.sum_le_sum fun a _ => hA a))
          (mul_le_mul' le_rfl (Finset.sum_le_sum fun b _ => le_of_eq (tate (B b) σ).symm))
    _ = ENNReal.ofReal (I / 2) * c2 * (ENNReal.ofReal (2 * Kφ * C) *
          ∑ a, AI (σ + 2) ((A a).evalR W) Φr + ENNReal.ofReal e * ∑ b, AI σ ((B b).evalR W) Φr) := by
        rw [hKC, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

end Main3

section Main4

variable {m : ℕ} {V W₀ : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)} {φ : AdelicGL (m + 1 + 1) → ℂ}
  {gf : GL (Fin (m + 1 + 1)) FiniteAdeles} {τ : ℝ}

theorem lim_le {ιA ιB : Type} [Fintype ιA] [Fintype ιB] {fX : ℝ → ℝ} {fA : ιA → ℝ → ℝ}
    {fB : ιB → ℝ → ℝ} {ℓX : ℝ} {ℓB : ιB → ℝ} {K e : ℝ} (hX : Tendsto fX (𝓝[>] 1) (𝓝 ℓX))
    (hA : ∀ a, Tendsto (fA a) (𝓝[>] 1) (𝓝 0)) (hB : ∀ b, Tendsto (fB b) (𝓝[>] 1) (𝓝 (ℓB b)))
    (hle : ∀ᶠ σ in 𝓝[>] (1 : ℝ), fX σ ≤ K * ∑ a, fA a σ + e * ∑ b, fB b σ) :
    ℓX ≤ e * ∑ b, ℓB b := by
  have hR : Tendsto (fun σ => K * ∑ a, fA a σ + e * ∑ b, fB b σ) (𝓝[>] 1)
      (𝓝 (K * ∑ a : ιA, (0 : ℝ) + e * ∑ b, ℓB b)) :=
    ((tendsto_finsetSum _ fun a _ => hA a).const_mul K).add
      ((tendsto_finsetSum _ fun b _ => hB b).const_mul e)
  have := le_of_tendsto_of_tendsto hX hR hle
  simpa using this

theorem whitL2_mul_of (hVW : IsAutomorphicRep V W₀) (hcV : ∀ ψ ∈ V, IsCuspForm ψ)
    (h6 : S6 V φ gf τ) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ‖RS.whit φ (blkGL (m + 1) 1 (iwPt p), gf)‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas (m + 1)) := by
  set ε : ℂ := -(2 * Real.pi * Complex.I)
  have hε : starRingEnd ℂ ε = -ε := RS.conj_two_pi_I
  have hε0 : ε ≠ 0 := by
    simp only [ε, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hA : ∀ ψ ∈ h6.T, IsAutomorphicForm ψ := fun ψ hψ => hVW.1 ψ (h6.le hψ)
  have Ws : ∀ ψ ∈ h6.T, Smooth fun g => RS.whit ψ (g, 1) := fun ψ hψ =>
    smooth_whit (hA ψ hψ).realSmooth (hA ψ hψ).whitOK 1
  have Ww : ∀ ψ ∈ h6.T, Whit ε fun g => RS.whit ψ (g, 1) := fun ψ hψ =>
    RS.whit_Whit (r := m + 1) (hA ψ hψ).whitOK 1
  have word : ∀ (o : Op (m + 1 + 1)) {ψ}, ψ ∈ h6.T →
      (fun g => RS.whit (o.evalL ψ) (g, 1)) = o.evalR fun g => RS.whit ψ (g, 1) :=
    fun o ψ hψ => whit_evalL hA h6.lie o hψ 1
  have memT : ∀ o : Op (m + 1 + 1), o.evalL h6.φ' ∈ h6.T := fun o => evalL_mem h6.lie o h6.mem
  set W' : GL (Fin (m + 1 + 1)) ℝ → ℂ := fun g => RS.whit h6.φ' (g, 1)
  have hW'c : Continuous W' := continuous_whit_one (hA _ h6.mem).whitOK
  have hcenO : ∀ o : Op (m + 1 + 1), HCen (o.evalR W') := by
    intro o
    rw [← word o h6.mem]
    exact hcen_whit (h6.cen _ (memT o))
  have hWeq : (fun g => RS.whit φ (g, gf)) = W' := funext fun g => (h6.eq g).symm
  have hWc : Continuous fun g : GL (Fin (m + 1 + 1)) ℝ => RS.whit φ (g, gf) := by
    rw [hWeq]
    exact hW'c
  refine (integrable_iff_PI hWc).mpr ?_
  rw [hWeq]
  by_contra hPI
  rw [not_lt_top_iff] at hPI
  obtain ⟨ΦG, ΦGr, hG, hGc, hG0, hTK, hGi⟩ := exists_G_test (m := m)
  obtain ⟨E, hEf, hEc, hE⟩ := exists_E hVW (h6.le h6.mem)
  have htop1 : AI 1 W' ΦGr = ⊤ := AI_one_top hW'c (hcenO Op.one) E hEc hE hPI hGc hTK
  have hlimL := eps_lim hVW hcV h6 hG hG0 (fun M hM => AI_tendsto_top hW'c hGc htop1 hM)
  obtain ⟨mp, w, ιA, ιB, _, _, A, B, K, hw, hfin, hloc⟩ := AI_local (m := m) hε hε0
  set c₀ := Eisenstein.finMass h6.Φf 1 / ((m + 1 + 1 : ℕ) : ℂ)
  set nX := ∫ g, ‖(w.evalL h6.φ') g‖ ^ 2 ∂rsMeasure (m + 1 + 1)
  set S := ∑ b, ∫ g, ‖((B b).evalL h6.φ') g‖ ^ 2 ∂rsMeasure (m + 1 + 1)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => integral_nonneg fun g => by positivity
  have hnX0 : 0 ≤ nX := integral_nonneg fun g => by positivity
  have hIoc : Set.Ioc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  have key : ∀ e : ℝ, 0 < e → ∃ Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ, 0 < ∫ x, Φr x ∧
      (∫ x, Φr x) * c₀.re * nX ≤ e * ∑ b, (∫ x, Φr x) * c₀.re *
        ∫ g, ‖((B b).evalL h6.φ') g‖ ^ 2 ∂rsMeasure (m + 1 + 1) := by
    intro e he
    obtain ⟨Φ, Φr, hΦ, hΦc, hΦ0, hΦi, hineq⟩ := hloc e he
    refine ⟨Φr, hΦi, ?_⟩
    have fin : ∀ (o : Op (m + 1 + 1)) (σ : ℝ), 1 < σ → AI σ (o.evalR W') Φr ≠ ⊤ := by
      intro o σ hσ
      rw [← word o h6.mem]
      exact (h6.rel _ (memT o) Φ Φr hΦ hΦ0 σ hσ).1.ne
    have lim : ∀ o : Op (m + 1 + 1), Tendsto
        (fun σ : ℝ => (σ - 1) * h6.L σ * (AI σ (o.evalR W') Φr).toReal) (𝓝[>] 1)
        (𝓝 ((∫ x, Φr x) * c₀.re * ∫ g, ‖(o.evalL h6.φ') g‖ ^ 2 ∂rsMeasure (m + 1 + 1))) := by
      intro o
      have := (F_lim hVW hcV h6 (memT o) hΦ hΦ0).1
      rw [word o h6.mem] at this
      exact this
    have limA : ∀ a, Tendsto
        (fun σ : ℝ => (σ - 1) * h6.L σ * (AI (σ + 2) ((A a).evalR W') Φr).toReal) (𝓝[>] 1)
        (𝓝 0) := by
      intro a
      set Ma := (AI 3 ((A a).evalR W') Φr).toReal + (AI 4 ((A a).evalR W') Φr).toReal
      have hM : Tendsto (fun σ : ℝ => (σ - 1) * h6.L σ * Ma) (𝓝[>] 1) (𝓝 0) := by
        have := hlimL.mul_const Ma
        simpa using this
      refine squeeze_zero' ?_ ?_ hM
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact mul_nonneg (mul_nonneg (by linarith [show (1 : ℝ) < σ from hσ])
          (h6.Lpos σ hσ).le) ENNReal.toReal_nonneg
      · filter_upwards [hIoc] with σ hσ
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith [hσ.1]) (h6.Lpos σ hσ.1).le)
        have hc := continuous_of_smooth' (smooth_evalR (A a) (Ws _ h6.mem))
        have h1 := AI_shift_le hc hΦc (a := 3) (b := 4) (s := σ + 2) (by linarith [hσ.1])
          (by linarith [hσ.2])
        calc (AI (σ + 2) ((A a).evalR W') Φr).toReal
            ≤ (AI 3 ((A a).evalR W') Φr + AI 4 ((A a).evalR W') Φr).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ 3 (by norm_num),
                fin _ 4 (by norm_num)⟩) h1
          _ = Ma := ENNReal.toReal_add (fin _ 3 (by norm_num)) (fin _ 4 (by norm_num))
    have hle : ∀ᶠ σ in 𝓝[>] (1 : ℝ),
        (σ - 1) * h6.L σ * (AI σ (w.evalR W') Φr).toReal ≤
          max K 0 * ∑ a, (σ - 1) * h6.L σ * (AI (σ + 2) ((A a).evalR W') Φr).toReal +
            e * ∑ b, (σ - 1) * h6.L σ * (AI σ ((B b).evalR W') Φr).toReal := by
      filter_upwards [hIoc] with σ hσ
      have hσ1 : 1 < σ := hσ.1
      have h1 := hineq W' (Ws _ h6.mem) (Ww _ h6.mem) hcenO σ hσ1.le hσ.2
      have hfA : ∀ a ∈ Finset.univ, AI (σ + 2) ((A a).evalR W') Φr ≠ ⊤ :=
        fun a _ => fin _ _ (by linarith)
      have hfB : ∀ b ∈ Finset.univ, AI σ ((B b).evalR W') Φr ≠ ⊤ := fun b _ => fin _ _ hσ1
      have hR : ENNReal.ofReal K * ∑ a, AI (σ + 2) ((A a).evalR W') Φr +
          ENNReal.ofReal e * ∑ b, AI σ ((B b).evalR W') Φr ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr hfA), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr hfB)⟩
      have h2 := ENNReal.toReal_mono hR h1
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr hfA)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr hfB)), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_sum hfA, ENNReal.toReal_sum hfB, ENNReal.toReal_ofReal',
        ENNReal.toReal_ofReal he.le] at h2
      have hpos : 0 ≤ (σ - 1) * h6.L σ := mul_nonneg (by linarith) (h6.Lpos σ hσ1).le
      calc (σ - 1) * h6.L σ * (AI σ (w.evalR W') Φr).toReal
          ≤ (σ - 1) * h6.L σ * (max K 0 * ∑ a, (AI (σ + 2) ((A a).evalR W') Φr).toReal +
              e * ∑ b, (AI σ ((B b).evalR W') Φr).toReal) := mul_le_mul_of_nonneg_left h2 hpos
        _ = _ := by
          rw [mul_add]
          congr 1
          · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    exact lim_le (lim w) limA (fun b => lim (B b)) hle
  have hnX : nX = 0 := by
    by_contra hne
    have hpos : 0 < nX := lt_of_le_of_ne hnX0 (Ne.symm hne)
    obtain ⟨hF1, hF2⟩ := F_lim hVW hcV h6 (memT w) hG hG0
    have him : c₀.im = 0 := by
      have := hF2
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hGi.ne'
        · exact h'
      · exact absurd h hpos.ne'
    have hre0 : 0 ≤ c₀.re := by
      have hge : 0 ≤ (∫ x, ΦGr x) * c₀.re * nX := by
        refine ge_of_tendsto hF1 ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact mul_nonneg (mul_nonneg (by linarith [show (1 : ℝ) < σ from hσ])
          (h6.Lpos σ hσ).le) ENNReal.toReal_nonneg
      by_contra hneg
      push Not at hneg
      have : (∫ x, ΦGr x) * c₀.re * nX < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hGi hneg) hpos
      linarith
    have hc₀ : c₀ ≠ 0 := div_ne_zero h6.fm (Nat.cast_ne_zero.mpr (by omega))
    have hre : 0 < c₀.re := by
      refine lt_of_le_of_ne hre0 fun h => hc₀ (Complex.ext ?_ ?_)
      · simpa using h.symm
      · simpa using him
    set e := nX / (2 * (S + 1))
    have he : 0 < e := div_pos hpos (by linarith)
    obtain ⟨Φr, hΦi, hk⟩ := key e he
    have hk' : (∫ x, Φr x) * c₀.re * nX ≤ (∫ x, Φr x) * c₀.re * (e * S) := by
      calc (∫ x, Φr x) * c₀.re * nX ≤ _ := hk
        _ = _ := by
          simp only [S, Finset.mul_sum]
          ring_nf
    have h3 : nX ≤ e * S := le_of_mul_le_mul_left hk' (mul_pos hΦi hre)
    have h4 : e * S < nX := by
      simp only [e]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hψX : w.evalL h6.φ' = 0 := by
    refine eq_zero_of_ip hVW (by omega) (h6.le (memT w)) (hcV _ (h6.le (memT w)))
      (h6.cen _ (memT w)) ?_
    rw [integral_mul_conj_eq]
    simp only [nX] at hnX
    rw [hnX, Complex.ofReal_zero]
  have h0 : w.evalR W' = 0 := by
    rw [← word w h6.mem, hψX]
    funext g
    exact RS.whit_zero _
  have hz : ∀ h : GL (Fin (m + 1)) ℝ, W' (blkGL (m + 1) 1 h) = 0 :=
    whit_blk_eq_zero hw hfin (Ws _ h6.mem) (Ww _ h6.mem) h0
  have : PI 1 W' 1 = 0 := by
    unfold PI
    simp only [mul_one, hz, enorm_zero]
    simp
  rw [this] at hPI
  exact ENNReal.zero_ne_top hPI

end Main4

end Selberg.Automorphic.Arch.WhitL2
