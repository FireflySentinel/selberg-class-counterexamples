module

public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp
public import SelbergOrthogonality.Automorphic.Measure.Unfold

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped SchwartzMap ENNReal ComplexOrder

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.Eisenstein Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal

variable {n : ℕ}

def eLast (n : ℕ) : Fin n → ℚ := fun i => if (i : ℕ) + 1 = n then 1 else 0

theorem eLast_ne_zero (hn : 0 < n) : eLast n ≠ 0 := by
  intro h
  have := congrFun h ⟨n - 1, Nat.sub_lt hn one_pos⟩
  simp [eLast] at this
  omega

def lastRow (γ : GL (Fin n) ℚ) : Fin n → ℚ :=
  Matrix.vecMul (eLast n) (γ : Matrix (Fin n) (Fin n) ℚ)

theorem lastRow_mul (a b : GL (Fin n) ℚ) :
    lastRow (a * b) = Matrix.vecMul (lastRow a) (b : Matrix (Fin n) (Fin n) ℚ) := by
  rw [lastRow, lastRow, Units.val_mul, Matrix.vecMul_vecMul]

theorem lastRow_one : lastRow (1 : GL (Fin n) ℚ) = eLast n := by
  rw [lastRow, Units.val_one, Matrix.vecMul_one]

def mira (n : ℕ) : Subgroup (GL (Fin n) ℚ) where
  carrier := {γ | lastRow γ = eLast n}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [lastRow_mul, ha]
    exact hb
  one_mem' := lastRow_one
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h := lastRow_mul a a⁻¹
    rw [mul_inv_cancel, lastRow_one, ha] at h
    exact h.symm

theorem mem_mira {γ : GL (Fin n) ℚ} : γ ∈ mira n ↔ lastRow γ = eLast n := Iff.rfl

theorem lastRow_eq_iff (a b : GL (Fin n) ℚ) : lastRow a = lastRow b ↔ b * a⁻¹ ∈ mira n := by
  rw [mem_mira, lastRow_mul]
  constructor
  · intro h
    rw [← h, ← lastRow_mul, mul_inv_cancel, lastRow_one]
  · intro h
    have e : b = b * a⁻¹ * a := by group
    conv_rhs => rw [e, lastRow_mul, lastRow_mul b a⁻¹, h]
    rfl

theorem lastRow_ne_zero (hn : 0 < n) (γ : GL (Fin n) ℚ) : lastRow γ ≠ 0 := by
  intro h
  apply eLast_ne_zero hn
  have e := lastRow_mul γ γ⁻¹
  rw [mul_inv_cancel, lastRow_one, h, Matrix.zero_vecMul] at e
  exact e

theorem exists_lastRow_eq (hn : 0 < n) {ξ : Fin n → ℚ} (hξ : ξ ≠ 0) :
    ∃ γ : GL (Fin n) ℚ, lastRow γ = ξ := by
  let f : Submodule.span ℚ {eLast n} ≃ₗ[ℚ] Submodule.span ℚ {ξ} :=
    (LinearEquiv.toSpanNonzeroSingleton ℚ (Fin n → ℚ) (eLast n) (eLast_ne_zero hn)).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton ℚ (Fin n → ℚ) ξ hξ)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have h1 : (LinearEquiv.toSpanNonzeroSingleton ℚ (Fin n → ℚ) (eLast n) (eLast_ne_zero hn)).symm
      ⟨eLast n, Submodule.mem_span_singleton_self _⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have hge : g (eLast n) = ξ := by
    have := hg ⟨eLast n, Submodule.mem_span_singleton_self _⟩
    rw [← this]
    simp only [f, LinearEquiv.trans_apply, h1, LinearEquiv.toSpanNonzeroSingleton_one]
  let M := LinearMap.toMatrix' (g : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
  let N := LinearMap.toMatrix' (g.symm : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
  have hMN : M * N = 1 := by
    simp only [M, N, ← LinearMap.toMatrix'_comp]
    rw [show ((g : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) ∘ₗ (g.symm : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))) =
      LinearMap.id from LinearMap.ext fun x => by simp]
    exact LinearMap.toMatrix'_id
  have hNM : N * M = 1 := by
    simp only [M, N, ← LinearMap.toMatrix'_comp]
    rw [show ((g.symm : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) ∘ₗ (g : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))) =
      LinearMap.id from LinearMap.ext fun x => by simp]
    exact LinearMap.toMatrix'_id
  refine ⟨⟨M.transpose, N.transpose, by rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hMN, Matrix.transpose_one]⟩, ?_⟩
  show Matrix.vecMul (eLast n) M.transpose = ξ
  rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  exact hge

def cosRow (c : Cos (mira n)) : Fin n → ℚ := lastRow (rep c)

theorem rightRel_rep (γ : GL (Fin n) ℚ) :
    QuotientGroup.rightRel (mira n) (rep (Quotient.mk _ γ : Cos (mira n))) γ :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel (mira n)) γ))

theorem cosRow_mk (γ : GL (Fin n) ℚ) : cosRow (Quotient.mk _ γ : Cos (mira n)) = lastRow γ := by
  have h := rightRel_rep γ
  rw [QuotientGroup.rightRel_apply] at h
  exact (lastRow_eq_iff _ _).mpr h

theorem cosRow_injective : Function.Injective (cosRow (n := n)) := by
  intro c c' h
  have hr : QuotientGroup.rightRel (mira n) (rep c) (rep c') := by
    rw [QuotientGroup.rightRel_apply]
    exact (lastRow_eq_iff _ _).mp h
  rw [← Quotient.out_eq c, ← Quotient.out_eq c']
  exact Quotient.sound hr

def cosEquiv (hn : 0 < n) : Cos (mira n) ≃ ({ξ : Fin n → ℚ | ξ ≠ 0} : Set (Fin n → ℚ)) :=
  Equiv.ofBijective (fun c => ⟨cosRow c, lastRow_ne_zero hn _⟩)
    ⟨fun c c' h => cosRow_injective (congrArg Subtype.val h), fun ξ => by
      obtain ⟨γ, hγ⟩ := exists_lastRow_eq hn ξ.2
      exact ⟨Quotient.mk _ γ, Subtype.ext ((cosRow_mk γ).trans hγ)⟩⟩

theorem tsum_ite_eq_tsum_cos {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (hn : 0 < n)
    (f : (Fin n → ℚ) → M) :
    ∑' ξ, (if ξ = 0 then 0 else f ξ) = ∑' c : Cos (mira n), f (cosRow c) := by
  calc ∑' ξ, (if ξ = 0 then 0 else f ξ)
      = ∑' x : ({ξ : Fin n → ℚ | ξ ≠ 0} : Set (Fin n → ℚ)), f x := by
        rw [tsum_subtype {ξ : Fin n → ℚ | ξ ≠ 0} f]
        refine tsum_congr fun ξ => ?_
        by_cases h : ξ = 0 <;> simp [h, Set.indicator]
    _ = ∑' c : Cos (mira n), f ((cosEquiv hn) c).1 := ((cosEquiv hn).tsum_eq (fun x => f x.1)).symm
    _ = ∑' c : Cos (mira n), f (cosRow c) := rfl

def term (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (t : ℝ) (ξ : Fin n → ℚ) : ℂ :=
  Φ (WithLp.toLp 2 (Matrix.vecMul (t • ratToR ξ) (g.1 : Matrix (Fin n) (Fin n) ℝ))) *
    finPart Φf g.2 ξ

theorem hasSum_term (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) {t : ℝ} (ht : 0 < t) :
    HasSum (term Φ Φf g t) (thetaA Φ Φf g t) := by
  let σ := Setup.mk' Φf g
  have h := hasSum_of_lattice σ.K_pos σ.D₁_pos (G := term Φ Φf g t) ?_ (σ.hasSum_class Φ ht)
  · exact h.summable.hasSum
  · intro ξ hξ
    exact finPart_support Φf g.2 σ.hD' ξ (right_ne_zero_of_mul hξ)

theorem term_zero (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (t : ℝ) :
    term Φ Φf g t 0 = Φ 0 * Φf.Φ 0 := by
  have h1 : ratToR (0 : Fin n → ℚ) = 0 := by funext i; simp [ratToR]
  have h2 : ratToAf (0 : Fin n → ℚ) = 0 := by funext i; simp [ratToAf]
  simp only [term, finPart, h1, h2, smul_zero, Matrix.zero_vecMul]
  rfl

theorem term_lastRow (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (t : ℝ)
    (γ : GL (Fin n) ℚ) : term Φ Φf g t (lastRow γ) = term Φ Φf (γ • g) t (eLast n) := by
  rw [smul_def]
  symm
  simp only [term, lastRow, rationalPoint, Prod.fst_mul, Prod.snd_mul, Units.val_mul, coe_map_GL,
    finPart]
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.smul_vecMul, ratToR_vecMul,
    ratToAf_vecMul]

theorem eq_norm_of_nonneg {z : ℂ} (h : 0 ≤ z) : z = (‖z‖ : ℂ) := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hi])
  rw [e, Complex.norm_real, Real.norm_of_nonneg hr]

theorem term_nonneg {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x) (hΦf : ∀ x, 0 ≤ Φf.Φ x)
    (g : AdelicGL n) (t : ℝ) (ξ : Fin n → ℚ) : 0 ≤ term Φ Φf g t ξ :=
  mul_nonneg (hΦ _) (hΦf _)

def thetaRest (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (t : ℝ) : ℝ :=
  ∑' ξ, if ξ = 0 then 0 else ‖term Φ Φf g t ξ‖

theorem hasSum_thetaRest {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) (g : AdelicGL n) {t : ℝ} (ht : 0 < t) :
    HasSum (fun ξ => if ξ = 0 then 0 else ‖term Φ Φf g t ξ‖) (thetaRest Φ Φf g t) ∧
      thetaA Φ Φf g t - Φ 0 * Φf.Φ 0 = (thetaRest Φ Φf g t : ℂ) := by
  have hs := hasSum_term Φ Φf g ht
  have hT : (term Φ Φf g t) = fun ξ => ((‖term Φ Φf g t ξ‖ : ℝ) : ℂ) :=
    funext fun ξ => eq_norm_of_nonneg (term_nonneg hΦ hΦf g t ξ)
  have hsR : HasSum (fun ξ => ‖term Φ Φf g t ξ‖) (thetaA Φ Φf g t).re := by
    have := Complex.reCLM.hasSum hs
    rw [hT] at this
    simpa using this
  have hθ : thetaA Φ Φf g t = ((thetaA Φ Φf g t).re : ℂ) := by
    have h2 : HasSum (term Φ Φf g t) ((thetaA Φ Φf g t).re : ℂ) := by
      rw [hT]
      exact Complex.hasSum_ofReal.mpr hsR
    exact hs.unique h2
  have hi := hasSum_ite_sub_hasSum hsR 0
  have h0 : Φ 0 * Φf.Φ 0 = ((‖term Φ Φf g t 0‖ : ℝ) : ℂ) :=
    (term_zero Φ Φf g t).symm.trans (eq_norm_of_nonneg (term_nonneg hΦ hΦf g t 0))
  refine ⟨hi.summable.hasSum, ?_⟩
  rw [thetaRest, hi.tsum_eq, h0]
  conv_lhs => rw [hθ]
  push_cast
  ring

def fR (Φ : 𝓢(Euc n, ℂ)) (σ : ℝ) (y : GL (Fin n) ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((n : ℝ) * σ - 1) *
    ‖Φ (WithLp.toLp 2 (Matrix.vecMul (t • ratToR (eLast n)) (y : Matrix (Fin n) (Fin n) ℝ)))‖)

def fs (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ) (g : AdelicGL n) : ℝ≥0∞ :=
  fR Φ σ g.1 * ‖finPart Φf g.2 (eLast n)‖ₑ

theorem continuous_finPart (Φf : FinSB n) (ξ : Fin n → ℚ) :
    Continuous fun h : GL (Fin n) FiniteAdeles => finPart Φf h ξ := by
  refine continuous_iff_continuousAt.2 fun h₀ => ?_
  have hU : {h : GL (Fin n) FiniteAdeles | h₀⁻¹ * h ∈ congrSet n (Φf.N * Φf.M)} ∈ 𝓝 h₀ := by
    refine ((isOpen_congrSet (Φf.N * Φf.M)).preimage
      (continuous_const.mul continuous_id)).mem_nhds ?_
    show h₀⁻¹ * h₀ ∈ congrSet n (Φf.N * Φf.M)
    rw [inv_mul_cancel]
    exact one_mem_congrSet (Φf.N * Φf.M)
  refine (continuousAt_const (y := finPart Φf h₀ ξ)).congr ?_
  filter_upwards [hU] with h hh
  have e : h₀ * (h₀⁻¹ * h) = h := mul_inv_cancel_left h₀ h
  have e2 := Φf.vecMul_congr hh (Matrix.vecMul (ratToAf ξ) (h₀ : Matrix (Fin n) (Fin n) FiniteAdeles))
  rw [Matrix.vecMul_vecMul, ← Units.val_mul, e] at e2
  exact e2.symm

theorem continuous_phiLine (Φ : 𝓢(Euc n, ℂ)) :
    Continuous fun p : GL (Fin n) ℝ × ℝ =>
      ‖Φ (WithLp.toLp 2 (Matrix.vecMul (p.2 • ratToR (eLast n))
        (p.1 : Matrix (Fin n) (Fin n) ℝ)))‖ :=
  (Φ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    ((continuous_snd.smul continuous_const).matrix_vecMul
      (Units.continuous_val.comp continuous_fst)))).norm

theorem measurable_fR (Φ : 𝓢(Euc n, ℂ)) (σ : ℝ) : Measurable (fR Φ σ) := by
  have hm : Measurable fun p : GL (Fin n) ℝ × ℝ => ENNReal.ofReal (p.2 ^ ((n : ℝ) * σ - 1) *
      ‖Φ (WithLp.toLp 2 (Matrix.vecMul (p.2 • ratToR (eLast n))
        (p.1 : Matrix (Fin n) (Fin n) ℝ)))‖) :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const _).mul
      (continuous_phiLine Φ).measurable)
  exact hm.lintegral_prod_right'

theorem measurable_fs (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ) : Measurable (fs Φ Φf σ) :=
  ((measurable_fR Φ σ).comp measurable_fst).mul
    (((continuous_finPart Φf (eLast n)).measurable.comp measurable_snd).enorm)

theorem lintegral_term (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ) (g : AdelicGL n) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((n : ℝ) * σ - 1) * ‖term Φ Φf g t (eLast n)‖) =
      fs Φ Φf σ g := by
  rw [fs, fR, ← lintegral_mul_const' _ _ enorm_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [term, norm_mul, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg
    (Real.rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)), ofReal_norm]

theorem continuous_term (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (ξ : Fin n → ℚ) :
    Continuous fun t : ℝ => term Φ Φf g t ξ :=
  (Φ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    ((continuous_id.smul continuous_const).matrix_vecMul continuous_const))).mul continuous_const

theorem eisenstein_eq_tsum (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {σ : ℝ} (hσ : 1 < σ) (g : AdelicGL n) :
    (∑' c : Cos (mira n), fs Φ Φf σ (rep c • g)) ≠ ⊤ ∧
      eisenstein Φ Φf g σ = ((∑' c : Cos (mira n), fs Φ Φf σ (rep c • g)).toReal : ℂ) := by
  obtain ⟨hk, hf, hf₀⟩ := chosenPair_spec hn Φ Φf g
  set P := chosenPair hn Φ Φf g with hP
  have hs : P.k < ((n : ℂ) * (σ : ℂ)).re := by
    rw [hk]
    have e : ((n : ℂ) * (σ : ℂ)).re = n * σ := by simp
    rw [e]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  obtain ⟨hconv, hmel⟩ := P.hasMellin hs
  set a : ℝ := (n : ℝ) * σ - 1 with ha
  set h : ℝ → ℝ := fun t => t ^ a * thetaRest Φ Φf g t with hh
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ ((n : ℂ) * (σ : ℂ) - 1) • (P.f t - P.f₀) = ((h t : ℝ) : ℂ) := by
    intro t ht
    rw [hf t ht, hf₀, (hasSum_thetaRest hΦ hΦf g ht).2, smul_eq_mul]
    have e : ((n : ℂ) * (σ : ℂ) - 1) = ((a : ℝ) : ℂ) := by rw [ha]; push_cast; ring
    rw [e, ← Complex.ofReal_cpow (le_of_lt ht), ← Complex.ofReal_mul]
  have hint : IntegrableOn (fun t => ((h t : ℝ) : ℂ)) (Ioi 0) :=
    hconv.congr_fun hpt measurableSet_Ioi
  have hintR : IntegrableOn h (Ioi 0) := by simpa using hint.re
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
      (tsum_nonneg fun ξ => by split_ifs <;> simp)
  have hE : eisenstein Φ Φf g σ = ∫ t in Ioi (0 : ℝ), ((h t : ℝ) : ℂ) := by
    rw [eisenstein, dite_eq_left hn, ← hmel]
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hL : ∫ t in Ioi (0 : ℝ), h t = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)) hintR.aestronglyMeasurable
  have hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) ≠ ⊤ := hintR.lintegral_lt_top.ne
  have hsum : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t) =
      ∑' c : Cos (mira n), fs Φ Φf σ (rep c • g) := by
    have hpt2 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (h t) = ∑' c : Cos (mira n),
        ENNReal.ofReal (t ^ a * ‖term Φ Φf (rep c • g) t (eLast n)‖) := by
      intro t ht
      have hS := (hasSum_thetaRest hΦ hΦf g ht).1
      show ENNReal.ofReal (t ^ a * thetaRest Φ Φf g t) = _
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _), thetaRest,
        ENNReal.ofReal_tsum_of_nonneg (fun ξ => by split_ifs <;> simp) hS.summable]
      have e3 : ∀ ξ, ENNReal.ofReal (if ξ = 0 then 0 else ‖term Φ Φf g t ξ‖) =
          if ξ = 0 then 0 else ENNReal.ofReal ‖term Φ Φf g t ξ‖ := fun ξ => by
        split_ifs <;> simp
      simp only [e3]
      rw [tsum_ite_eq_tsum_cos hn, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun c => ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _), cosRow, term_lastRow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt2, lintegral_tsum]
    · exact tsum_congr fun c => lintegral_term Φ Φf σ (rep c • g)
    · intro c
      exact (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const a).mul
        (continuous_term Φ Φf (rep c • g) (eLast n)).norm.measurable)).aemeasurable
  refine ⟨hsum ▸ hfin, ?_⟩
  rw [hE, integral_complex_ofReal, hL, hsum]

theorem integrable_mul_eisenstein (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ)
    {F : AdelicGL n → ℂ} (hF : Admissible (rsMeasure n) F) :
    Integrable (fun g => F g * eisenstein Φ Φf g σ) (rsMeasure n) := by
  have e : (fun g => F g * eisenstein Φ Φf g σ) = fun g =>
      (F g * eisenstein₀ Φ Φf g σ - Φ 0 * Φf.Φ 0 / (n * σ) * F g) +
        ((σ : ℂ) - 1)⁻¹ * (F g * eisResidue Φ Φf g) := by
    funext g
    rw [eisenstein_eq_eisenstein₀]
    ring
  rw [e]
  exact ((hF.integrable_eisenstein₀ hn Φ Φf σ).sub (hF.integrable.const_mul _)).add
    ((hF.integrable_eisResidue hn Φ Φf).const_mul _)

theorem rsInt_eq_fundH (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {σ : ℝ} (hσ : 1 < σ) {F : AdelicGL n → ℂ}
    (hF : Admissible (rsMeasure n) F) (hF0 : ∀ x, 0 ≤ F x)
    (hFinv : ∀ (γ : GL (Fin n) ℚ) x, F (γ • x) = F x) (hFm : Measurable F) :
    (∫⁻ x in fundH (mira n), ‖F x‖ₑ * fs Φ Φf σ x ∂haar1 n) ≠ ⊤ ∧ rsInt (rsMeasure n) F Φ Φf σ =
      ((∫⁻ x in fundH (mira n), ‖F x‖ₑ * fs Φ Φf σ x ∂haar1 n).toReal : ℂ) := by
  have hI := integrable_mul_eisenstein hn Φ Φf σ hF
  set E : AdelicGL n → ℝ≥0∞ := fun g => ∑' c : Cos (mira n), fs Φ Φf σ (rep c • g) with hEdef
  set k : AdelicGL n → ℝ := fun g => ‖F g‖ * (E g).toReal with hk
  have hpt : ∀ g, F g * eisenstein Φ Φf g σ = ((k g : ℝ) : ℂ) := by
    intro g
    rw [(eisenstein_eq_tsum hn hΦ hΦf hσ g).2]
    conv_lhs => rw [eq_norm_of_nonneg (hF0 g)]
    simp only [k, E, Complex.ofReal_mul]
  have hkI : Integrable k (rsMeasure n) := by
    have h1 : Integrable (fun g => ((k g : ℝ) : ℂ)) (rsMeasure n) :=
      hI.congr (ae_of_all _ hpt)
    simpa using h1.re
  have hk0 : ∀ g, 0 ≤ k g := fun g => mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have hmeas : Measurable fun x => ‖F x‖ₑ * fs Φ Φf σ x :=
    hFm.enorm.mul (measurable_fs Φ Φf σ)
  have e1 : ∀ g, ENNReal.ofReal (k g) = ∑' c : Cos (mira n),
      ‖F (rep c • g)‖ₑ * fs Φ Φf σ (rep c • g) := by
    intro g
    show ENNReal.ofReal (‖F g‖ * (E g).toReal) = _
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_toReal (eisenstein_eq_tsum hn hΦ hΦf hσ g).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun c => by rw [hFinv]
  have hL : ∫⁻ g, ENNReal.ofReal (k g) ∂rsMeasure n =
      ∫⁻ x in fundH (mira n), ‖F x‖ₑ * fs Φ Φf σ x ∂haar1 n := by
    simp only [e1]
    exact lintegral_unfold (haar1 n) (mira n) hmeas
  refine ⟨hL ▸ (hasFiniteIntegral_iff_ofReal (ae_of_all _ hk0)).mp hkI.2 |>.ne, ?_⟩
  unfold rsInt
  rw [integral_congr_ae (ae_of_all _ hpt), integral_complex_ofReal,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hk0) hkI.aestronglyMeasurable, hL]

theorem rightRel_rep_mk (H : Subgroup (GL (Fin n) ℚ)) (γ : GL (Fin n) ℚ) :
    γ * (rep (Quotient.mk _ γ : Cos H))⁻¹ ∈ H :=
  (QuotientGroup.rightRel_apply).mp (Quotient.exact (Quotient.out_eq
    (Quotient.mk (QuotientGroup.rightRel H) γ)))

theorem mk_rep_eq {H : Subgroup (GL (Fin n) ℚ)} {a b : GL (Fin n) ℚ} (h : b * a⁻¹ ∈ H) :
    (Quotient.mk _ a : Cos H) = Quotient.mk _ b :=
  Quotient.sound ((QuotientGroup.rightRel_apply).mpr h)

theorem smul_rep_mk {H : Subgroup (GL (Fin n) ℚ)} {f : AdelicGL n → ℝ≥0∞}
    (hinv : ∀ h ∈ H, ∀ x, f (h • x) = f x) (γ : GL (Fin n) ℚ) (x : AdelicGL n) :
    f (rep (Quotient.mk _ γ : Cos H) • x) = f (γ • x) := by
  have e : γ = (γ * (rep (Quotient.mk _ γ : Cos H))⁻¹) * rep (Quotient.mk _ γ : Cos H) := by group
  conv_rhs => rw [e, mul_smul]
  rw [hinv _ (rightRel_rep_mk H γ)]

def relEquiv {H' H : Subgroup (GL (Fin n) ℚ)} (hle : H' ≤ H) :
    (Σ _ : Cos H, {d : Cos H' // rep d ∈ H}) ≃ Cos H' :=
  Equiv.ofBijective (fun p => Quotient.mk _ (rep p.2.1 * rep p.1))
    ⟨by
      rintro ⟨e, d, hd⟩ ⟨e', d', hd'⟩ h
      have h1 : (rep d' * rep e') * (rep d * rep e)⁻¹ ∈ H' :=
        (QuotientGroup.rightRel_apply).mp (Quotient.exact h)
      have h2 : rep e' * (rep e)⁻¹ ∈ H := by
        have e3 : rep e' * (rep e)⁻¹ =
            (rep d')⁻¹ * ((rep d' * rep e') * (rep d * rep e)⁻¹) * rep d := by group
        rw [e3]
        exact H.mul_mem (H.mul_mem (H.inv_mem hd') (hle h1)) hd
      have hee : e = e' := by
        rw [← Quotient.out_eq e, ← Quotient.out_eq e']
        exact mk_rep_eq h2
      subst hee
      have h4 : rep d' * (rep d)⁻¹ ∈ H' := by
        have e3 : rep d' * (rep d)⁻¹ = (rep d' * rep e) * (rep d * rep e)⁻¹ := by group
        rw [e3]
        exact h1
      have hdd : d = d' := by
        rw [← Quotient.out_eq d, ← Quotient.out_eq d']
        exact mk_rep_eq h4
      subst hdd
      rfl,
    by
      intro c
      set γ := rep c
      set e : Cos H := Quotient.mk _ γ
      have hγ : γ * (rep e)⁻¹ ∈ H := rightRel_rep_mk H γ
      set d : Cos H' := Quotient.mk _ (γ * (rep e)⁻¹)
      have hd : rep d ∈ H := by
        have e3 : rep d = ((γ * (rep e)⁻¹) * (rep d)⁻¹)⁻¹ * (γ * (rep e)⁻¹) := by group
        rw [e3]
        exact H.mul_mem (H.inv_mem (hle (rightRel_rep_mk H' _))) hγ
      refine ⟨⟨e, d, hd⟩, ?_⟩
      show Quotient.mk _ (rep d * rep e) = c
      rw [← Quotient.out_eq c]
      apply mk_rep_eq
      have e3 : Quotient.out c * (rep d * rep e)⁻¹ =
          ((γ * (rep e)⁻¹) * (rep d)⁻¹) := by
        show γ * _ = _
        group
      rw [e3]
      exact rightRel_rep_mk H' _⟩

theorem tsum_rel {H' H : Subgroup (GL (Fin n) ℚ)} (hle : H' ≤ H) {f : AdelicGL n → ℝ≥0∞}
    (hinv : ∀ h ∈ H', ∀ x, f (h • x) = f x) (x : AdelicGL n) :
    ∑' e : Cos H, ∑' d : {d : Cos H' // rep d ∈ H}, f (rep d.1 • rep e • x) =
      ∑' c : Cos H', f (rep c • x) := by
  rw [← (relEquiv hle).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun e => tsum_congr fun d => ?_
  show _ = f (rep (Quotient.mk _ (rep d.1 * rep e)) • x)
  rw [smul_rep_mk hinv, mul_smul]

theorem lintegral_unfold_rel (μ : Measure (AdelicGL n))
    [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ] {H' H : Subgroup (GL (Fin n) ℚ)}
    (hle : H' ≤ H) {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ h ∈ H', ∀ x, f (h • x) = f x) :
    ∫⁻ x in fundH H, ∑' d : {d : Cos H' // rep d ∈ H}, f (rep d.1 • x) ∂μ =
      ∫⁻ x in fundH H', f x ∂μ := by
  have hm : Measurable fun x => ∑' d : {d : Cos H' // rep d ∈ H}, f (rep d.1 • x) :=
    Measurable.tsum fun d => hf.comp (measurable_const_smul _)
  rw [← lintegral_unfold μ H hm, ← lintegral_unfold μ H' hf]
  refine setLIntegral_congr_fun measurableSet_fundA fun x _ => ?_
  exact tsum_rel hle hinv x

end Selberg.Automorphic.RS
