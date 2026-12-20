module

public import New.Zeta.HeightUpperBound.Tree.Wall

@[expose] public section

open Function Set Discrete CatZeroCone NumberField ModP ParabolicBundle
open FiltrationCone ModP.DigitProfile MeasureTheory Filter LatticeBox
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Δ κ : Type} [Fintype Δ]
  [Nonempty Δ] [Fintype κ]

variable {V : Δ → κ ⊕ κ → 𝓞 L} {a c : κ → DigitProfile}

omit [Fintype Δ] [Nonempty Δ] in

theorem linearForm_comp_eq (v) : linearForm v ∘ V = line (fourMarkedPoints _ v) ∘ V := by
  ext d k
  fin_cases v <;> simp [line, linearForm, fourMarkedPoints_apply, sub_eq_add_neg]

theorem dependsOnHeavier_taylorCoordsAt (s : OnePoint (𝓞 L)) :
    DependsOnHeavier (taylorCoordsAt s).toLinearMap (Sum.elim c c) (Sum.elim c c) := by
  intro k l ne
  cases s <;> cases k <;> cases l <;> simp_all [Pi.single_apply]

section Points

variable {W : SampleSpace → κ ⊕ κ → 𝓞 L} {χ γ : DigitProfile} (full : X.HasFullNorm (fun _ => χ) W)
include full

theorem hasFullNorm_line (s) : X.HasFullNorm (fun _ => χ) (line s ∘ W) :=
  (full.chart_comp s).comp_of_le Sum.inl_injective le_rfl

theorem digitPoint_line_coneAdd (ha : ∀ k, (a k).IsSupportedIn χ) {s s'} (ne : s ≠ s') :
    digitPoint a (line s ∘ W) ∔ digitPoint a (line s' ∘ W) = X.digitPoint (Sum.elim a a) W := by
  let T : (κ ⊕ κ → 𝓞 L) →ₗ[𝓞 L] κ ⊕ κ → 𝓞 L :=
    (LinearEquiv.sumArrowLequivProdArrow ..).symm.toLinearMap ∘ₗ (line s).prod (line s')
  have det : T.det ≠ 0 := by
    suffices ∀ Z : κ ⊕ κ → 𝓞 L, line s Z = 0 → line s' Z = 0 → Z = 0 by
      simpa [T, LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.eq_bot_iff]
    cases s <;> cases s' <;> simp [line, funext_iff] at ne ⊢ <;> grind [mul_eq_mul_right_iff]
  have apart (s : OnePoint (𝓞 L)) : DependsOnHeavier (line s) a (Sum.elim a a) :=
    fun k => dependsOnHeavier_taylorCoordsAt s (.inl k)
  have both : X.HasFullNorm (Sum.elim a a) (concat (line s ∘ W) (line s' ∘ W)) :=
    (full.linearMap det).of_isSupportedIn (Sum.rec ha ha)
  calc _ = X.digitPoint (Sum.elim a a) (T ∘ W) := both.digitPoint_sumElim.symm
    _ = _ := X.digitPoint_linearMap full.dependsOnFinite det (Sum.rec (apart s) (apart s'))

variable (hγ : γ.IsSupportedIn χ)
include hγ

theorem isLinePair_digitPoint {s s'} (ne : s ≠ s') :
    letI x (s) := X.digitPoint (fun _ => γ) (line s ∘ W)
    IsLinePair (digitPoint (fun _ => γ) W) (x s) (x s') (profileNorm fun _ : κ => γ) := by
  have on_line (s) : X.HasFullNorm (fun _ => γ) (line s ∘ W) :=
    (hasFullNorm_line full s).of_isSupportedIn fun _ => hγ
  refine ⟨(on_line s).norm_eq, (on_line s').norm_eq, ?_⟩
  rw [digitPoint_line_coneAdd full (fun _ => hγ) ne, Sum.elim_lam_const_lam_const]

theorem digitPoint_add_const {N} (hN : N.IsSupportedIn χ) (s) :
    letI x := X.digitPoint (fun _ => γ) (line s ∘ W)
    letI n := X.digitPoint (fun _ => N) W
    digitPoint (Sum.elim (fun _ => γ + N) fun _ => N) (taylorCoordsAt s ∘ W) = x ∔ n ∧
      ⟪digitPoint (fun _ => γ) W, n⟫ = 2 * ⟪x, n⟫ := by
  set Z := taylorCoordsAt s ∘ W
  let A : κ ⊕ κ → _ := Sum.elim (fun _ => γ) 0
  have on_Z : X.HasFullNorm (A + fun _ => N) Z := (full.chart_comp s).of_isSupportedIn
    (Sum.rec (fun _ => hγ.add hN) (by simpa [A] using fun _ => hN))
  have x_eq : digitPoint (fun _ => γ) (line s ∘ W) = X.digitPoint A Z :=
    X.digitPoint_comp (a := A) .inl on_Z.dependsOnFinite (by simp [A])
  have n_eq : digitPoint (fun _ => N) W = X.digitPoint (fun _ => N) Z := .symm <|
    X.digitPoint_linearMap full.dependsOnFinite (taylorCoordsAt s).isUnit_det'.ne_zero (by simp)
  constructor
  · rw [x_eq, n_eq, ← on_Z.digitPoint_add]
    congr
    simp [A, funext_iff]
  ·
    rw [(full.of_isSupportedIn fun _ => hγ.add hN).inner_digitPoint, x_eq, n_eq,
      on_Z.inner_digitPoint]
    simp [A, profileInner, logInner, two_mul, add_mul]

end Points

namespace HasIsometricDigits

variable {χ : DigitProfile} (chart : HasIsometricDigits X χ V) {v : Option (Fin 3)}
include chart

omit [Fintype Δ] [Nonempty Δ] in

theorem linearForm_comp : HasIsometricDigits X χ (linearForm v ∘ V) :=
  ⟨fun _ hD => linearForm_comp_eq (V := V) v ▸ hasFullNorm_line (chart.hasFullNorm hD) _⟩

variable (ha : ∀ k, (a k).IsSupportedIn χ)
include ha

theorem digitFamily_linearForm_coneAdd {w} (ne : v ≠ w) :
    digitFamily X a (linearForm v ∘ V) ∔ digitFamily X a (linearForm w ∘ V) =
      digitFamily X (Sum.elim a a) V := CenteredFamily.ext fun D hD => by
  simpa only [CenteredFamily.add_apply, digitFamily_apply hD, linearForm_comp_eq] using!
    digitPoint_line_coneAdd (chart.hasFullNorm hD) ha ((fourMarkedPoints _).injective.ne ne)

theorem inner_add_inner_le_taylorCoordsAt {w} (ne : v ≠ w) (s) (u y : CenteredFamily X Δ) :
    ⟪u, digitFamily X a (linearForm v ∘ V)⟫ + ⟪y, digitFamily X a (linearForm w ∘ V)⟫ ≤
      ⟪u ∔ y, digitFamily X (Sum.elim a a) (taylorCoordsAt s ∘ V)⟫ := by
  let ζ (v) := digitFamily X a (linearForm v ∘ V)
  calc _ ≤ ⟪u ∔ y, ζ v⟫ + ⟪y ∔ u, ζ w⟫ := by
        gcongr <;> apply chart.linearForm_comp.inner_le_inner_coneAdd ha
    _ ≤ ⟪u ∔ y, ζ v ∔ ζ w⟫ := by grw [coneAdd_comm y, inner_add_inner_le]
    _ = _ := by
        rw [chart.digitFamily_linearForm_coneAdd ha ne,
          digitFamily_linearEquiv_comp (dependsOnHeavier_taylorCoordsAt s)]

end HasIsometricDigits

theorem le_inner_fibre_hnFiltration {η : LimitBundleFiltration X} {Test d}
    (meets : η.MeetsConditions Test d) {I : 𝓞 L} (sq_eq : I ^ 2 = -1) (m : ℕ)
    {N U : Option (Fin 3) → X} {β b : Option (Fin 3) → ℝ}
    (tests : ∀ v, Test (fourMarkedPoints _ v) (N v) (β v)) (sees : ∀ v, b v ≤ ⟪η, .const (U v)⟫) :
    letI e : ℝ≥0 := 2 * m + 1
    ∑ v, (e * β v + b v) - (4 * m + 1) * d ≤
      ⟪η.fibre (I : L),
        (hnFiltration (fourMarkedPoints L) fun v => e • N v ∔ U v).fibre (I : L)⟫ := by
  obtain ⟨φ, fibre, tested⟩ := meets.exists_le_parabolicDegree sq_eq m 0
  set ξ := η.pullback φ
  set e : ℝ≥0 := 2 * m + 1
  set ν := fourMarkedPoints L
  set h := hnFiltration ν fun v => e • N v ∔ U v
  have on_lines : ∑ v, e * β v - (4 * m + 1) * d ≤
      parabolicDegree ν (fun v => e • N v) ξ := by
    have order (v) : onAxes e e v = e := by fin_cases v <;> rfl
    simpa only [Nat.cast_zero, add_zero, mul_zero, order, e] using tested N β tests
  have remainder (v) : b v ≤ ⟪ξ, .const (U v)⟫ :=
    (sees v).trans (η.inner_const_le_inner_pullback ..)
  calc _ ≤ parabolicDegree ν (fun v => e • N v) ξ + ∑ v, ⟪ξ, .const (U v)⟫ := by
        grw [Finset.sum_add_distrib, add_sub_right_comm, on_lines, remainder]
    _ ≤ ⟪ξ, h⟫ :=
        parabolicDegree_add_sum_inner_le _ _ (meets.finite.pullback φ) _
    _ ≤ ⟪ξ.fibre (I : L), h.fibre (I : L)⟫ := ξ.inner_le_inner_fibre (h.fibre_eq_limitFibre _).symm
    _ = _ := by rw [fibre, pow_zero, one_mul]

namespace HeightBoundParameters

variable {S : HeightBoundParameters L}
  (chart : HasIsometricDigits X S.roofBox V)
  (inside : ∀ i, (a i).IsSupportedIn S.roofBox)

local notation "ζ" => digitFamily X fun _ => roof S
local notation "B" b:max => profileInner b fun _ => roof S

include inside in

theorem orbitDegreeBound_eq (c_le : c ≤ a) :
    (linearPolynomialCoords κ).orbitDegreeBound (Sum.elim a c) = S.ϖ * (B a - B c) := by
  have both : ∀ i, (Sum.elim a c i).IsSupportedIn S.roofBox :=
    Sum.rec inside fun i => (inside i).of_le (c_le i)
  have linear (i j μ) (ne : Sum.elim a c i j μ ≠ 0) : ((S.ϖ • S.roof) j μ : ℝ) = μ :=
    S.mul_roof_eq ((both i).mem_box ne)
  rw [SpectralMeasure.PolynomialCoords.orbitDegreeBound_eq linear]
  simp [profileInner, logInner_smul_right, Finset.mul_sum, mul_sub]

variable (S) in

theorem exists_interlaced_roof_add :
    ∃ N, N.IsSupportedIn S.roofBox ∧ Interlaced (S.ϖ • S.roof + N) N := by
  let G t := S.ϖ • onLowDigits t S.slope
  have step t : Interlaced (G (t + 1)) (G t) := (interlaced_onLowDigits _ t.le_succ le_rfl).smul _
  obtain ⟨interlaced, le⟩ := interlaced_add_sum_range (by ext; simp [G]) step S.n
  exact ⟨∑ t ∈ .range S.n, G t, ((S.isSupportedIn_roof.smul _).smul _).of_le le, interlaced⟩

theorem isSemistable {W : SampleSpace → κ ⊕ κ → 𝓞 L} (full : X.HasFullNorm (fun _ => S.roofBox) W)
    (q : ℝ≥0) : IsSemistable (X.digitPoint (fun _ => S.ϖ • S.roof) W) (fourMarkedPoints L)
      (fun v => digitPoint (fun _ => S.ϖ • S.roof) (line (fourMarkedPoints _ v) ∘ W))
      (onAxes (q + 1) q) := by
  set α := S.ϖ • S.roof
  have hα : α.IsSupportedIn S.roofBox := S.isSupportedIn_roof.smul S.ϖ
  obtain ⟨N, hN, interlaced : Interlaced (α + N) N⟩ := S.exists_interlaced_roof_add
  have inside := hα.add hN
  obtain ⟨Ω, hΩ⟩ := exists_isJetCurve full (fun _ => inside) fun _ => interlaced
  set C : κ ⊕ κ → _ := Sum.elim (fun _ => α + N) fun _ => N
  have small : (linearPolynomialCoords κ).HasSmallGaps C :=
    .linear fun _ j μ pos => by simpa [C, add_comm _ μ] using! S.mul_roof_le j pos
  let x (s) := X.digitPoint (fun _ => α) (line s ∘ W)
  let m := X.digitPoint (fun _ => α) W
  let n := X.digitPoint (fun _ => N) W
  let M := m ∔ (2 : ℝ≥0) • n
  let ρ := profileNorm fun _ : κ => α
  have lines {s s'} (ne : s ≠ s') : IsLinePair m (x s) (x s') ρ := isLinePair_digitPoint full hα ne
  have point (s) : digitPoint C (taylorCoordsAt s ∘ W) = x s ∔ n :=
    (digitPoint_add_const full hα hN s).1
  have half (s) : ⟪m, n⟫ = 2 * ⟪x s, n⟫ := (digitPoint_add_const full hα hN s).2
  have norm (s) : ‖x s ∔ n‖ = profileNorm C := point s ▸ (hΩ.full s).norm_eq
  have beside {s s'} (ne : s ≠ s') : IsLinePair M (x s ∔ n) (x s' ∔ n) (profileNorm C) :=
    ⟨norm s, norm s', ((lines ne).coneAdd (half s) (half s')).1⟩
  have tests (s) : IsLocalDegreeCondition (linearPolynomialCoords κ) C W s
      (profileNorm C ^ 2) (x s ∔ n) := by
    rw [← point, profileNorm_sq]
    exact (hΩ.full s).isLocalDegreeCondition_digitPoint small
  have degree := calc (linearPolynomialCoords κ).orbitDegreeBound C
    _ = S.ϖ * (B (fun _ : κ => α + N) - B fun _ : κ => N) :=
        orbitDegreeBound_eq (fun _ => inside) hΩ.le
    _ = ρ ^ 2 := by
        rw [← Pi.add_def, profileInner_add_left hΩ.compact, add_sub_cancel_right,
          ← profileInner_smul_right, profileNorm_sq]
        rfl
    _ = 2 * ρ ^ 2 - ‖m‖ ^ 2 / 2 := by
        simp [m, ρ, (full.of_isSupportedIn fun _ => hα).norm_sq_eq, profileNorm_sq, profileInner]
        ring
    _ = 2 * profileNorm C ^ 2 - ‖M‖ ^ 2 / 2 := by
        rw [← norm .infty, ((lines (OnePoint.infty_ne_coe 0)).coneAdd (half _) (half _)).2]
  have passes (s : 𝓞 L) : Ω.fibre (s : L) = x s ∔ n := (hΩ.fibre_eq s).trans (point s)
  have sees : ‖M‖ ^ 2 / 2 ≤ ⟪Ω, .const M⟫ :=
    hΩ.le_inner fun s => point s ▸ (beside (OnePoint.coe_ne_infty s)).inner_sum.ge
  have stable : IsSemistable M _ (fun v => x (fourMarkedPoints _ v) ∔ n) (onAxes (q + 1) q) :=
    isSemistable_wall hΩ.toMeetsConditions S.I_sq passes sees tests @beside degree.le q
  have on_plane (s) : ⟪x s, m⟫ = ‖m‖ ^ 2 / 2 := (lines (exists_ne s).choose_spec.symm).inner_sum
  exact .of_coneAdd (fun _ => on_plane _) stable

include chart in

theorem fibre_eq (t : ℝ≥0) (c : Option (Fin 3) → ℝ≥0) :
    S.fibre (fun v => t • ζ (linearForm v ∘ V) ∔ (2⁻¹ : ℝ≥0) • ζ (linearForm (partner v) ∘ V) ∔
      c v • ζ V) = (2 * t + 1 + ∑ v, c v) • ζ V := by
  refine CenteredFamily.ext fun D hD => ?_
  have full := chart.hasFullNorm hD
  let x (v) := X.digitPoint (fun _ => S.ϖ • S.roof) (line (fourMarkedPoints _ v) ∘ V ∘ D)
  let m := X.digitPoint (fun _ => S.ϖ • S.roof) (V ∘ D)
  have wall : hnFiltration (fourMarkedPoints L)
      (fun v => t • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m) =
      .const ((2 * t + 1 + ∑ v, c v) • m) :=
    hnFiltration_eq_const_of_wall (fun _ _ ne => isLinePair_digitPoint full
      (S.isSupportedIn_roof.smul _) ((fourMarkedPoints _).injective.ne ne)) (isSemistable full) t c
  have scale {ι} [Fintype ι] (W : Δ → ι → 𝓞 L) :
      digitPoint (fun _ => S.ϖ • S.roof) (W ∘ D) = S.ϖ • ζ W D := by
    rw [digitFamily_apply hD, ← X.digitPoint_smul, Pi.smul_def]
  set y := fun v => t • ζ (linearForm v ∘ V) ∔ _ ∔ c v • ζ V
  have constant : hnFiltration (fourMarkedPoints L) (S.ϖ • y · D) =
      .const (S.ϖ • ((2 * t + 1 + ∑ v, c v) • ζ V) D) := by
    simpa [y, x, m, ← comp_assoc, scale, linearForm_comp_eq, smul_coneAdd, smul_comm S.ϖ] using wall
  rw [S.fibre_apply hD, hnFibreInUnit_eq_of_eq_const constant]

variable {k : ℝ≥0} (low : ∀ i j μ, a i j μ ≠ 0 → S.roof j μ ≤ k)
include low

local notation "ω" => roof S ⊓ k • 1

theorem profileInner_roof_inf (c_le : c ≤ a) : profileInner c (fun _ => ω) = B c :=
  profileInner_congr fun i j μ ne => by simpa using low i j μ (ne_bot_of_le_ne_bot ne (c_le i j μ))

include inside

theorem isCondition_smul (ha : IsPencilProfile a c) {W s} {y : X}
    (absorbs : X.AbsorbsTranslation (fun _ => ω) (line s ∘ W) (X.reduce y)) (t : ℝ≥0) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s
      (S.ϖ * (t * B c + min t 1 * (B a - B c))) ((S.ϖ * t) • y) := by
  let b : κ → DigitProfile := (min t 1 * S.ϖ) • fun _ => S.roof
  have gap (i j μ) (ne : a i j μ ≠ c i j μ) :
      b i j μ ≤ S.ϖ * t * ω j μ ∧ b i j μ ≤ μ := by
    have uncut : ω j μ = S.roof j μ := by simpa using low i j μ (ha.ne_zero ne)
    have linear : (S.ϖ * S.roof j μ : ℝ) = μ :=
      S.mul_roof_eq ((inside i).mem_box (ha.ne_zero ne))
    have eq : b i j μ = min t 1 * (S.ϖ * S.roof j μ) := mul_assoc ..
    constructor
    · grw [eq, uncut, min_le_left, mul_left_comm, mul_assoc]
    · grw [eq, min_le_right, one_mul, NNReal.coe_mul, linear]
  have compact : IsCompactlySupported fun _ : κ => ω :=
    ⟨(S.lowerEnd_mem _).1, fun _ => S.isSupportedIn_roof.of_le fun _ _ => min_le_left ..⟩
  have gains : ha.gapIntegral b = min t 1 * S.ϖ * (B a - B c) := by
    simp [b, IsPencilProfile.gapIntegral, NNReal.smul_def]
  have value : S.ϖ * (t * B c + min t 1 * (B a - B c)) =
      S.ϖ * t * profileInner c (fun _ => ω) + ha.gapIntegral b := by
    rw [gains, profileInner_roof_inf low ha.le]
    ring
  have scaled := absorbs.smul (S.ϖ * t)
  rw [← X.isConeEmbedding_reduce.map_smul] at scaled
  exact ha.isCondition_of_absorbsTranslation (compact.smul _) scaled gap
    (by simpa [profileInner_smul_right] using value.le)

include chart

local notation "z" s:max => digitFamily X (Sum.elim a c) (taylorCoordsAt s ∘ V)

theorem le_inner_fibre (interlaced : ∀ i, Interlaced (a i) (c i)) (m : ℕ) (w : Option (Fin 3) → ℝ≥0)
    {n u : Option (Fin 3) → CenteredFamily X Δ}
    (absorbs : ∀ v, AbsorbsDigits ω (linearForm v ∘ V) (n v))
    {b : Option (Fin 3) → ℝ} (sees : ∀ v (s : 𝓞 L), b v ≤ ⟪z s, u v⟫) :
    ∑ v, (w v * B c + b v) + (∑ v, min (w v) (2 * m + 1) - (4 * m + 1)) * (B a - B c) ≤
      ⟪z S.I, S.fibre fun v => w v • n v ∔ u v⟫ := by
  let D := uniformVariable Δ
  have hD : Uniform D := uniform_uniformVariable Δ
  obtain ⟨Ω, hΩ⟩ := exists_isJetCurve (chart.hasFullNorm hD) inside interlaced
  let x (s : 𝓞 L) := X.digitPoint (Sum.elim a c) (taylorCoordsAt s ∘ V ∘ D)
  let ϖ := S.ϖ
  let d := (linearPolynomialCoords κ).orbitDegreeBound (Sum.elim a c)
  have degree : d = ϖ * (B a - B c) := orbitDegreeBound_eq inside hΩ.le
  have scaled (s : 𝓞 L) (y : CenteredFamily X Δ) : ⟪x s, ϖ • y D⟫ = ϖ * ⟪z s, y⟫ := by
    rw [CatZeroCone.inner_smul_right, ← CenteredFamily.inner_apply _ y D, digitFamily_apply hD]
    rfl
  let e : ℝ≥0 := 2 * m + 1
  have e_ne : e ≠ 0 := by positivity
  let t (v) := w v / e
  let N (v) := (ϖ * t v) • n v D
  let U (v) := ϖ • u v D
  let β (v) : ℝ := ϖ * (t v * B c + min (t v) 1 * (B a - B c))
  have data (v) : e • N v ∔ U v = ϖ • (w v • n v ∔ u v) D := by
    simp [N, U, t, smul_coneAdd, smul_smul, mul_left_comm e, mul_div_cancel₀ _ e_ne]
  have tests (v) : IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) (V ∘ D)
      (fourMarkedPoints _ v) (β v) (N v) :=
    isCondition_smul inside low hΩ.toIsPencilProfile
      (linearForm_comp_eq (V := V) v ▸ absorbs v hD :) _
  have value (v) : e * β v = ϖ * (w v * B c + min (w v) e * (B a - B c)) := by
    push_cast [β, t, ← div_self e_ne, min_div_div_right, zero_le]
    field
  have remainder (v) : ϖ * b v ≤ ⟪Ω, .const (U v)⟫ :=
    hΩ.le_inner fun s => by grw [scaled, ← sees v s]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 S.ϖ_pos)
  calc _ = ∑ v, (e * β v + ϖ * b v) - (4 * m + 1) * d := by
        simp only [value, degree, Finset.sum_add_distrib]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sum]
        ring
    _ ≤ ⟪Ω.fibre (S.I : L), (hnFiltration _ fun v => e • N v ∔ U v).fibre (S.I : L)⟫ :=
        le_inner_fibre_hnFiltration hΩ.toMeetsConditions S.I_sq m tests remainder
    _ = ϖ * ⟪z S.I, S.fibre fun v => w v • n v ∔ u v⟫ := by
        rw [hΩ.fibre_eq, funext data, ← scaled, S.fibre_apply hD, hnFibreInUnit,
          smul_inv_smul₀ S.ϖ_pos.ne']

end HeightBoundParameters

end HeightUpperBound
