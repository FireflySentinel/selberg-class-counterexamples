module

public import New.Lift.FullNorm.Rules

@[expose] public section

open ParabolicBundle LimitBundleFiltration CatZeroCone NumberField Filter Finset ModP
  DigitProfile Discrete
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

theorem cauchySeq_of_eventually_dist_sq_le {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {b : ℕ → ℝ}
    (near : ∀ k, ∀ᶠ n in atTop, dist (u n) (u k) ^ 2 ≤ b k) (limit : Tendsto b atTop (𝓝 0)) :
    CauchySeq u := by
  refine Metric.cauchySeq_iff.2 fun ε pos => ?_
  obtain ⟨k, small⟩ := (limit.eventually_lt_const (pow_pos (half_pos pos) 2)).exists
  obtain ⟨N, late⟩ := eventually_atTop.1 <| (near k).mono fun n le =>
    lt_of_pow_lt_pow_left₀ 2 (half_pos pos).le (le.trans_lt small)
  exact ⟨N, fun m hm n hn => by
    grw [dist_triangle_right _ _ (u k), late m hm, late n hn, add_halves]⟩

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F} {Ω : LimitBundleFiltration A}

local notation "x" u:max =>
  digitPoint (A := A) (Sum.elim a c) (taylorCoordsAt (OnePoint.some u) ∘ W)
local notation "ρ" => profileNorm (Sum.elim a c)
local notation "Δ" =>
  SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords κ)
local notation "IsCondition" s:max y:max b:max =>
  IsLocalDegreeCondition (A := A) (linearPolynomialCoords κ) (Sum.elim a c) W s b y

variable (a c W Ω) in

structure IsJetCurve : Prop extends IsPencilProfile a c,
    Ω.MeetsConditions (fun s y b => IsCondition s y b) Δ where
  full s : A.HasFullNorm (Sum.elim a c) (taylorCoordsAt s ∘ W)
  fibre_eq (u : 𝓞 F) : Ω.fibre (u : F) = x u
  le_inner {o b} : (∀ u : 𝓞 F, b ≤ ⟪x u, o⟫) → b ≤ ⟪Ω, const o⟫

theorem IsJetCurve.norm_eq (h : IsJetCurve a c W Ω) : ‖Ω‖ = ρ := by
  rw [← Ω.norm_fibre (0 : 𝓞 F), h.fibre_eq, (h.full _).norm_eq]

theorem eventually_natCast_ne (s : OnePoint (𝓞 F)) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ n, ((k : 𝓞 F) : OnePoint (𝓞 F)) ≠ s := by
  rw [eventually_forall_ge_atTop, ← Nat.cofinite_eq_atTop]
  exact natCast_injective.tendsto_cofinite.eventually (eventually_cofinite_ne s)

theorem exists_isJetCurve {θ : DigitProfile} (constant : A.HasFullNorm (fun _ => θ) W)
    (ha : ∀ k, (a k).IsSupportedIn θ) (interlaced : ∀ k, Interlaced (a k) (c k)) :
    ∃ Ω, IsJetCurve (A := A) a c W Ω := by
  have inside : ∀ k, (Sum.elim a c k).IsSupportedIn θ :=
    Sum.rec ha fun k => (ha k).of_le (interlaced k).le
  have full (s) : A.HasFullNorm (Sum.elim a c) (taylorCoordsAt s ∘ W) :=
    (constant.chart_comp s).of_isSupportedIn inside
  obtain ⟨t, pos, small⟩ :=
    (linearPolynomialCoords κ).exists_hasSmallGaps (full .infty).isCompactlySupported
  have contact (u : 𝓞 F) : IsCondition u (t • x u) (t * ρ ^ 2) := by
    rw [← digitPoint_smul, profileNorm_sq, ← profileInner_smul_right]
    exact ((full u).of_le_smul fun _ => le_rfl).isLocalDegreeCondition_digitPoint small
  have norm_eq (u : 𝓞 F) : ‖x u‖ = ρ := (full u).norm_eq
  let node (n : ℕ) (i : Fin (n + 1)) : 𝓞 F := (n + i : ℕ)
  have nodes (n : ℕ) : Function.Injective fun i => (node n i : OnePoint (𝓞 F)) :=
    natCast_injective.comp ((add_right_injective n).comp Fin.val_injective)
  let ζ (n : ℕ) := meanHNFiltration (fun i => x (node n i)) (markedPointEmbedding (nodes n)) t
  let M (n : ℕ) : ℝ := Fintype.card (Fin (n + 1)) * t
  have vanishes (b : ℝ) : Tendsto (b / M ·) atTop (𝓝 0) := by
    simpa [M, div_mul_eq_div_div_swap, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (b / t)).comp (tendsto_add_atTop_nat 1)
  have finite (n) : (ζ n).HasFiniteDegree :=
    ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  have short (n) : ‖ζ n‖ ≤ ρ := norm_meanHNFiltration_le pos.ne' _ fun _ => (norm_eq _).le
  have meets {C : Type} [Fintype C] {s z b : C → _}
      (tests : ∀ w, IsCondition (s w) (z w) (b w)) (apart : s.Injective) :
      ∀ᶠ n in atTop, ∑ w, b w - Δ - (∑ w, ‖z w‖) ^ 2 / M n ≤
        parabolicDegree (markedPointEmbedding apart) z (ζ n) := by
    filter_upwards [eventually_all.2 fun w => eventually_natCast_ne (s w)] with n far
    let σ := Sum.elim (fun i => (node n i : OnePoint (𝓞 F))) s
    let y := Sum.elim (fun i => t • x (node n i)) z
    let β := Sum.elim (fun _ : Fin (n + 1) => t * ρ ^ 2) b
    have conditions : ∀ v, IsCondition (σ v) (y v) (β v) :=
      Sum.forall.2 ⟨fun _ => contact _, tests⟩
    have all : σ.Injective := (nodes n).sumElim apart fun i w => far w _ le_self_add
    obtain ⟨u, off⟩ : ∃ u : 𝓞 F, ∀ v, σ v ≠ u := by
      simpa using ((Set.finite_range σ).preimage OnePoint.coe_injective.injOn).exists_notMem
    let h := hnFiltration (markedPointEmbedding all) y
    refine le_parabolicDegree_meanHNFiltration (ν := markedPointEmbedding all) pos.ne'
      (fun _ => (norm_eq _).ge) ?_
    calc ∑ i, t * ‖x (node n i)‖ ^ 2 + (∑ w, b w - Δ)
      _ = ∑ v, β v - Δ := by simp [β, norm_eq, add_sub_assoc]
      _ ≤ ⟪x u, h.fibre (u : F)⟫ := (full u).le_inner_fibre_hnFiltration (fun _ => rfl)
        (notMem_range_markedPointEmbedding all off) (.linear interlaced) conditions
      _ ≤ ρ * ‖h‖ := by grw [inner_le_norm_mul_norm, norm_fibre, norm_eq]
  have near (k : ℕ) : ∀ᶠ n in atTop, dist (ζ n) (ζ k) ^ 2 ≤ 2 * (Δ + 1) / M k := by
    filter_upwards [meets (fun _ => contact _) (nodes k),
      (vanishes _).eventually_le_const one_pos] with n degree error
    refine dist_meanHNFiltration_sq_le pos.ne' (finite n) (short n) (fun _ => (norm_eq _).le)
      (le_trans ?_ degree)
    grw [error, sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)
  obtain ⟨Ω, limit : Tendsto ζ atTop (𝓝 Ω)⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_eventually_dist_sq_le near (vanishes _))
  have closed {C : Type} [Fintype C] {s z b : C → _}
      (tests : ∀ w, IsCondition (s w) (z w) (b w)) (apart : s.Injective) :
      Ω.HasFiniteDegree ∧ ∑ w, b w - Δ - 0 ≤ parabolicDegree (markedPointEmbedding apart) z Ω :=
    (isClosed_le_parabolicDegree ..).mem_of_tendsto
      (limit.prodMk_nhds ((vanishes _).const_sub _))
      ((meets tests apart).mono fun n le => ⟨finite n, le⟩)
  refine ⟨Ω, {
    interlaced, full
    compact := (full .infty).isCompactlySupported.comp .inl
    finite := (closed (s := Empty.elim) (z := nofun) (b := nofun) nofun nofun).1
    sum_sub_le _ _ _ _ _ tests apart := by simpa using (closed tests apart).2
    le_inner le := ge_of_tendsto' (limit.coneInner tendsto_const_nhds) fun _ =>
      le_inner_meanHNFiltration pos.ne' fun _ => le _
    fibre_eq u := ?_ }⟩
  have through : ∀ᶠ n in atTop, dist (x u) ((ζ n).fibre (u : F)) ^ 2 ≤ 2 * Δ / M n := by
    filter_upwards [eventually_natCast_ne (u : OnePoint (𝓞 F))] with n far
    have fibre_le := ((ζ n).norm_fibre u).trans_le (short n)
    let h := hnFiltration (markedPointEmbedding (nodes n)) fun i => t • x (node n i)
    have long : M n * ρ ^ 2 - Δ ≤ ⟪x u, h.fibre (u : F)⟫ := by
      have off := notMem_range_markedPointEmbedding (nodes n) fun i => far _ le_self_add
      simpa [M, mul_assoc] using (full u).le_inner_fibre_hnFiltration (fun _ => rfl) off
        (.linear interlaced) fun _ => contact _
    simp only [ζ, meanHNFiltration, fibre_smul] at fibre_le ⊢
    exact dist_inv_smul_sq_le (by positivity) (norm_eq _).le fibre_le long
  have fibres : Tendsto (fun n => (ζ n).fibre (u : F)) atTop (𝓝 (Ω.fibre u)) :=
    ((continuous_fibre _).tendsto _).comp limit
  have zero : dist (x u) (Ω.fibre u) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist fibres).pow 2) (vanishes _) through
  simpa [eq_comm] using zero

theorem IsJetCurve.samePairing_fibre (h : IsJetCurve a c W Ω)
    (small : (linearPolynomialCoords κ).HasSmallGaps (Sum.elim a c))
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (good : Δ ≤ (v.redBundleFiltration Ω).degree)
    {s s' : 𝓞 F} (congr : v.toResidue s = v.toResidue s') :
    v.pairing.SamePairing (Ω.fibre (s : F)) (Ω.fibre (s' : F)) := by
  intro η
  suffices disc : ∀ s : 𝓞 F,
      v.pairing.pair η (Ω.fibre (s : F)) = (v.discPairing s).pair (const η) Ω by
    rw [disc, disc, v.discPairing_congr congr]
  intro s
  have full : IsCondition s (Ω.fibre (s : F)) (ρ ^ 2) := by
    rw [h.fibre_eq, profileNorm_sq]
    exact (h.full s).isLocalDegreeCondition_digitPoint small
  set y := Ω.fibre (s : F)
  let B := v.discPairing (G := A) s
  have tested : ρ ^ 2 - Δ ≤ localParabolicDegree (s : F) y Ω - Ω.degree := h.sub_le full
  have reduced : localParabolicDegree (s : F) y Ω + (v.redBundleFiltration Ω).degree ≤
      B.pair Ω (const y) + Ω.degree :=
    v.localParabolicDegree_add_degree_le h.finite
  have same : B.SamePairing Ω (const y) := B.samePairing_of_norm_sq_add_le <| by
    rw [norm_const, norm_fibre, h.norm_eq]
    linarith
  rw [← v.discPairing_const, same]

end FiltrationCone
