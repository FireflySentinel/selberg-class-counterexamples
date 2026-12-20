module

public import New.Lift.FullNorm.Main

@[expose] public section

open Function Discrete CatZeroCone NumberField ModP ModP.DigitProfile Module
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

theorem _root_.Discrete.DependsOnFinite.exists_sqrt_entropy_add_sub_le {Λ α : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {V : SampleSpace → Λ} {Z : SampleSpace → α}
    (hZ : DependsOnFinite Z) (hV : V.FactorsThrough Z) {δ : ℝ} (pos : 0 < δ) :
    ∃ D S : SampleSpace → Λ, Independent D Z ∧ Independent S Z ∧ √(entropy (D + V - S)) ≤ δ := by
  let ω := finBasis ℤ Λ
  obtain ⟨B, short⟩ := exists_coordLE ω (hZ.of_factorsThrough hV).finite_range
  obtain ⟨K, one_le, large⟩ : ∃ K : ℕ, 1 ≤ K ∧ 2 * √(finrank ℤ Λ) / K ≤ δ :=
    ((Filter.eventually_ge_atTop 1).and
      ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const pos)).exists
  let q := K ^ 4 * B + 1
  obtain ⟨E, hE, apart⟩ := hZ.exists_uniform_independent (Fin (finrank ℤ Λ) → ZMod q)
  let D := boxRep ω ∘ E
  let S := boxRep ω ∘ coordMod ω q ∘ (D + V)
  have flat : UniformMod q (D + V) Z := (uniformMod_boxRep ω hE apart).add hV
  have fills : FillsBox ω q B (D + V) :=
    (fillsBox_boxRep ω hE).add (apart.mono (.comp_left .rfl _) hV) short
  refine ⟨D, S, apart.comp_left _, flat.independent.comp_left (boxRep ω), ?_⟩
  calc √(entropy (D + V - S)) ≤ 2 * √(Fintype.card (Fin (finrank ℤ Λ))) / K :=
        fills.sqrt_entropy_sub_boxRep_le (mod_cast one_le) (by simp [q])
    _ ≤ δ := by rwa [Fintype.card_fin]

variable {F : Type} [Field F] [NumberField F] {κ κ' ι α β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {a' : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → α} {Z' : SampleSpace → β} {ϱ : ℝ≥0}
  {X : FiltrationCone F}

namespace HasFullNorm

theorem inner_digitPoint_of_le (h : HasFullNorm X a V) {c} (le : b ≤ a) (le' : c ≤ a) :
    ⟪X.digitPoint b V, X.digitPoint c V⟫ = profileInner b c := by
  rw [← X.isConeEmbedding_reduce.map_inner, (h.of_le le).reduce_digitPoint,
    (h.of_le le').reduce_digitPoint, h.inner_limitDigitFiltration le le']

theorem norm_sq_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ ^ 2 = profileInner a a :=
  (inner_self _).symm.trans (h.inner_digitPoint_of_le le_rfl le_rfl)

theorem norm_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ = profileNorm a := by
  rw [profileNorm, ← h.norm_sq_eq, Real.sqrt_sq (CatZeroCone.norm_nonneg _)]

theorem of_norm_eq (h : HasFullNorm X a V) (hV' : DependsOnFinite V')
    (eq : ‖X.digitPoint a V'‖ = ‖X.digitPoint a V‖) : HasFullNorm X a V' :=
  (hasFullNorm_and_reduce_eq h.isCompactlySupported hV' (by rw [eq, h.norm_sq_eq])).1

theorem absorbsTranslation (h : HasFullNorm X a V) :
    X.AbsorbsTranslation a V (X.reduce (X.digitPoint a V)) :=
  h.reduce_digitPoint ▸ X.absorbsTranslation_limitDigitFiltration h.dependsOnFinite

theorem digitPoint_eq_info_of_isPeriodSum (h : HasFullNorm X a V) {p : ℕ} {e : κ → ℕ}
    (fills : ∀ k, IsPeriodSum p (e k) (a k)) {E : SampleSpace → ∀ k, ZMod (p ^ e k)}
    (flat : Uniform E) (hV : V.FactorsThrough E) : digitPoint a V = info X E := by
  have long : ‖info X E‖ ^ 2 = profileInner a a :=
    norm_info_sq_eq_profileInner X fills flat (by simp [Nat.card_pi])
  have seen : ⟪digitPoint a V, info X E⟫ = profileInner a a := by
    rw [h.inner_digitPoint_info flat hV, profileInner_eq_profileMass fun k => (fills k).eq_one]
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith [h.norm_sq_eq])

theorem digitPoint_add_coneAdd_of_absorbsTranslation (h : HasFullNorm X a V) {y : X}
    (absorbs : X.AbsorbsTranslation a V' (X.reduce y)) (hV' : DependsOnFinite V')
    (obtuse : ⟪X.digitPoint a V, y⟫ ≤ 0) :
    X.digitPoint a (V + V') ∔ y = X.digitPoint a V ∔ y := by
  have embeds := X.isConeEmbedding_reduce
  replace obtuse : ⟪X.reduce y, X.limitDigitFiltration a V⟫ ≤ 0 := by
    rwa [← h.reduce_digitPoint, embeds.map_inner, inner_comm]
  obtain ⟨sum : HasFullNorm X a (V + V'), limits⟩ :=
    h.add_and_coneAdd_eq_of_absorbsTranslation absorbs hV' obtuse
  refine embeds.isometry.injective ?_
  rw [embeds.map_coneAdd, embeds.map_coneAdd, sum.reduce_digitPoint, h.reduce_digitPoint, limits]

theorem digitPoint_add_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) :
    X.digitPoint a (V + V') ∔ ϱ • info X Z = X.digitPoint a V ∔ ϱ • info X Z :=
  h.digitPoint_add_coneAdd_of_absorbsTranslation (X.absorbsTranslation_info indep.right hV' le)
    (indep.right.of_factorsThrough hV')
    (indep.inner_nonpos dependsOnVar_digitPoint (dependsOnVar_info.nnreal_smul ϱ))

theorem add_of_independent (h : HasFullNorm X a V) (indep : Independent V V') :
    HasFullNorm X a (V + V') := by
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  let ξ := X.reduce (ϱ • info X V')
  have absorbs : X.AbsorbsTranslation a V' ξ := X.absorbsTranslation_info indep.right .rfl le
  have orthogonal : ⟪ξ, X.limitDigitFiltration a V⟫ = 0 :=
    X.inner_limitDigitFiltration_info indep.symm
  exact (h.add_and_coneAdd_eq_of_absorbsTranslation absorbs indep.right orthogonal.le).1

theorem inner_digitPoint_add_nonpos (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) {x : X} (hx : DependsOnVar x Z) :
    ⟪x, digitPoint a (V + V')⟫ ≤ 0 := by
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  have on_Z : DependsOnVar (ϱ • info X Z) Z := dependsOnVar_info.nnreal_smul ϱ
  set f := ϱ • info X Z
  rw [← add_le_iff_nonpos_left (b := ⟪x, f⟫)]
  calc ⟪x, digitPoint a (V + V')⟫ + ⟪x, f⟫ ≤ ⟪x, digitPoint a V ∔ f⟫ := by
        grw [inner_add_inner_le, h.digitPoint_add_coneAdd_info indep hV' le]
    _ ≤ ⟪x, f⟫ := by
        simpa only [inner_comm x] using indep.inner_coneAdd_le dependsOnVar_digitPoint on_Z hx

theorem linearMap {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (hT : T.det ≠ 0) : HasFullNorm X (fun _ => γ) (T ∘ V) :=
  h.of_norm_eq (h.dependsOnFinite.comp T)
    (by rw [X.digitPoint_linearMap h.dependsOnFinite hT (by simp)])

theorem chart_comp {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {P : SpectralMeasure.PolynomialCoords κ} (s) : HasFullNorm X (fun _ => γ) (P.chart s ∘ V) :=
  h.linearMap (T := (P.chart s).toLinearMap) (P.chart s).isUnit_det'.ne_zero

theorem isLocalDegreeCondition_digitPoint {P : SpectralMeasure.PolynomialCoords κ} {s}
    (h : HasFullNorm X b (P.chart s ∘ V)) (small : P.HasSmallGaps b) :
    IsLocalDegreeCondition P a V s (profileInner a b) (X.digitPoint b (P.chart s ∘ V)) :=
  ⟨b, _, h.isCompactlySupported, h.absorbsTranslation,
    by simpa using small.forcesLocalParabolicDegree⟩

open ParabolicBundle in

theorem le_inner_fibre_hnFiltration [Fintype ι] {P : SpectralMeasure.PolynomialCoords κ} {u : 𝓞 F}
    (h : HasFullNorm X a (P.chart u ∘ V)) {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F}
    (nodes : ∀ i, ν i = (node i).map (algebraMap _ F)) (off : ↑(u : F) ∉ Set.range ν)
    (interlaced : P.IsChain Interlaced a) {y : ι → X} {d : ι → ℝ}
    (test : ∀ i, IsLocalDegreeCondition P a V (node i) (d i) (y i)) :
    ∑ i, d i - P.orbitDegreeBound a ≤
      ⟪X.digitPoint a (P.chart u ∘ V), (hnFiltration ν y).fibre (u : F)⟫ := by
  rw [← X.isConeEmbedding_reduce.map_inner, h.reduce_digitPoint]
  exact le_inner_reduce_fibre_hnFiltration nodes off interlaced h test

theorem inner_digitPoint (h : HasFullNorm X (a + b) V) :
    ⟪X.digitPoint a V, digitPoint b V⟫ = profileInner a b :=
  h.inner_digitPoint_of_le (by simp) (by simp)

theorem digitPoint_add (h : HasFullNorm X (a + b) V) :
    X.digitPoint (a + b) V = digitPoint a V ∔ digitPoint b V := by
  refine X.isConeEmbedding_reduce.isometry.injective ?_
  rw [X.isConeEmbedding_reduce.map_coneAdd, h.reduce_digitPoint, h.limitDigitFiltration_add,
    (h.of_le (by simp)).reduce_digitPoint, (h.of_le (by simp)).reduce_digitPoint]

theorem digitPoint_sumElim (h : HasFullNorm X (Sum.elim a a') (concat V U)) :
    X.digitPoint (Sum.elim a a') (concat V U) = digitPoint a V ∔ digitPoint a' U := by
  have split : Sum.elim a a' = Sum.elim a (0 : κ' → _) + Sum.elim (0 : κ → _) a' := by
    simp [← Sum.elim_add_add]
  rw [split] at h ⊢
  rw [h.digitPoint_add, ← X.digitPoint_comp .inl h.dependsOnFinite (by simp),
    ← X.digitPoint_comp .inr h.dependsOnFinite (by simp)]
  rfl

theorem digitPoint_sum {I : Finset ι} {a : ι → κ → DigitProfile}
    (h : HasFullNorm X (∑ i ∈ I, a i) V) :
    X.digitPoint (∑ i ∈ I, a i) V = coneSum I fun i => digitPoint (a i) V := by
  symm
  refine coneSum_induction_on
    (P := fun J x => HasFullNorm X (∑ i ∈ J, a i) V → x = digitPoint (∑ i ∈ J, a i) V) I
    (fun _ => X.digitPoint_zero.symm) (fun i _ J hi x ih full => ?_) h
  rw [Finset.sum_cons] at full ⊢
  rw [ih (full.of_le (by simp)), full.digitPoint_add]

theorem condProj_digitPoint_add_coneAdd_info (h : HasFullNorm X a V') (indep : Independent Z Z')
    (hV : V.FactorsThrough Z) (hV' : V'.FactorsThrough Z') (le : a ≤ ϱ • 1) :
    condProj Z' (digitPoint a (V + V') ∔ ϱ • info X Z) = digitPoint a V' := by
  rw [add_comm, h.digitPoint_add_coneAdd_info (indep.symm.mono hV' .rfl) hV le, coneAdd_comm]
  exact indep.condProj_coneAdd_eq_right (dependsOnVar_info.nnreal_smul ϱ)
    (dependsOnVar_digitPoint.mono hV')

theorem inner_digitPoint_nonneg (h : HasFullNorm X a V) {x : X} [IsCentered x]
    (hx : IsFinitelySupported x) : 0 ≤ ⟪x, digitPoint a V⟫ := by
  obtain ⟨I, hI⟩ := hx
  let Z := pair (pattern I) V
  have hZ : DependsOnFinite Z := (dependsOnFinite_pattern I).prodMk h.dependsOnFinite
  replace hI : DependsOnVar x Z := hI.pair_left V
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  suffices ∀ δ > 0, 0 ≤ ⟪digitPoint a V, x⟫ + 2 * ϱ * δ * ‖x‖ by
    simpa [inner_comm] using le_apply_zero this
  intro δ δ_pos
  obtain ⟨D, S, fresh : Independent D Z, indep : Independent S Z, carry⟩ :=
    hZ.exists_sqrt_entropy_add_sub_le (factorsThrough_pair_right ..) δ_pos
  have near : dist (X.digitPoint a (D + V)) (digitPoint a S) ≤ 2 * ϱ * δ := by
    grw [X.dist_digitPoint_le_mul_sqrt_entropy
      (fresh.left.add h.dependsOnFinite) indep.left bounded, carry]
  let n := ϱ • info X D
  have on_D : DependsOnVar n D := dependsOnVar_info.nnreal_smul ϱ
  have absorbed := calc ⟪x, digitPoint a (D + V)⟫
    _ = ⟪x, digitPoint a (D + V)⟫ + ⟪x, n⟫ := by rw [fresh.symm.inner_eq_zero hI on_D, add_zero]
    _ ≤ ⟪x, digitPoint a V ∔ n⟫ := by
        grw [inner_add_inner_le, add_comm D,
          h.digitPoint_add_coneAdd_info fresh.of_pair_right.symm .rfl bounded]
    _ = ⟪digitPoint a V, x⟫ := by
        rw [inner_comm, coneAdd_comm,
          fresh.inner_coneAdd_left on_D (dependsOnVar_digitPoint.pair_right _) hI]
  calc 0 = ⟪digitPoint a S, x⟫ := (indep.inner_eq_zero dependsOnVar_digitPoint hI).symm
    _ ≤ ⟪digitPoint a (D + V), x⟫ + 2 * ϱ * δ * ‖x‖ := inner_le_inner_add_of_dist_le near x
    _ ≤ _ := by grw [inner_comm, absorbed]

theorem digitPoint_add_coneAdd_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) {y : X} [IsCentered y] (hy : DependsOnVar y Z) :
    X.digitPoint a (V + V') ∔ y ∔ ϱ • info X Z = X.digitPoint a V ∔ (y ∔ ϱ • info X Z) := by
  have absorbs := h.digitPoint_add_coneAdd_info indep hV' le
  have on_V : DependsOnVar (X.digitPoint a V) V := dependsOnVar_digitPoint
  have hn : DependsOnVar (ϱ • info X Z) Z := dependsOnVar_info.nnreal_smul ϱ
  set x := X.digitPoint a (V + V')
  set n := ϱ • info X Z
  have acute : 0 ≤ ⟪y, x⟫ := (h.add_of_independent (indep.mono .rfl hV')).inner_digitPoint_nonneg
    (hy.isFinitelySupported indep.right)
  have splits : Splits n x y := .of_le <|
    calc ⟪y, n ∔ x⟫ = ⟪digitPoint a V ∔ n, y⟫ := by rw [coneAdd_comm, absorbs, inner_comm]
      _ ≤ ⟪n, y⟫ := indep.inner_coneAdd_le on_V hn hy
      _ ≤ ⟪y, n⟫ + ⟪y, x⟫ := by grw [← acute, add_zero, inner_comm]
  calc x ∔ y ∔ n = n ∔ x ∔ y := by rw [splits.coneAdd_assoc, coneAdd_comm]
    _ = digitPoint a V ∔ n ∔ y := by rw [coneAdd_comm n, absorbs]
    _ = digitPoint a V ∔ (y ∔ n) := by rw [indep.coneAdd_assoc on_V hn hy, coneAdd_comm n]

end HasFullNorm

variable {R : Type} [CommRing R] {C : SplittingHoms F R κ} {U V T : SampleSpace → R} {p q r : ℕ}

theorem HasFullNorm.digitPoint_prod (h : HasFullNorm X (Sum.elim a b) (C.prod ∘ pair V U)) :
    X.digitPoint (Sum.elim a b) (C.prod ∘ pair V U) =
      X.digitPoint a (C ∘ V) ∔ X.digitPoint b (C ∘ U) :=
  digitPoint_sumElim (V := C ∘ V) h

theorem SplittingHoms.digitPoint_add_smul_coneAdd_info (h : HasFullNorm X a (C ∘ V))
    (indep : Independent V Z) (hT : T.FactorsThrough Z) (hq : q ≠ 0) (le : a ≤ 1) :
    X.digitPoint a (C ∘ (T + q • V)) ∔ info X Z = X.digitPoint a (C ∘ V) ∔ info X Z := by
  let W := (q : 𝓞 F) • C ∘ V
  have apart : Independent W Z := indep.comp_left ((q : 𝓞 F) • C ·)
  have same : X.digitPoint a W = X.digitPoint a (C ∘ V) :=
    digitPoint_smul_right h.dependsOnFinite (mod_cast hq)
  have full : HasFullNorm X a W := h.of_norm_eq apart.left congr(‖$same‖)
  have image : C ∘ (T + q • V) = W + C ∘ T := by simp [W, funext_iff, add_comm]
  calc X.digitPoint a (C ∘ (T + q • V)) ∔ info X Z
    _ = X.digitPoint a (W + C ∘ T) ∔ info X Z := by rw [image]
    _ = X.digitPoint a W ∔ info X Z := by
        simpa using full.digitPoint_add_coneAdd_info (ϱ := 1) apart (hT.comp_left _) (by simpa)
    _ = X.digitPoint a (C ∘ V) ∔ info X Z := by rw [same]

namespace IsPeriodSum

variable {θ : DigitProfile}

theorem red_digitPoint {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (h : IsPeriodSum 𝔭.p r θ)
    (hV : UniformMod (𝔭.p ^ r) V Z) :
    𝔭.red (X.digitPoint (fun _ => θ) (C ∘ V)) =
      𝔭.red (info X (coordMod C.basis (𝔭.p ^ r) ∘ V)) := by
  classical
  let ω := C.basis
  let T := (Matrix.of fun k j => C (ω j) k).toLin'
  let N (o k) : 𝓞 F := ω.repr (V o) k
  have det : T.det ≠ 0 := by simpa [T] using C.det_ne_zero
  have image (o k) : C (V o) k = T (N o) k :=
    calc _ = C (∑ j, ω.repr (V o) j • ω j) k := by rw [ω.sum_repr]
      _ = _ := by simp [T, N, Matrix.mulVec, dotProduct, mul_comm]
  have local_N : DependsOnFinite N := hV.dependsOnFinite.comp fun x k => (ω.repr x k : 𝓞 F)
  calc _ = 𝔭.red (X.digitPoint (fun _ => θ) (T ∘ N)) :=
        congr(𝔭.red (X.digitPoint _ $(funext₂ image)))
    _ = 𝔭.red (X.digitPoint (fun _ => θ) N) := by rw [X.digitPoint_linearMap local_N det (by simp)]
    _ = _ := X.red_digitPoint_pi (ZMod.ker_intCastRingHom_pow _) (fun _ => h)
        (hV.dependsOnFinite.comp ω.equivFun) hV.uniform

variable (h : IsPeriodSum p r θ)
include h

theorem hasFullNorm_hom (hV : UniformMod (p ^ r) V Z) :
    HasFullNorm X (fun _ => θ) (C ∘ V) := by
  have := Fact.mk h.prime
  obtain ⟨v, rfl⟩ := exists_prime_above F p
  exact (hasFullNorm_and_reduce_eq_of_red_eq (fun _ => h) (hV.dependsOnFinite.comp _) hV.uniform
    (by simp [Nat.card_fun]) (h.red_digitPoint hV)).1

theorem digitPoint_eq_info {E : SampleSpace → κ → ZMod (p ^ r)} (hE : Uniform E) :
    X.digitPoint (fun _ => θ) (C ∘ boxRep C.basis ∘ E) = info X E :=
  have full := h.hasFullNorm_hom (uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit)
  full.digitPoint_eq_info_of_isPeriodSum (fun _ => h) hE (.comp_left .rfl (C ∘ boxRep _))

variable (ha : ∀ k, (a k).IsSupportedIn θ)
include ha

theorem hasFullNorm (hV : UniformMod (p ^ r) V Z) : HasFullNorm X a (C ∘ V) :=
  (h.hasFullNorm_hom hV).of_isSupportedIn ha

theorem digitPoint_add_coneAdd (le : b ≤ a) (uniform : UniformMod (p ^ r) (pair V U)) :
    X.digitPoint b (C ∘ (U + V)) ∔ X.digitPoint a (C ∘ V) =
      X.digitPoint b (C ∘ U) ∔ X.digitPoint a (C ∘ V) := by
  have hV : HasFullNorm X a (C ∘ V) := h.hasFullNorm ha uniform.fst
  have hb (k) : (b k).IsSupportedIn θ := (ha k).of_le (le k)
  have hU : HasFullNorm X b (C ∘ U) := h.hasFullNorm hb uniform.snd
  have both : HasFullNorm X (Sum.elim a b) (C.prod ∘ pair V U) :=
    h.hasFullNorm (Sum.rec ha hb) uniform
  set x := X.digitPoint a (C ∘ V)
  set y := X.digitPoint b (C ∘ U)
  have pythagoras : ‖x ∔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← both.digitPoint_prod, both.norm_sq_eq, profileInner_sumElim, hV.norm_sq_eq,
      hU.norm_sq_eq]
  have orthogonal : ⟪y, x⟫ = 0 := by linarith [norm_coneAdd_sq x y, inner_comm x y]
  have absorbed : X.digitPoint b (C ∘ U + C ∘ V) ∔ x = y ∔ x :=
    hU.digitPoint_add_coneAdd_of_absorbsTranslation (hV.absorbsTranslation.of_le le)
      hV.dependsOnFinite orthogonal.le
  rwa [← map_comp_add] at absorbed

variable (hb : ∀ k, (b k).IsSupportedIn θ)
include hb

theorem digitPoint_add (hV : UniformMod (p ^ r) V Z) :
    X.digitPoint (a + b) (C ∘ V) = X.digitPoint a (C ∘ V) ∔ X.digitPoint b (C ∘ V) :=
  (h.hasFullNorm (fun k => (ha k).add (hb k)) hV).digitPoint_add

theorem inner_digitPoint_eq_profileInner (hV : UniformMod (p ^ r) V Z) :
    ⟪X.digitPoint a (C ∘ V), X.digitPoint b (C ∘ V)⟫ = profileInner a b :=
  (h.hasFullNorm (fun k => (ha k).add (hb k)) hV).inner_digitPoint

end IsPeriodSum

end FiltrationCone
