module

public import New.Lift.FullNorm.Curve

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Filter Topology Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  {A : FiltrationCone F} {Φ : SplittingHoms F R κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c : κ → DigitProfile} {m : ℕ} {V U : SampleSpace → R}

open SplittingHoms

local notation:max "ζ " a:max V:max => A.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

open ParabolicBundle LimitBundleFiltration

variable {θ : DigitProfile} {t lo : ℝ≥0} {Ω : LimitBundleFiltration A}

variable (𝔭 a c m V U θ t lo) in

structure SplittingHoms.NarrowPencil (Φ : SplittingHoms F R κ) (Ω : LimitBundleFiltration A) :
    Prop extends IsJetCurve a c (Φ.prod ∘ pair V U) Ω where
  isPeriodSum : IsPeriodSum 𝔭.p m θ
  isSupportedIn k : (a k).IsSupportedIn θ
  uniform : UniformMod (𝔭.p ^ m) (pair V U)
  gap : ∀ {k i μ}, a k i μ ≠ c k i μ → μ ∈ Set.Icc (lo : ℝ) (𝔭.p * t)
  lt : t < lo

variable (A) in

theorem IsPeriodSum.exists_narrowPencil (h : IsPeriodSum 𝔭.p m θ)
    (full : ∀ k, (a k).IsSupportedIn θ)
    (uniform : UniformMod (𝔭.p ^ m) (pair V U))
    (interlaced : ∀ k, DigitProfile.Interlaced (a k) (c k))
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → μ ≤ 𝔭.p * t) (lt : t < lo) :
    ∃ Ω : LimitBundleFiltration A, Φ.NarrowPencil 𝔭 (cutBelow a c lo) c m V U θ t lo Ω := by
  set a' := cutBelow a c lo
  obtain ⟨c_le, le_a⟩ : c ≤ a' ∧ a' ≤ a := cutBelow_mem_Icc fun k => (interlaced k).le
  have cut (k) : (a' k).Interlaced (c k) :=
    { le := c_le k
      succ_le i μ := (le_a k (i + 1) μ).trans ((interlaced k).succ_le i μ) }
  have pair_full : A.HasFullNorm (fun _ => θ) (Φ.prod ∘ pair V U) :=
    h.hasFullNorm_hom uniform
  have left (k) : (a' k).IsSupportedIn θ := (full k).of_le (le_a k)
  obtain ⟨Ω, curve⟩ := exists_isJetCurve pair_full left cut
  have narrow {k i μ} (ne : a' k i μ ≠ c k i μ) : μ ∈ Set.Icc (lo : ℝ) (𝔭.p * t) := by
    obtain ⟨lo_lt, differ⟩ : lo < μ ∧ a k i μ ≠ c k i μ := lt_and_ne_of_cutBelow_ne ne
    exact ⟨lo_lt.le, gap k i μ differ⟩
  exact ⟨Ω, { curve with isPeriodSum := h, isSupportedIn := left, gap := narrow, uniform, lt }⟩

namespace SplittingHoms.NarrowPencil

variable (g : Φ.NarrowPencil 𝔭 a c m V U θ t lo Ω) {W W' : SampleSpace → R}
include g

local notation "𝐳" W:max => red (ζ (fun _ => θ) W)

theorem isSupportedIn_right (k) : (c k).IsSupportedIn θ :=
  (g.isSupportedIn k).of_le (g.le k)

theorem fibre_jetCurve (n : ℤ) :
    Ω.fibre ((n : 𝓞 F) : F) = ζ a (V + (n : R) • U) ∔ ζ c U := by
  have sheared : taylorCoordsAt (n : 𝓞 F) ∘ Φ.prod ∘ pair V U =
      Φ.prod ∘ pair (V + (n : R) • U) U := by simp [funext_iff]
  have full : A.HasFullNorm (Sum.elim a c) (Φ.prod ∘ pair (V + (n : R) • U) U) :=
    sheared ▸ g.full (n : 𝓞 F)
  rw [g.fibre_eq n, sheared, full.digitPoint_prod]

local notation "Ω̄" => IsDedekindDomain.HeightOneSpectrum.redBundleFiltration 𝔭 Ω
local notation "Δ" =>
  SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords κ)
local notation "IsCondition" s:max y:max b:max => IsLocalDegreeCondition (linearPolynomialCoords κ)
  (Sum.elim a c) (SplittingHoms.prod Φ ∘ pair V U) s b y

theorem hasFiniteDegree_red : Ω̄.HasFiniteDegree := ⟨_, g.degreeLE_red _⟩

theorem neg_le_inner_redJetCurve {β} (Z : SampleSpace → β) :
    -(profileMass a + profileMass c) ≤ ⟪Ω̄, const (red (oppositeInfo A Z))⟫ := by
  calc _ = -profileMass (Sum.elim a c) := by simp [profileMass]
    _ ≤ ⟪Ω, const (oppositeInfo A Z)⟫ := g.le_inner fun u =>
      A.neg_profileMass_le_inner_digitPoint Z g.isCompactlySupported (g.full u).dependsOnFinite
    _ ≤ _ := 𝔭.inner_const_le_redBundleFiltration ..

theorem inner_add_inner_le_profileMass
    (hW : UniformMod (𝔭.p ^ m) (pair W W')) (s) :
    ⟪Ω̄.fibre s, 𝐳 W⟫ + ⟪Ω̄.fibre s, 𝐳 W'⟫ ≤
      profileMass a + profileMass c := by
  rw [g.isPeriodSum.red_digitPoint hW.fst, g.isPeriodSum.red_digitPoint hW.snd]
  have opposite {β} (Z : SampleSpace → β) : -(profileMass a + profileMass c) ≤
      ⟪Ω̄.fibre s, red (oppositeInfo A Z)⟫ :=
    (g.neg_le_inner_redJetCurve Z).trans (inner_const_le_inner_fibre ..)
  exact 𝔭.inner_red_info_add_le (opposite _) hW.uniform_pair

theorem degree_le_gapWeight : Δ ≤ g.gapWeight (𝔭.p * t) :=
  g.orbitDegreeBound_le_gapWeight fun _ _ _ ne => (g.gap ne).2

theorem isCondition_smul {s} (top : line s ∘ Φ.prod ∘ pair V U = Φ ∘ W)
    (hW : UniformMod (𝔭.p ^ m) W) {τ : ℝ≥0} {b}
    (le : b ≤ τ * profileMass c + g.gapWeight τ) :
    IsCondition s (τ • ζ (fun _ => θ) W) b :=
  have full : A.HasFullNorm (fun _ => θ) (Φ ∘ W) := g.isPeriodSum.hasFullNorm_hom hW
  g.isCondition_smul_of_eq_one full.isCompactlySupported g.isSupportedIn
    (top ▸ full.absorbsTranslation) (by simpa)

theorem isCondition_infty : IsCondition OnePoint.infty ((𝔭.p * t) • ζ (fun _ => θ) U)
    (𝔭.p * t * profileMass c + Δ) :=
  g.isCondition_smul (by simp [funext_iff]) g.uniform.snd
    (add_le_add_right g.degree_le_gapWeight _)

theorem isCondition_natCast (w : ℕ) : IsCondition (w : 𝓞 F)
    (lo • ζ (fun _ => θ) (V + (w : R) • U)) (lo * profileMass a) :=
  g.isCondition_smul (by simp [funext_iff]) (g.uniform.pair_add_smul w).fst
    (g.mul_profileMass_le_add_gapWeight fun _ _ _ ne => (g.gap ne).1)

theorem le_localParabolicDegree_redJetCurve {u : 𝓞 F} {x b} (test : IsCondition u x b) :
    b ≤ localParabolicDegree (𝔭.toResidue u) (red x) Ω̄ := by
  have cap (w : ℕ) (s) : ⟪Ω̄.fibre s, 𝐳 (V + (w : R) • U)⟫ +
      ⟪Ω̄.fibre s, 𝐳 U⟫ ≤ profileMass a + profileMass c :=
    g.inner_add_inner_le_profileMass (g.uniform.pair_add_smul w) s
  simpa using g.le_localParabolicDegree g.lt (hub := g.isCondition_infty)
    (linear := (g.isCondition_natCast ·)) (cap := (cap ·)) test

theorem add_le_localParabolicDegree_zero : 𝔭.p * t * profileMass c + Δ ≤
    localParabolicDegree (𝔭.toResidue 0) ((𝔭.p * t) • 𝐳 V) Ω̄ := by
  let x := (𝔭.p * t) • ζ (fun _ => θ) V
  have top : line (0 : 𝓞 F) ∘ Φ.prod ∘ pair V U = Φ ∘ V := by simp [funext_iff]
  have gains : IsCondition (0 : 𝓞 F) x (𝔭.p * t * profileMass c + Δ) :=
    g.isCondition_smul top g.uniform.fst (add_le_add_right g.degree_le_gapWeight _)
  have reduced : red x = (𝔭.p * t) • 𝐳 V := 𝔭.red_smul ..
  exact reduced ▸ g.le_localParabolicDegree_redJetCurve gains

theorem degree_le_degree_redBundleFiltration : Δ ≤ Ω̄.degree := by
  let v := Ω̄.fibre (𝔭.toResidue (1 : ℕ))
  have seen : lo * profileMass a ≤ lo * ⟪v, 𝐳 (V + U)⟫ := by
    grw [g.le_localParabolicDegree_redJetCurve (g.isCondition_natCast 1),
      localParabolicDegree_le_inner_fibre, 𝔭.red_smul, CatZeroCone.inner_smul_right,
      Nat.cast_one (R := R), one_smul]
  have both : ⟪v, 𝐳 (V + U)⟫ + ⟪v, 𝐳 V⟫ ≤ profileMass a + profileMass c :=
    g.inner_add_inner_le_profileMass (by simpa [add_comm U] using g.uniform.swap.pair_add_smul 1) _
  have unseen : ⟪v, 𝐳 V⟫ ≤ profileMass c := by
    linarith [le_of_mul_le_mul_left seen g.lt.pos]
  let x := (𝔭.p * t) • 𝐳 V
  refine le_of_add_le_add_left (a := 𝔭.p * t * profileMass c) ?_
  calc 𝔭.p * t * profileMass c + Δ
    _ ≤ localParabolicDegree (𝔭.toResidue 0) x Ω̄ := g.add_le_localParabolicDegree_zero
    _ ≤ ⟪Ω̄, const x⟫ + Ω̄.degree := g.hasFiniteDegree_red.localParabolicDegree_le ..
    _ ≤ ⟪v, x⟫ + Ω̄.degree := add_le_add_left (inner_const_le_inner_fibre ..) _
    _ = 𝔭.p * t * ⟪v, 𝐳 V⟫ + Ω̄.degree := by simp [x, CatZeroCone.inner_smul_right]
    _ ≤ 𝔭.p * t * profileMass c + Ω̄.degree := by grw [unseen]

end SplittingHoms.NarrowPencil

theorem SplittingHoms.samePairing_shear {t : ℝ} (ht : 0 < t)
    (inside : ∀ k, (a k).IsSupportedIn (.window m t (𝔭.p * t)))
    (interlaced : ∀ k, (a k).Interlaced (c k))
    (small : ∀ k i μ, a k i μ ≤ c k i μ + μ.toNNReal)
    (uniform : UniformMod (𝔭.p ^ m) (pair V U)) :
    𝔭.pairing.SamePairing (ζ a (V - 𝔭.p • U) ∔ ζ c U) (ζ a V ∔ ζ c U) := by
  lift t to ℝ≥0 using ht.le
  have pencil : IsPencilProfile a c := ⟨⟨ht, inside⟩, interlaced⟩
  have gap (k i μ) (ne : a k i μ ≠ c k i μ) : μ ∈ Set.Ioc (t : ℝ) (𝔭.p * t) :=
    ((inside k).mem_box (pencil.ne_zero ne)).2
  have fills : IsPeriodSum 𝔭.p m (.window m t (𝔭.p * t)) := isPeriodSum_period 𝔭.prime_p ht m
  intro η
  let β (e) (n : ℤ) := 𝔭.pairing.pair η (ζ e (V + (n : R) • U) ∔ ζ c U)
  suffices β a (-𝔭.p) = β a 0 by simpa [β, sub_eq_add_neg, Nat.cast_smul_eq_nsmul]
  have continuous : Continuous fun y => 𝔭.pairing.pair η (y ∔ ζ c U) :=
    (LipschitzWith.of_le_add_mul' ‖η‖ fun x x' => by
      linarith [𝔭.pairing.pair_sub_pair_le_mul_dist_right η x x']).continuous.comp (by fun_prop)
  have limit (n : ℤ) : Tendsto (fun s => β (cutBelow a c s) n) (𝓝[>] t) (𝓝 (β a n)) := by
    let X := V + (n : R) • U
    have full : A.HasFullNorm a (Φ ∘ X) := fills.hasFullNorm inside (uniform.pair_add_smul n).fst
    have cuts : Tendsto (fun s => ζ (cutBelow a c s) X) (𝓝[>] t) (𝓝 (ζ a X)) :=
      full.tendsto_digitPoint_cutBelow pencil.le fun k i μ ne => (gap k i μ ne).1
    exact (continuous.tendsto _).comp cuts
  suffices ∀ s > t, β (cutBelow a c s) (-𝔭.p) = β (cutBelow a c s) 0 from
    tendsto_nhds_unique_of_eventuallyEq (limit _) (limit _) (eventually_nhdsWithin_of_forall this)
  intro s lt
  obtain ⟨Ω, narrow⟩ : ∃ Ω, Φ.NarrowPencil 𝔭 (cutBelow a c s) c m V U _ t s Ω :=
    fills.exists_narrowPencil A inside uniform interlaced (fun k i μ ne => (gap k i μ ne).2) lt
  have gaps (k i μ) (pos : 0 < μ) : (cutBelow a c s k i μ : ℝ) ≤ c k i μ + μ := by
    grw [DigitProfile.le_def.1 ((cutBelow_mem_Icc pencil.le).2 k), small]
    simp [pos.le]
  have same : 𝔭.pairing.SamePairing (Ω.fibre ((-𝔭.p : ℤ) : 𝓞 F)) (Ω.fibre ((0 : ℤ) : 𝓞 F)) :=
    narrow.samePairing_fibre (.linear gaps) narrow.degree_le_degree_redBundleFiltration (by simp)
  simpa only [narrow.fibre_jetCurve] using same η

end FiltrationCone
