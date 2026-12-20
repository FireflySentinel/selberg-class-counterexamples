module

public import New.Lift.FullNorm.Rules
public import New.Zeta.LocalGain
public import Lib.Probability.SmallCarry

@[expose] public section

open Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
open CenteredFamily
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Γ Δ G α κ : Type} [Fintype Γ]
  [Fintype Δ] [Nonempty Δ] [AddCommGroup Γ] [AddCommGroup G] {e : ℝ} {ψ : Δ → Γ}

section Carry

variable {φ : Γ → G} {t : Δ → G}

theorem HasSmallCarry.leAlong_infoComp_of_factorsThrough (h : HasSmallCarry e φ ψ t) {π : Δ → α}
    (hπ : t.FactorsThrough π) : LeAlong ψ (infoComp X φ) (infoComp X π) (2 * e) := by
  intro E D hE
  let C := carry φ ψ t ∘ pair E D
  have determines {o o'} (same : C o = C o') (known : π (D o) = π (D o')) :
      φ (E o + ψ (D o)) = φ (E o' + ψ (D o')) ↔ φ (E o) = φ (E o') := by
    simp only [C, carry, comp_apply, hπ known] at same
    grind only
  have moved := hE.shear ψ
  calc _ = dist (info X (pair (φ ∘ (E + ψ ∘ D)) (π ∘ D))) (info X (pair (φ ∘ E) (π ∘ D))) := by
        rw [infoComp_apply _ hE.fst, infoComp_apply _ hE.snd, infoComp_apply _ moved.fst,
          info_pair (hE.independent.comp φ π), info_pair (moved.independent.comp φ π)]
    _ ≤ 2 * √(entropy C) :=
        dist_info_le_of_iff (moved.dependsOnFinite.comp (Prod.map φ π))
          (hE.dependsOnFinite.comp (Prod.map φ π))
          (hE.dependsOnFinite.comp _) fun o o' same => by simpa using determines same
    _ ≤ 2 * e := by grw [h hE]

end Carry

variable [Fintype κ]

variable (X) in

def digitFamily (a : κ → DigitProfile) (φ : Δ → κ → 𝓞 L) : CenteredFamily X Δ :=
  .mk (fun D => digitPoint a (φ ∘ D)) fun g _ _ => X.smul_digitPoint g

variable (X) in

structure HasIsometricDigits (χ : DigitProfile) (φ : Δ → κ → 𝓞 L) : Prop where
  hasFullNorm : ∀ ⦃D⦄, Uniform D → HasFullNorm X (fun _ => χ) (φ ∘ D)

variable {χ γ : DigitProfile} {ϱ : ℝ≥0} {a b : κ → DigitProfile} {Δ' : Type}
  [Fintype Δ'] [Nonempty Δ'] {π : Δ' → Δ}

section Laws

variable {φ : Δ → κ → 𝓞 L} {D : SampleSpace → Δ}

theorem digitFamily_apply (hD : Uniform D) : digitFamily X a φ D = digitPoint a (φ ∘ D) :=
  mk_apply hD

theorem digitFamily_comap (hπ : IsBalanced π) :
    (digitFamily X a φ).comap π hπ = digitFamily X a (φ ∘ π) := CenteredFamily.ext fun _ hD => by
  rw [comap_apply _ _ _ hD, digitFamily_apply hD, digitFamily_apply (hD.comp hπ)]
  rfl

theorem digitFamily_smul (c : ℝ≥0) : digitFamily X (c • a) φ = c • digitFamily X a φ :=
  CenteredFamily.ext fun _ hD => by
    rw [nnreal_smul_apply, digitFamily_apply hD, digitFamily_apply hD]
    exact X.digitPoint_smul c

theorem digitFamily_linearEquiv_comp {g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L}
    (le : DependsOnHeavier g.toLinearMap a a) :
    digitFamily X a (g ∘ φ) = digitFamily X a φ := CenteredFamily.ext fun D hD => by
  rw [digitFamily_apply hD, digitFamily_apply hD]
  exact X.digitPoint_linearMap (hD.dependsOnFinite.comp φ) g.isUnit_det'.ne_zero le

theorem digitFamily_const_comp (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) :
    digitFamily X (fun _ => γ) (g ∘ φ) = digitFamily X (fun _ => γ) φ :=
  digitFamily_linearEquiv_comp fun _ _ _ => le_rfl

namespace HasIsometricDigits

variable (h : HasIsometricDigits X χ φ)
include h

omit [Fintype Δ] [Nonempty Δ] in

theorem linearEquiv_comp (T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) : HasIsometricDigits X χ (T ∘ φ) :=
  ⟨fun _ hD => (h.hasFullNorm hD).linearMap (T := T.toLinearMap) T.isUnit_det'.ne_zero⟩

theorem isCompactlySupported (inside : ∀ k, (a k).IsSupportedIn χ) :
    DigitProfile.IsCompactlySupported a :=
  ((h.hasFullNorm (uniform_uniformVariable Δ)).of_isSupportedIn inside).isCompactlySupported

theorem digitFamily_sum {ι : Type} {I : Finset ι} {a : ι → κ → DigitProfile}
    (inside : ∀ k, ((∑ i ∈ I, a i) k).IsSupportedIn χ) :
    digitFamily X (∑ i ∈ I, a i) φ = coneSum I fun i => digitFamily X (a i) φ :=
      CenteredFamily.ext fun _ hD => by
  simp only [coneSum_apply, digitFamily_apply hD,
    ((h.hasFullNorm hD).of_isSupportedIn inside).digitPoint_sum]

variable (ha : ∀ k, (a k).IsSupportedIn χ)
include ha

theorem inner_digitFamily (hb : ∀ k, (b k).IsSupportedIn χ) :
    ⟪digitFamily X a φ, digitFamily X b φ⟫ = profileInner a b := by
  have hD := uniform_uniformVariable Δ
  rw [← inner_apply _ _ (uniformVariable Δ), digitFamily_apply hD, digitFamily_apply hD]
  exact HasFullNorm.inner_digitPoint <| (h.hasFullNorm hD).of_isSupportedIn fun k =>
    (ha k).add (hb k)

theorem inner_digitFamily_one : ⟪digitFamily X a φ, 1⟫ = profileMass a := by
  have hD := uniform_uniformVariable Δ
  rw [← inner_apply _ _ (uniformVariable Δ), digitFamily_apply hD, CenteredFamily.one_apply hD]
  exact HasFullNorm.inner_digitPoint_info ((h.hasFullNorm hD).of_isSupportedIn ha) hD
    (.comp_left .rfl φ)

theorem inner_digitFamily_nonneg (x : CenteredFamily X Δ) : 0 ≤ ⟪digitFamily X a φ, x⟫ := by
  have hD := uniform_uniformVariable Δ
  rw [← inner_apply _ _ (uniformVariable Δ), digitFamily_apply hD, inner_comm]
  exact ((h.hasFullNorm hD).of_isSupportedIn ha).inner_digitPoint_nonneg (x.isFinitelySupported hD)

theorem inner_le_inner_coneAdd (x v : CenteredFamily X Δ) :
    ⟪x, digitFamily X a φ⟫ ≤ ⟪x ∔ v, digitFamily X a φ⟫ := by
  grw [inner_comm x, inner_comm (x ∔ v), ← inner_add_inner_le, ← h.inner_digitFamily_nonneg ha v,
    add_zero]

end HasIsometricDigits

end Laws

variable {φ : Γ → κ → 𝓞 L} {t : Δ → κ → 𝓞 L} {E : SampleSpace → Γ} {D : SampleSpace → Δ}

omit [Fintype Δ] [Nonempty Δ] in

theorem HasSmallCarry.dist_digitFamily_le (adds : HasSmallCarry e φ ψ t) (le : a ≤ ϱ • 1)
    (hE : Uniform (pair E D)) :
    dist (digitFamily X a φ (E + ψ ∘ D)) (digitPoint a (φ ∘ E + t ∘ D)) ≤ 2 * ϱ * e := by
  grw [dist_comm, digitFamily_apply (hE.shear ψ).fst, ← adds hE]
  exact X.dist_digitPoint_le_mul_sqrt_entropy (hE.dependsOnFinite.comp fun p => φ p.1 + t p.2)
    (hE.dependsOnFinite.comp fun p => φ (p.1 + ψ p.2)) le

omit [Fintype Γ] [Fintype Δ] [Nonempty Δ] [AddCommGroup Γ] in

theorem HasIsometricDigits.add (h : HasIsometricDigits X χ φ) (t : Δ → κ → 𝓞 L) :
    HasIsometricDigits X χ (φ ∘ Prod.fst + t ∘ Prod.snd) :=
  ⟨fun P (hP : Uniform (pair (Prod.fst ∘ P) (Prod.snd ∘ P))) =>
    (h.hasFullNorm hP.fst).add_of_independent (hP.independent.comp φ t)⟩

section Seen

omit [AddCommGroup Γ]
variable [Nonempty Γ] {y : CenteredFamily X Δ}

theorem HasIsometricDigits.inner_prod_exchange (h : HasIsometricDigits X χ φ) {t'}
    (h' : HasIsometricDigits X χ t') (ha : ∀ k, (a k).IsSupportedIn χ) (le : b ≤ a)
    (x : CenteredFamily X Γ) :
    let ζ c (ψ : Δ → κ → 𝓞 L) := digitFamily X c (φ ∘ Prod.fst + ψ ∘ Prod.snd)
    ⟪x.prod y, ζ b (t - t')⟫ + ⟪x.prod y, ζ a t⟫ ≤
      ⟪y, digitFamily X b t'⟫ + ⟪x, digitFamily X a φ⟫ := by
  intro ζ
  obtain ⟨U, D, hP⟩ := exists_uniform_pair Γ Δ
  let V := φ ∘ U + t ∘ D
  let W := t' ∘ D
  let v := X.digitPoint a V
  obtain ⟨C, bounded⟩ := exists_le_smul_one a
  have hU : HasFullNorm X a (φ ∘ U) := (h.hasFullNorm hP.fst).of_isSupportedIn ha
  have hV : HasFullNorm X a V := hU.add_of_independent (hP.independent.comp φ t)
  have hW : HasFullNorm X b W :=
    (h'.hasFullNorm hP.snd).of_isSupportedIn fun k => (ha k).of_le (le k)
  have apart : Independent (φ ∘ U) D := hP.independent.comp_left φ
  have on_D : DependsOnVar (X.digitPoint b W) D := dependsOnVar_digitPoint_comp
  have obtuse : ⟪X.digitPoint b W, v⟫ ≤ 0 :=
    hU.inner_digitPoint_add_nonpos apart (.comp_left .rfl t) on_D
  have exchange : X.digitPoint b (V - W) ∔ v = digitPoint b W ∔ v := by
    have absorbs : X.AbsorbsTranslation b (-V) (X.reduce v) := (hV.absorbsTranslation.of_le le).neg
    calc X.digitPoint b (V - W) ∔ v
      _ = digitPoint b (W + -V) ∔ v := by
          rw [← digitPoint_smul_right (hV.dependsOnFinite.sub hW.dependsOnFinite) (r := -1)
            (by simp)]
          simp [neg_add_eq_sub, add_comm W]
      _ = digitPoint b W ∔ v :=
          hW.digitPoint_add_coneAdd_of_absorbsTranslation absorbs (hV.dependsOnFinite.comp (-·))
            obtuse
  have moved : digitPoint b (V - W) ∔ v ∔ C • info X D =
      digitPoint a (φ ∘ U) ∔ (digitPoint b W ∔ C • info X D) := by
    rw [exchange, coneAdd_comm _ v]
    exact hU.digitPoint_add_coneAdd_coneAdd_info apart (.comp_left .rfl t) bounded on_D
  have agree : ζ b (t - t') ∔ ζ a t ∔ .prod 0 (C • 1) =
      (digitFamily X a φ).prod (digitFamily X b t' ∔ C • 1) := by
    refine eq_of_apply_eq (pair U D) ?_
    simpa [hP, hP.fst, hP.snd, prod_pair, digitFamily_apply, ζ, V, add_sub_assoc] using! moved
  calc ⟪x.prod y, ζ b (t - t')⟫ + ⟪x.prod y, ζ a t⟫
    _ ≤ ⟪x.prod y, ζ b (t - t') ∔ ζ a t⟫ := inner_add_inner_le ..
    _ ≤ ⟪x, digitFamily X a φ⟫ + ⟪y, digitFamily X b t'⟫ :=
        inner_prod_le_of_add_smul_one_eq (c := 0) (c' := C) (by simpa using agree)
    _ = _ := add_comm ..

theorem HasIsometricDigits.inner_digitFamily_mono (h : HasIsometricDigits X χ φ)
    (ha : ∀ k, (a k).IsSupportedIn χ) (le : b ≤ a) (x : CenteredFamily X Γ) :
    ⟪x, digitFamily X b φ⟫ ≤ ⟪x, digitFamily X a φ⟫ := by
  have exchange : ⟪x, digitFamily X b φ⟫ +
      ⟪digitFamily X a (φ ∘ Prod.fst + φ ∘ Prod.snd), x.prod 0⟫ ≤ ⟪x, digitFamily X a φ⟫ := by
    simpa [← inner_comap x _ _ (isBalanced_fst (β := Γ)), CenteredFamily.prod, digitFamily_comap,
      inner_comm] using h.inner_prod_exchange (t := φ) (y := 0) h ha le x
  linarith [(h.add φ).inner_digitFamily_nonneg ha (x.prod 0)]

variable {ω ω' : DigitProfile}

abbrev AbsorbsDigits (ω : DigitProfile) (t : Δ → κ → 𝓞 L) (y : CenteredFamily X Δ) : Prop :=
  ∀ ⦃D⦄, Uniform D → X.AbsorbsTranslation (fun _ => ω) (t ∘ D) (X.reduce (y D))

theorem absorbsDigits_infoComp (le : ω ≤ ϱ • 1) {τ : Δ → α}
    (known : t.FactorsThrough τ) : AbsorbsDigits ω t (ϱ • infoComp X τ) := fun D hD => by
  simpa [infoComp_apply _ hD] using
    X.absorbsTranslation_info (hD.dependsOnFinite.comp τ) (known.comp_right D) fun _ => le

theorem AbsorbsDigits.add {y'} (h : AbsorbsDigits ω t y) (h' : AbsorbsDigits ω' t y') :
    AbsorbsDigits (ω + ω') t (y ∔ y') := fun _ hD => by
  filter_upwards [h hD, h' hD] with I ⟨z, hz, le⟩ ⟨z', hz', le'⟩
  refine ⟨fun k => z k ∔ z' k, ?_, fun k => ?_⟩
  · simpa [X.isConeEmbedding_reduce.map_coneAdd] using hz.coneAdd hz'
  · simpa only [← SpectralMeasure.piFiltration_add] using! (le k).leAlong_coneAdd (le' k)

theorem AbsorbsDigits.prod {x} (h : AbsorbsDigits ω φ x) (h' : AbsorbsDigits ω t y) :
    AbsorbsDigits ω (φ ∘ Prod.fst + t ∘ Prod.snd) (x.prod y) := by
  intro P (hP : Uniform (pair (Prod.fst ∘ P) (Prod.snd ∘ P)))
  rw [show P = pair (Prod.fst ∘ P) (Prod.snd ∘ P) from rfl, prod_pair hP,
    X.isConeEmbedding_reduce.map_coneAdd]
  exact (h hP.fst).coneAdd (h' hP.snd)

def missedMass (ω : DigitProfile) (b : κ → DigitProfile) (φ : Γ → κ → 𝓞 L) (t : Δ → κ → 𝓞 L)
    (y : CenteredFamily X Δ) (x : CenteredFamily X Γ := digitFamily X (fun _ => ω) φ) : ℝ :=
  profileInner b (fun _ => ω) - ⟪x.prod y, digitFamily X b (φ ∘ Prod.fst + t ∘ Prod.snd)⟫

theorem missedMass_comap (hπ : IsBalanced π) (x) :
    missedMass ω b φ (t ∘ π) (y.comap π hπ) x = missedMass ω b φ t y x := by
  rw [missedMass, missedMass, ← inner_comap (.prod x y) _ _ (isBalanced_id.prodMap hπ),
    digitFamily_comap]
  simp only [CenteredFamily.prod, comap_add, comap_comap]
  rfl

theorem missedMass_comp (T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L) :
    missedMass ω b (T ∘ φ) (T ∘ t) y = profileInner b (fun _ => ω) -
      ⟪(digitFamily X (fun _ => ω) φ).prod y,
        digitFamily X b (T ∘ (φ ∘ Prod.fst + t ∘ Prod.snd))⟫ := by
  rw [missedMass, digitFamily_const_comp, map_comp_add]
  rfl

theorem missedMass_map_le (hπ : IsBalanced π) (w : CenteredFamily X Δ') :
    missedMass ω b φ t (w.map π hπ) ≤ missedMass ω b φ (t ∘ π) w := by
  let x := digitFamily X (fun _ => ω) φ
  have forget : IsBalanced (Prod.map (id : Γ → Γ) π) := isBalanced_id.prodMap hπ
  have projected : (x.prod w).map _ forget = x.prod (w.map π hπ) := by
    rw [CenteredFamily.map_prod isBalanced_id hπ, map_id]
  refine sub_le_sub_left ?_ _
  grw [← projected, ← inner_comap_le_inner_map,
    digitFamily_comap]
  rfl

namespace HasIsometricDigits

theorem absorbsDigits (h : HasIsometricDigits X χ φ) (hω : ω.IsSupportedIn χ)
    (le : ω' ≤ ω := by rfl) : AbsorbsDigits ω' φ (digitFamily X (fun _ => ω) φ) := fun _ hE => by
  have full := (h.hasFullNorm hE).of_isSupportedIn fun _ => hω
  simpa [digitFamily_apply hE] using full.absorbsTranslation.of_le fun _ => le

variable (h : HasIsometricDigits X χ φ) (ha : ∀ k, (a k).IsSupportedIn χ)
include h ha

theorem missedMass_coneAdd_le (x : CenteredFamily X Γ) (v : CenteredFamily X Δ) :
    missedMass ω a φ t (y ∔ v) x ≤ missedMass ω a φ t y x := by
  refine sub_le_sub_left ?_ _
  simpa [prod_add_prod] using (h.add t).inner_le_inner_coneAdd ha (x.prod y) (.prod 0 v)

theorem profileInner_le_inner {x : CenteredFamily X Γ} (absorbs : AbsorbsDigits ω φ x) :
    profileInner a (fun _ => ω) ≤ ⟪x, digitFamily X a φ⟫ := by
  have hE := uniform_uniformVariable Γ
  have full := (h.hasFullNorm hE).of_isSupportedIn ha
  rw [← inner_apply _ _ (uniformVariable Γ), digitFamily_apply hE, inner_comm]
  exact full.profileInner_le_inner_digitPoint (absorbs hE)

variable (hω : ω.IsSupportedIn χ)
include hω

theorem missedMass_le_of_absorbsDigits (le : b ≤ a) (le' : ω' ≤ ω)
    {x} (records : AbsorbsDigits ω' φ x)
    {t' : Δ → κ → 𝓞 L} {f} (absorbs : AbsorbsDigits ω' (t' - t) f) :
    missedMass ω' b φ t' (y ∔ f) x ≤ missedMass ω a φ t y := by
  let u := digitFamily X (fun _ => ω) φ
  let V := t ∘ Prod.snd (α := Γ)
  let W := φ ∘ Prod.fst + t' ∘ Prod.snd
  let m := x.prod f
  let y' := y.comap _ (isBalanced_snd (α := Γ))
  let z := y' ∔ m
  have hb (k) := (ha k).of_le (le k)
  have on_pairs : x.prod (y ∔ f) = z := by
    rw [← zero_coneAdd x, ← prod_add_prod]
    simp [z, y', m, CenteredFamily.prod]
  have full : ⟪u, digitFamily X a φ⟫ = profileInner a fun _ => ω := by
    rw [h.inner_digitFamily (fun _ => hω) ha, profileInner_comm]
  have exchange : missedMass ω' b φ t' (y ∔ f) x ≤
      missedMass ω' b φ (V - W) z u + missedMass ω a φ V z u := by
    simp only [missedMass, on_pairs]
    linarith [h.inner_prod_exchange (t := V) (y := z) (h.add t') ha le u]
  have difference : AbsorbsDigits ω' (V - W) m := fun _ hP => by
    convert (records.prod absorbs hP).neg
    ext
    simp [V, W]
    ring
  have first := calc missedMass ω' b φ (V - W) z u
    _ ≤ missedMass ω' b φ (V - W) m u := by grw [← h.missedMass_coneAdd_le hb u y', coneAdd_comm]
    _ ≤ 0 := sub_nonpos.2 <| (h.add _).profileInner_le_inner hb
        ((h.absorbsDigits hω le').prod difference)
  have second := calc missedMass ω a φ V z u
    _ ≤ missedMass ω a φ V y' u := h.missedMass_coneAdd_le ha u m
    _ = missedMass ω a φ t y := missedMass_comap ..
  linarith

theorem missedMass_le_of_records (le : b ≤ a) (le' : ω' ≤ ω)
    {x} (records : AbsorbsDigits ω' φ x) : missedMass ω' b φ t y x ≤ missedMass ω a φ t y := by
  have zero : AbsorbsDigits ω' (t - t) (0 : CenteredFamily X Δ) := by
    refine fun _ _ => .of_forall fun _ => ⟨0, ?_, fun _ _ _ _ => by simp⟩
    simpa [X.isConeEmbedding_reduce.map_zero] using .zero
  grw [← h.missedMass_le_of_absorbsDigits ha hω le le' records zero, coneAdd_zero]

theorem missedMass_mono (le : b ≤ a) (le' : ω' ≤ ω := by rfl) :
    missedMass ω' b φ t y ≤ missedMass ω a φ t y :=
  h.missedMass_le_of_records ha hω le le' (h.absorbsDigits (hω.of_le le'))

omit ha in

theorem missedMass_le_sum {I : Finset α} {p : α → κ → DigitProfile}
    (inside : ∀ i ∈ I, ∀ k, (p i k).IsSupportedIn χ) (le : b ≤ ∑ i ∈ I, p i) :
    missedMass ω b φ t y ≤ ∑ i ∈ I, missedMass ω (p i) φ t y := by
  have total (k) : ((∑ i ∈ I, p i) k).IsSupportedIn χ := isSupportedIn_sum inside k
  grw [h.missedMass_mono total hω le]
  simp only [missedMass, Finset.sum_sub_distrib]
  grw [profileInner_sum_left (h.isCompactlySupported total), (h.add t).digitFamily_sum total,
    ← sum_inner_le_inner_coneSum]

theorem missedMass_le_add_smul_one {ε θ : ℝ≥0}
    (near : ∀ k j μ, a k j μ ≠ 0 → ϱ ∈ Icc (ω j μ) ((1 + ε) * ω j μ)) :
    missedMass ω a φ t y ≤
      missedMass ((θ + 1) • ω) a φ t (y ∔ (θ * ϱ) • 1) + θ * (ε * profileInner a fun _ => ω) := by
  let x := digitFamily X (fun _ => ω) φ
  let v := θ • (ω ⊓ ϱ • 1)
  have records : AbsorbsDigits (ω + v) φ (x ∔ (θ * ϱ) • 1) := (h.absorbsDigits hω).add
    (absorbsDigits_infoComp (fun j μ => by simp [v, mul_min]) (injective_id.factorsThrough _))
  have le : ω + v ≤ (θ + 1) • ω := fun j μ => by simp [v, add_mul, add_comm, mul_min]
  have compact := h.isCompactlySupported ha
  have recorded : missedMass (ω + v) a φ t (y ∔ (θ * ϱ) • 1) (x ∔ (θ * ϱ) • 1) =
      missedMass ω a φ t y + profileInner a (fun _ => v) - profileInner a ((θ * ϱ) • 1) := by
    simp only [missedMass, inner_comm (CenteredFamily.prod _ _)]
    rw [← prod_add_prod, prod_smul_one, inner_add_smul_one,
      (h.add t).inner_digitFamily_one ha, profileInner_smul_right, profileInner_one_right,
      ← Pi.add_def, profileInner_add_right compact]
    ring
  have mass : profileInner a ((θ * ϱ) • 1) ≤
      profileInner a (fun _ => v) + θ * (ε * profileInner a fun _ => ω) := by
    rw [← profileInner_smul_right, ← profileInner_smul_right, ← profileInner_add_right compact]
    refine profileInner_le_profileInner_of_le_on_support compact fun k j μ ne => ?_
    simpa [v, (near k j μ ne).1, mul_add, add_mul] using mul_le_mul_right (near k j μ ne).2 θ
  have rule : missedMass (ω + v) a φ t (y ∔ (θ * ϱ) • 1) (x ∔ (θ * ϱ) • 1) ≤
      missedMass ((θ + 1) • ω) a φ t (y ∔ (θ * ϱ) • 1) :=
    h.missedMass_le_of_records ha (hω.smul _) le_rfl le records
  linarith

omit hω

theorem missedMass_le_add (le : b ≤ a) : missedMass ω a φ t y ≤
    missedMass ω b φ t y + (profileInner a (fun _ => ω) - profileInner b fun _ => ω) := by
  grw [missedMass, missedMass, ← (h.add t).inner_digitFamily_mono ha le]
  exact le_of_eq (sub_add_sub_cancel' ..).symm

end HasIsometricDigits

end Seen

theorem HasIsometricDigits.leAlong_digitFamily (h : HasIsometricDigits X χ φ) {ω : DigitProfile}
    (hω : ω.IsSupportedIn χ) (le : ω ≤ 1) (adds : HasSmallCarry e φ ψ t) (y : CenteredFamily X Δ) :
    LeAlong ψ (digitFamily X (fun _ => ω) φ) y
      (2 * e + √(2 * missedMass ω (fun _ => ω) φ t y)) := by
  intro U D hP
  set x := digitFamily X (fun _ => ω) φ
  let z := X.digitPoint (fun _ => ω) (φ ∘ U + t ∘ D)
  have carry : dist (x (U + ψ ∘ D)) z ≤ 2 * (1 : ℝ≥0) * e :=
    adds.dist_digitFamily_le (fun _ => by simpa) hP
  set w := x U ∔ y D
  have full := (h.hasFullNorm hP.fst).of_isSupportedIn fun _ => hω
  set B := profileInner (fun _ : κ => ω) fun _ => ω
  have norm_x : ‖x U‖ ^ 2 = B := by rw [digitFamily_apply hP.fst, full.norm_sq_eq]
  have norm_z : ‖z‖ ^ 2 = B := (full.add_of_independent (hP.independent.comp φ t)).norm_sq_eq
  have obtuse : ⟪y D, z⟫ ≤ 0 := full.inner_digitPoint_add_nonpos (hP.independent.comp_left φ)
    (.comp_left .rfl t) (y.dependsOnVar hP.snd)
  have near := calc dist w (y D ∔ z) ^ 2
    _ ≤ dist w (y D) ^ 2 + ‖z‖ ^ 2 - 2 * (⟪z, w⟫ - ⟪z, y D⟫) := dist_coneAdd_sq_le ..
    _ ≤ 2 * (B - ⟪w, z⟫) := by
        rw [dist_coneAdd_self, inner_comm z, inner_comm z]
        linarith
    _ = 2 * missedMass ω (fun _ => ω) φ t y := by
        rw [missedMass, ← inner_apply _ _ (pair U D), prod_pair hP, digitFamily_apply hP]
        rfl
  grw [dist_triangle_right _ _ (z ∔ y D), dist_coneAdd_right_le, carry, coneAdd_comm z,
    Real.le_sqrt_of_sq_le near, NNReal.coe_one, mul_one]

end HeightUpperBound
