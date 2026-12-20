module

public import New.ModP.ParabolicBundle.HNFiltration.Perturbation
public import Lib.Polynomial.ProjectiveLine.PrimeFieldPoint
public import New.Zeta.FixedPrime.Central

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Filter Topology Module LatticeBox
  MeasureTheory OnePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  {A : FiltrationCone F} {Φ : SplittingHoms F R κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c a' c' : κ → DigitProfile} {m : ℕ}
  {V U : SampleSpace → R} {θ : DigitProfile} {t lo t' lo' τ : ℝ≥0}
  {Ω Ω' : LimitBundleFiltration A}

open SplittingHoms

local notation:max "ζ " a:max V:max => A.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

local notation "Ω̄" => IsDedekindDomain.HeightOneSpectrum.redBundleFiltration 𝔭 Ω
local notation "Ω̄'" => IsDedekindDomain.HeightOneSpectrum.redBundleFiltration 𝔭 Ω'

theorem primeFieldPoint_coe {p : ℕ} [Fact p.Prime] (w : ZMod p) :
    primeFieldPoint p w = (w.val : 𝔽̄_[p]) :=
  congrArg OnePoint.some (ZMod.natCast_val w).symm

namespace SplittingHoms.NarrowPencil

variable (g : Φ.NarrowPencil 𝔭 a c m V U θ t lo Ω) {j j' : ℕ} {u : 𝓞 F} {s : 𝔽̄_[𝔭.p]}

local notation "𝐳" W:max => red (ζ (fun _ => θ) W)
local notation "Fr" j:max => RationalMap.pow 𝔽̄_[𝔭.p] (𝔭.p ^ j)

section Central

variable {W : SampleSpace → R} {e e' : κ → DigitProfile} (h : IsPeriodSum 𝔭.p m θ)
  (hW : UniformMod (𝔭.p ^ m) W U) (he : ∀ k, (e k).IsSupportedIn θ)
include h hW he

theorem _root_.FiltrationCone.IsPeriodSum.inner_red_eq_profileMass :
    ⟪red (ζ a U ∔ ζ e W), 𝐳 W⟫ = profileMass e := by
  simpa [profileInner_eq_profileMass he] using
    (h.isCentral 1).inner_red_coneAdd hW (.zero _) dependsOnVar_digitPoint_comp he

theorem _root_.FiltrationCone.IsPeriodSum.splits_red (he' : ∀ k, (e' k).IsSupportedIn θ) :
    Splits (red (ζ a U ∔ ζ e W)) (red (ζ a' U ∔ ζ e' W)) (𝐳 W) := by
  obtain ⟨z', opposite, splits⟩ := (h.isCentral (X := A) (Φ := Φ) 1).exists_isOpposite hW
  rw [one_smul] at opposite splits
  have split {a e} (he : ∀ k, (e k).IsSupportedIn θ) :
      Splits (𝐳 W) (red z') (red (ζ a U ∔ ζ e W)) :=
    𝔭.splits_red opposite (splits dependsOnVar_digitPoint_comp he).1
  exact (split he).of_isOpposite opposite (split he')

end Central

include g

theorem norm_redJetCurve : ‖Ω̄‖ = profileNorm (Sum.elim a c) :=
  (𝔭.norm_redBundleFiltration _).trans g.norm_eq

variable {x : OnePoint (𝓞 F)} {W W' : SampleSpace → R} {ρ ρ' : κ → OnePoint (𝓞 F)}
  {b e : κ → DigitProfile}

variable (Φ 𝔭 m V U W ρ) in

structure IsLine : Prop where
  tangent (k o) : line (ρ k) (Φ.prod (V o, U o)) k = Φ (W o) k
  uniform : UniformMod (𝔭.p ^ m) W

theorem isLine_add_smul (r : R) : IsLine Φ 𝔭 m V U (V + r • U) (Φ r ·) :=
  ⟨by simp, (g.uniform.pair_add_smul r).fst⟩

theorem isLine_right : IsLine Φ 𝔭 m V U U fun _ => .infty := ⟨by simp, g.uniform.snd⟩

theorem profileInner_le_inner_jetCurve (h : IsLine Φ 𝔭 m V U W ρ)
    (he : ∀ k, (e k).IsSupportedIn θ) : profileInner c e ≤ ⟪Ω, const (ζ e W)⟫ := by
  classical
  refine g.le_inner fun v => ?_
  let Z := taylorCoordsAt v ∘ Φ.prod ∘ pair V U
  let ξ := A.digitPoint (Sum.elim a c) Z
  let T : (κ ⊕ κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F := .pi fun k =>
    (ρ k).elim (.proj (.inr k)) fun u => .proj (.inl k) + (u - v) • .proj (.inr k)
  have image : T ∘ Z = Φ ∘ W := by
    ext o k : 2
    rw [comp_apply (f := Φ), ← h.tangent k o]
    cases eq : ρ k <;> simp [T, Z, eq, sub_mul]
  have graded : DependsOnHeavier T c (Sum.elim a c) := fun k => by
    cases eq : ρ k <;> simp +contextual [T, eq, Pi.single_apply, g.le _]
  have absorbs : A.AbsorbsTranslation c (Φ ∘ W) (A.reduce ξ) :=
    image ▸ (g.full v).absorbsTranslation.comp T graded
  have full : A.HasFullNorm e (Φ ∘ W) := g.isPeriodSum.hasFullNorm he h.uniform
  have bound : profileInner e c ≤ ⟪ζ e W, ξ⟫ := full.profileInner_le_inner_digitPoint absorbs
  rwa [profileInner_comm, inner_comm]

section Tangent

local notation "con" y:max => localParabolicDegree (OnePoint.map 𝔭.toResidue x) y Ω̄

variable (h : IsLine Φ 𝔭 m V U W ρ)
include h

theorem add_le_localParabolicDegree (he : ∀ k, (e k).IsSupportedIn θ)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → b k i μ ≠ 0 → ρ k = x ∧ b k i μ ≤ e k i μ ∧ b k i μ ≤ μ)
    (y : A) : profileInner c e + g.gapIntegral b + ⟪Ω, const y⟫ ≤ con (red (ζ e W ∔ y)) := by
  let S := {k | ρ k = x}
  let f := S.indicator e
  let d := Sᶜ.indicator e
  have split : f + d = e := Set.indicator_self_add_compl ..
  have on_f (k) : (f k).IsSupportedIn θ := (he k).of_le (by simp [← split])
  have on_d (k) : (d k).IsSupportedIn θ := (he k).of_le (by simp [← split])
  have full : A.HasFullNorm f (Φ ∘ W) := g.isPeriodSum.hasFullNorm on_f h.uniform
  have absorbs : A.AbsorbsTranslation f (line x ∘ Φ.prod ∘ pair V U) (A.reduce (ζ f W)) :=
    full.absorbsTranslation.of_forall_eq fun k ne =>
      have mem : ρ k = x := Set.mem_of_indicator_ne_zero (s := S) (f := e) ne
      ⟨k, rfl, funext (mem ▸ h.tangent k)⟩
  have le (k i μ) (ne : a k i μ ≠ c k i μ) : b k i μ ≤ f k i μ ∧ b k i μ ≤ μ := by
    by_cases zero : b k i μ = 0
    · simp [zero, (g.pos_of_ne ne).le]
    · obtain ⟨mem : k ∈ S, le⟩ := gap k i μ ne zero
      simpa [f, mem] using le
  have test : IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) (Φ.prod ∘ pair V U) x
      (profileInner c f + g.gapIntegral b) (ζ f W) :=
    g.isCondition_of_absorbsTranslation full.isCompactlySupported absorbs le (by simp)
  let con₀ (z) := localParabolicDegree (x.map (algebraMap _ F)) z Ω
  have good := g.degree_le_degree_redBundleFiltration
  calc _ = profileInner c f + g.gapIntegral b + profileInner c d + ⟪Ω, const y⟫ := by
        rw [← split, profileInner_add_right g.compact_right, add_right_comm _ (profileInner c d)]
    _ ≤ con₀ (ζ f W) + ⟪Ω, const (ζ d W)⟫ + ⟪Ω, const y⟫ := by
        grw [g.le_of_le_degree_red good test, g.profileInner_le_inner_jetCurve h on_d]
    _ ≤ con₀ (ζ f W ∔ ζ d W ∔ y) := by
        grw [localParabolicDegree_add_inner_le, localParabolicDegree_add_inner_le]
    _ = con₀ (ζ e W ∔ y) := by rw [← g.isPeriodSum.digitPoint_add on_f on_d h.uniform, split]
    _ ≤ _ := g.localParabolicDegree_le_red good

theorem mul_add_le_localParabolicDegree
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → b k i μ ≠ 0 → ρ k = x ∧ b k i μ ≤ τ ∧ b k i μ ≤ μ) :
    τ * profileMass c + g.gapIntegral b ≤ con (τ • 𝐳 W) := by
  let e := τ • fun _ : κ => θ
  calc _ = profileInner c e + g.gapIntegral b + ⟪Ω, const 0⟫ := by
        rw [profileInner_smul_right, profileInner_eq_profileMass g.isSupportedIn_right]
        simp [LimitBundleFiltration.const_zero]
    _ ≤ con (red (ζ e W ∔ 0)) :=
        g.add_le_localParabolicDegree h (g.isPeriodSum.isSupportedIn_of_le le_rfl) (y := 0)
          fun k i μ ne => by simpa [e, g.isSupportedIn k (g.ne_zero ne)] using gap k i μ ne
    _ = _ := by rw [coneAdd_zero, digitPoint_smul, 𝔭.red_smul]

variable (gap : ∀ k i μ, a k i μ ≠ c k i μ → ρ k = x)
  (h' : IsLine Φ 𝔭 m V U W' ρ') (hW : UniformMod (𝔭.p ^ m) W W')
include gap h' hW

theorem exists_mul_add_mul_le_localParabolicDegree (lt : τ < lo) : ∃ ε : ℝ≥0, 0 < ε ∧
    ⟪red (ζ a W ∔ ζ c W'), τ • 𝐳 W⟫ + ε * ‖Ω̄‖ ^ 2 ≤
      con (ε • red (ζ a W ∔ ζ c W') ∔ τ • 𝐳 W) := by
  obtain ⟨M, le⟩ := exists_le_smul_one a
  obtain ⟨ε, pos, room : M * ε < lo - τ⟩ := exists_pos_mul_lt (tsub_pos_of_lt lt) M
  refine ⟨ε, pos, ?_⟩
  let e := ε • a + τ • fun _ => θ
  have scaled (k) : ((ε • a) k).IsSupportedIn θ := (g.isSupportedIn k).smul ε
  have under (k) : (e k).IsSupportedIn θ :=
    (scaled k).add (g.isPeriodSum.isSupportedIn_of_le le_rfl k)
  have low (k i μ) (ne : a k i μ ≠ c k i μ) : e k i μ ≤ μ :=
    calc (e k i μ : ℝ) = a k i μ * ε + τ := by
          simp [e, g.isSupportedIn k (g.ne_zero ne), mul_comm]
      _ ≤ M * ε + τ := by
          gcongr
          simpa using le k i μ
      _ ≤ lo := mod_cast add_le_of_le_tsub_right_of_le lt.le room.le
      _ ≤ μ := (g.gap ne).1
  have second : profileInner c (ε • c) ≤ ⟪Ω, const (ζ (ε • c) W')⟫ :=
    g.profileInner_le_inner_jetCurve h' fun k => (g.isSupportedIn_right k).smul ε
  set y := red (ζ a W ∔ ζ c W')
  have mass : ⟪y, 𝐳 W⟫ = profileMass a := by
    simp only [y, coneAdd_comm (ζ a W)]
    exact g.isPeriodSum.inner_red_eq_profileMass hW g.isSupportedIn
  have value : ⟪y, τ • 𝐳 W⟫ + ε * ‖Ω̄‖ ^ 2 = profileInner a e + profileInner c (ε • c) := by
    rw [CatZeroCone.inner_smul_right, mass, g.norm_redJetCurve]
    simp only [e, profileInner_add_right g.compact, profileInner_smul_right,
      profileInner_eq_profileMass g.isSupportedIn, profileNorm_sq]
    simp [mul_add, add_left_comm, add_assoc]
  have point : red (ζ e W ∔ ζ (ε • c) W') = ε • y ∔ τ • 𝐳 W :=
    calc _ = red (ζ (ε • c) W' ∔ ζ (ε • a) W) ∔ red (ζ (τ • fun _ => θ) W) := by
          rw [coneAdd_comm, (g.isPeriodSum.isCentral τ).red_coneAdd_add hW
            dependsOnVar_digitPoint_comp scaled]
      _ = _ := by simp only [y, digitPoint_smul, ← smul_coneAdd, 𝔭.red_smul, coneAdd_comm (ζ c W')]
  rw [value, ← point]
  calc profileInner a e + profileInner c (ε • c)
    _ = profileInner c e + g.gapIntegral e + profileInner c (ε • c) := by
        simp [IsPencilProfile.gapIntegral]
    _ ≤ profileInner c e + g.gapIntegral e + ⟪Ω, const (ζ (ε • c) W')⟫ := by grw [second]
    _ ≤ con (red (ζ e W ∔ ζ (ε • c) W')) :=
        g.add_le_localParabolicDegree h under
          (gap := fun k i μ ne _ => ⟨gap k i μ ne, le_rfl, low k i μ ne⟩) _

theorem fibre_redJetCurve :
    Ω̄.fibre (x.map 𝔭.toResidue) = red (ζ a W ∔ ζ c W') := by
  set y := red (ζ a W ∔ ζ c W')
  set f := Ω̄.fibre (x.map 𝔭.toResidue)
  have short : ‖y‖ ≤ ‖Ω̄‖ := by
    have full : A.HasFullNorm (Sum.elim a c) (Φ.prod ∘ pair W W') :=
      g.isPeriodSum.hasFullNorm
        (Sum.rec g.isSupportedIn g.isSupportedIn_right) (h'.uniform.prodMk hW .rfl).swap
    rw [g.norm_redJetCurve, 𝔭.norm_red, ← full.digitPoint_prod]
    exact A.norm_digitPoint_le g.isCompactlySupported
  obtain ⟨ε, pos, gain⟩ := g.exists_mul_add_mul_le_localParabolicDegree h gap h' hW g.lt.pos
  have seen : ε * ‖Ω̄‖ ^ 2 ≤ ε * ⟪f, y⟫ := by
    simpa [CatZeroCone.inner_smul_right] using gain.trans (localParabolicDegree_le_inner_fibre ..)
  exact eq_of_norm_le_of_sq_le_inner (Ω̄.norm_fibre_le _) short (le_of_mul_le_mul_left seen pos)

theorem hasFullContactBeside (lt : τ < lo) :
    Ω̄.HasFullContactBeside (x.map 𝔭.toResidue) (τ • 𝐳 W) := by
  obtain ⟨ε, pos, gain⟩ := g.exists_mul_add_mul_le_localParabolicDegree h gap h' hW lt
  exact ⟨ε, pos, by rwa [g.fibre_redJetCurve h gap h' hW]⟩

end Tangent

open scoped Classical

local notation "𝐋" v:max => OnePoint.elim v U fun w : ZMod 𝔭.p => V + (ZMod.val w : R) • U
local notation "π" => coordMod Φ.basis (𝔭.p ^ m)
local notation "𝐨" => oppositeInfo A (pair (π ∘ U) (π ∘ V))
local notation "ν" => primeFieldPoint 𝔭.p
local notation "𝐰" => update (fun v : OnePoint (ZMod 𝔭.p) => 𝐳 (𝐋 v))
  (OnePoint.some 0) ((𝔭.p : ℝ≥0) • (𝐳 V ∔ red 𝐨))

theorem isLine_elim (v) : IsLine Φ 𝔭 m V U (𝐋 v) fun _ => v.map fun w => (w.val : 𝓞 F) :=
  v.rec g.isLine_right fun w => by simpa [-ZMod.natCast_val] using g.isLine_add_smul (w.val : R)

omit g in

theorem exists_pair_eq_equiv_comp {v} (ne : v ≠ .some 0) :
    ∃ f : _ ≃ _, pair (π ∘ 𝐋 v) (π ∘ V) = f ∘ pair (π ∘ U) (π ∘ V) := by
  induction v using OnePoint.rec with
  | infty => exact ⟨.refl _, rfl⟩
  | coe w =>
  have coprime : w.val.Coprime 𝔭.p :=
    (Nat.coprime_of_lt_prime (by simpa using ne) w.val_lt 𝔭.prime_p).symm
  let unit := ZMod.unitOfCoprime _ (coprime.pow_right m)
  have residue (o) : π (V o + (w.val : R) • U o) = π (V o) + unit • π (U o) := by
    rw [Nat.cast_smul_eq_nsmul, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (𝔭.p ^ m))]
    rfl
  exact ⟨.prodCongrLeft fun y => (MulAction.toPerm unit).trans (.addLeft y),
    funext fun o => Prod.ext (residue o) rfl⟩

private theorem isOpposite_line_red (v : OnePoint (ZMod 𝔭.p)) (ne : v ≠ .some 0) :
    IsOpposite (𝐳 (𝐋 v)) (𝐳 V ∔ red 𝐨) := by
  obtain ⟨f, eq⟩ := exists_pair_eq_equiv_comp (Φ := Φ) (m := m) (V := V) (U := U) ne
  have joint : Uniform (pair (π ∘ 𝐋 v) (π ∘ V)) :=
    eq ▸ g.uniform.swap.uniform_pair.comp_equiv f
  have same : 𝐨 = oppositeInfo A (pair (π ∘ 𝐋 v) (π ∘ V)) := by
    simp only [eq, oppositeInfo, Setoid.ext_iff, Setoid.ker_def, comp_apply, f.apply_eq_iff_eq]
  have left : 𝐳 (𝐋 v) = red (info A (π ∘ 𝐋 v)) :=
    g.isPeriodSum.red_digitPoint (g.isLine_elim v).uniform
  have right : 𝐳 V ∔ red 𝐨 = red (info A (π ∘ V) ∔ 𝐨) := by
    rw [g.isPeriodSum.red_digitPoint g.uniform.fst, same, 𝔭.red_info_coneAdd joint]
  rw [left, right, same]
  exact 𝔭.isOpposite_red_info joint

private theorem balanced_line (v : OnePoint (ZMod 𝔭.p)) (ne : v ≠ .some 0) :
    τ • 𝐰 (.some 0) ∔ (𝔭.p : ℝ≥0) • τ • 𝐰 v = 0 := by
  calc _ = (𝔭.p * τ : ℝ≥0) • (𝐳 V ∔ red 𝐨 ∔ 𝐳 (𝐋 v)) := by
        rw [update_self, update_of_ne ne, smul_smul, smul_smul, mul_comm, ← smul_coneAdd]
    _ = 0 := by rw [(g.isOpposite_line_red v ne).symm, smul_zero]

theorem hnFiltration_eq_zero : hnFiltration ν (τ • 𝐰 ·) = 0 := by
  let Others := {v : OnePoint (ZMod 𝔭.p) // v ≠ .some 0}
  have : Nonempty Others := ⟨.infty, nofun⟩
  have card : Fintype.card Others = 𝔭.p := by simp [Others, OnePoint.card_eq]
  let e : Option Others ≃ OnePoint (ZMod 𝔭.p) :=
    Equiv.optionSubtypeNe (OnePoint.some (0 : ZMod 𝔭.p))
  let z (v : OnePoint (ZMod 𝔭.p)) := τ • 𝐰 v
  have cancel (v : Others) :
      z (e Option.none) ∔ (Fintype.card Others : ℝ≥0) • z (e (Option.some v)) = 0 := by
    change τ • 𝐰 (.some 0) ∔ (Fintype.card Others : ℝ≥0) • τ • 𝐰 v.1 = 0
    rw [card]
    exact g.balanced_line v.1 v.2
  have hz : ∀ v ∉ Set.range e.toEmbedding, z v = 0 := by simp
  calc hnFiltration ν z = hnFiltration (e.toEmbedding.trans ν) (z ∘ e) :=
        (hnFiltration_comp_of_eq_zero ν z e.toEmbedding hz).symm
    _ = const 0 := hnFiltration_eq_const_of_balanced (e.toEmbedding.trans ν) (z := z ∘ e) cancel
    _ = 0 := const_zero

theorem parabolicDegree_nonneg : 0 ≤ parabolicDegree ν (t • 𝐰 ·) Ω̄ := by
  let con (v y) := localParabolicDegree (ν v) y Ω̄
  have spoke (v) (ne : v ≠ .some 0) : t * profileMass a ≤ con v (t • 𝐰 v) := by
    let x := v.map fun w => (w.val : 𝓞 F)
    have node : ν v = x.map 𝔭.toResidue := by
      cases v with
      | infty => rfl
      | coe w => simp [x, primeFieldPoint_coe, -ZMod.natCast_val]
    have below {k i μ} (ne : a k i μ ≠ c k i μ) : t ≤ μ := (g.gap ne).1.trans' g.lt.le
    calc t * profileMass a = t * profileMass c + g.gapIntegral (t • 1) := by
          simp [g.gapIntegral_one, NNReal.smul_def, mul_sub]
      _ ≤ localParabolicDegree (x.map 𝔭.toResidue) (t • 𝐳 (𝐋 v)) Ω̄ :=
          g.mul_add_le_localParabolicDegree (g.isLine_elim v) fun k i μ ne _ =>
            ⟨rfl, by simp [below ne]⟩
      _ = _ := by rw [update_of_ne ne, ← node]
  let T : ℝ≥0 := 𝔭.p * t
  have gain : T * profileMass c + Ω̄.degree ≤ con (.some 0) (T • 𝐳 V) := by
    grw [(g.degreeLE_red _).degree_le]
    simpa [con, T, primeFieldPoint_coe] using g.add_le_localParabolicDegree_zero
  have cost : -(profileMass a + profileMass c) ≤ ⟪Ω̄, const (red 𝐨)⟫ :=
    g.neg_le_inner_redJetCurve _
  have hub : Ω̄.degree - T * profileMass a ≤ con (.some 0) (t • 𝐰 (.some 0)) :=
    calc _ = T * profileMass c + Ω̄.degree + T * -(profileMass a + profileMass c) := by ring
      _ ≤ con (.some 0) (T • 𝐳 V) + ⟪Ω̄, const (T • red 𝐨)⟫ := by
          grw [gain, cost, const_smul, CatZeroCone.inner_smul_right]
      _ ≤ con (.some 0) (T • 𝐳 V ∔ T • red 𝐨) := localParabolicDegree_add_inner_le ..
      _ = _ := by rw [update_self, smul_smul, mul_comm, smul_coneAdd]
  have spokes : T * profileMass a ≤ ∑ v ∈ {.some 0}ᶜ, con v (t • 𝐰 v) := by
    grw [← Finset.card_nsmul_le_sum _ _ _ fun v mem => spoke v (by simpa using mem)]
    simp [T, Finset.card_compl, OnePoint.card_eq, mul_assoc]
  rw [parabolicDegree, Fintype.sum_eq_add_sum_compl (.some 0)]
  linarith [hub, spokes]

theorem parabolicDegree_pullback_nonneg :
    0 ≤ parabolicDegree ν ((𝔭.p ^ j * t) • 𝐰 ·) (Ω̄.pullback (Fr j)) := by
  let q : ℝ≥0 := 𝔭.p ^ j
  calc (0 : ℝ) ≤ q * parabolicDegree ν (t • 𝐰 ·) Ω̄ :=
        mul_nonneg q.2 g.parabolicDegree_nonneg
    _ ≤ parabolicDegree ν (q • t • 𝐰 ·) (Ω̄.pullback (Fr j)) :=
        g.hasFiniteDegree_red.mul_parabolicDegree_le_pullback_pow (map_pow_primeFieldPoint j)
    _ = _ := by simp only [q, mul_smul]

section Infinity

variable (h : IsLine Φ 𝔭 m V U W ρ) (hU : UniformMod (𝔭.p ^ m) U W)
include h hU

theorem fibre_pullback_infty : (Ω̄.pullback (Fr j)).fibre .infty = red (ζ a U ∔ ζ c W) := by
  simpa [fibre_pullback, RationalMap.pow_apply] using
    g.fibre_redJetCurve (x := .infty) g.isLine_right (by simp) h hU

theorem hasFullContactBeside_pullback :
    (Ω̄.pullback (Fr j)).HasFullContactBeside (ν .infty) ((𝔭.p ^ j * t) • 𝐰 .infty) := by
  have full : Ω̄.HasFullContactBeside (ν .infty) (t • 𝐳 U) :=
    g.hasFullContactBeside (x := .infty) g.isLine_right (by simp) h hU g.lt
  simpa [mul_smul] using full.pullback_pow (s' := ν .infty) rfl

omit g in

theorem inner_red_coneAdd_le_inner_pullback (g : Φ.NarrowPencil 𝔭 a c m V U θ (𝔭.p ^ j * t) lo Ω)
    (g' : Φ.NarrowPencil 𝔭 a' c' m V U θ (𝔭.p ^ j' * t) lo' Ω') :
    ⟪red (ζ a U ∔ ζ c W), red (ζ a' U ∔ ζ c' W)⟫ ≤
      ⟪Ω̄.pullback (Fr j'), Ω̄'.pullback (Fr j)⟫ := by
  set η := Ω̄.pullback (Fr j')
  set η' := Ω̄'.pullback (Fr j)
  let T : ℝ≥0 := 𝔭.p ^ j' * (𝔭.p ^ j * t)
  have eq : T = 𝔭.p ^ j * (𝔭.p ^ j' * t) := mul_left_comm ..
  have full : η.HasFullContactBeside (ν .infty) (T • 𝐰 .infty) :=
    g.hasFullContactBeside_pullback h hU
  have full' : η'.HasFullContactBeside (ν .infty) (T • 𝐰 .infty) :=
    eq ▸ g'.hasFullContactBeside_pullback h hU
  have tight : 0 ≤ parabolicDegree ν (T • 𝐰 ·) η := g.parabolicDegree_pullback_nonneg
  have tight' : 0 ≤ parabolicDegree ν (T • 𝐰 ·) η' := eq ▸ g'.parabolicDegree_pullback_nonneg
  calc _ = ⟪η.fibre .infty, η'.fibre .infty⟫ := by
        rw [g.fibre_pullback_infty h hU, g'.fibre_pullback_infty h hU]
    _ ≤ ⟪η, η'⟫ :=
        full.inner_fibre_le_inner (z := (T • 𝐰 ·)) full' g.hnFiltration_eq_zero
          (g.hasFiniteDegree_red.pullback _) (g'.hasFiniteDegree_red.pullback _) tight tight'

end Infinity

variable {ρ : κ → 𝓞 F} (h : IsLine Φ 𝔭 m V U W (ρ ·))
include h

theorem sum_mul_le_parabolicDegree {τ : Set.range ρ → ℝ≥0} {ϱ : _ ↪ OnePoint _}
    (residue : ∀ v, ϱ v = 𝔭.toResidue v.1)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → μ ≤ τ (Set.rangeFactorization _ k)) :
    (∑ v, τ v) * profileMass c ≤ parabolicDegree ϱ (τ · • 𝐳 W) Ω̄ := by
  set f := Set.rangeFactorization ρ
  let μ' := DigitProfile.onAllDigits (.ramp (𝔭.p * t))
  let b (v k) := if f k = v then μ' else 0
  have total : ∑ v, b v = fun _ => μ' := funext (by simp [b])
  have gains (v) : τ v * profileMass c + g.gapIntegral (b v) ≤
      localParabolicDegree (ϱ v) (τ v • 𝐳 W) Ω̄ := by
    rw [residue]
    refine g.mul_add_le_localParabolicDegree (x := v.1) h fun k i μ ne ne' => ?_
    obtain rfl : f k = v := by_contra fun off => ne' (by simp [b, off])
    have tangent : OnePoint.some (ρ k) = (f k).1 := rfl
    have le : b (f k) k i μ ≤ μ := by simp [b, μ', Profile.ramp, (g.pos_of_ne ne).le]
    exact ⟨tangent, mod_cast le.trans (gap k i μ ne), le⟩
  calc _ = ∑ v, (τ v * profileMass c + g.gapIntegral (b v)) - g.gapWeight (𝔭.p * t) := by
        rw [Finset.sum_add_distrib, ← map_sum, total, add_sub_cancel_right]
        simp [Finset.sum_mul]
    _ ≤ ∑ v, localParabolicDegree (ϱ v) (τ v • 𝐳 W) Ω̄ - Ω̄.degree := by
        grw [gains, (g.degreeLE_red _).degree_le, g.degree_le_gapWeight]

theorem exists_sum_mul_le_parabolicDegree_pullback
    (apart : Set.InjOn 𝔭.toResidue (Set.range ρ)) {k₀}
    (root : s ^ 𝔭.p ^ j = 𝔭.toResidue (ρ k₀))
    (below : ∀ k i μ, a k i μ ≠ c k i μ → ρ k = ρ k₀ → μ ≤ τ) :
    ∃ (ϱ : Set.range ρ ↪ OnePoint _) (T : _ → ℝ≥0) (v₀ : _),
      ϱ v₀ = s ∧ T v₀ = 𝔭.p ^ j * τ ∧ (∑ v, T v) * profileMass c ≤
        parabolicDegree ϱ (T · • 𝐳 W) (Ω̄.pullback (Fr j)) := by
  let f := Set.rangeFactorization ρ
  let T (v) := if v = f k₀ then τ else 𝔭.p * t
  have heavy (k i μ) (ne : a k i μ ≠ c k i μ) : μ ≤ T (f k) := by
    by_cases same : f k = f k₀
    · simpa [T, same] using below k i μ ne congr($same)
    · simpa [T, same] using (g.gap ne).2
  let residue : Set.range ρ ↪ OnePoint _ :=
    ⟨fun v => .some (𝔭.toResidue v), OnePoint.coe_injective.comp apart.injective⟩
  let q : ℝ≥0 := 𝔭.p ^ j
  let frob := iterateFrobeniusEquiv 𝔽̄_[𝔭.p] 𝔭.p j
  let ϱ : _ ↪ OnePoint _ := residue.trans frob.symm.toEmbedding.optionMap
  have roots (v) : (ϱ v).map (· ^ 𝔭.p ^ j) = residue v :=
    congrArg OnePoint.some (frob.apply_symm_apply _)
  have point : ϱ (f k₀) = s := congrArg OnePoint.some (frob.symm_apply_eq.2 root.symm)
  refine ⟨ϱ, (q * T ·), f k₀, point, by simp [T, q], ?_⟩
  calc _ = q * ((∑ v, T v) * profileMass c) := by simp [← Finset.mul_sum, mul_assoc]
    _ ≤ q * parabolicDegree residue (T · • 𝐳 W) Ω̄ := by
        grw [g.sum_mul_le_parabolicDegree h (ϱ := residue) (fun _ => rfl) heavy]
    _ ≤ parabolicDegree ϱ (q • T · • 𝐳 W) (Ω̄.pullback (Fr j)) :=
        g.hasFiniteDegree_red.mul_parabolicDegree_le_pullback_pow roots
    _ = _ := by simp only [mul_smul]

theorem inner_pullback_le_inner_red_coneAdd (g' : Φ.NarrowPencil 𝔭 a' c' m V U θ t' lo' Ω')
    (hU : UniformMod (𝔭.p ^ m) U W) (hW : UniformMod (𝔭.p ^ m) W U)
    (apart : Set.InjOn 𝔭.toResidue (Set.range ρ)) {k₀}
    (root : s ^ 𝔭.p ^ j = 𝔭.toResidue (ρ k₀)) (root' : s ^ 𝔭.p ^ j' = 𝔭.toResidue u)
    (below : ∀ k i μ, a k i μ ≠ c k i μ → ρ k = ρ k₀ → μ ≤ 𝔭.p ^ j' * τ)
    (gap : ∀ k i μ, a' k i μ ≠ c' k i μ → ρ k = u) (above : 𝔭.p ^ j * τ < lo') :
    ⟪Ω̄.pullback (Fr j), Ω̄'.pullback (Fr j')⟫ ≤
      ⟪red (ζ a U ∔ ζ c W), red (ζ a' W ∔ ζ c' U)⟫ := by
  set η := Ω̄.pullback (Fr j)
  set η' := Ω̄'.pullback (Fr j')
  obtain ⟨ϱ, T, v, point : ϱ v = s, weight : T v = 𝔭.p ^ j * (𝔭.p ^ j' * τ),
      tight : (∑ v, T v) * profileMass c ≤ parabolicDegree ϱ (T · • 𝐳 W) η⟩ :=
    g.exists_sum_mul_le_parabolicDegree_pullback h (τ := 𝔭.p ^ j' * τ) apart root below
  have tangent (k i μ) (ne : a' k i μ ≠ c' k i μ) : OnePoint.some (ρ k) = u :=
    congrArg _ (gap k i μ ne)
  have node : (ϱ v).map (· ^ 𝔭.p ^ j') = (OnePoint.some u).map 𝔭.toResidue :=
    point ▸ congrArg OnePoint.some root'
  have full : η'.HasFullContactBeside (ϱ v) (T v • 𝐳 W) := by
    rw [weight, mul_left_comm, mul_smul]
    exact (g'.hasFullContactBeside h tangent g.isLine_right hW above).pullback_pow node
  have value : η.fibre .infty = red (ζ a U ∔ ζ c W) := g.fibre_pullback_infty h hU
  have value' : η'.fibre (ϱ v) = red (ζ c' U ∔ ζ a' W) := by
    rw [fibre_pullback, RationalMap.pow_apply, node,
      g'.fibre_redJetCurve h tangent g.isLine_right hW, coneAdd_comm]
  have mass : ⟪η.fibre .infty, 𝐳 W⟫ = profileMass c :=
    value ▸ g.isPeriodSum.inner_red_eq_profileMass hW g.isSupportedIn_right
  have splits : Splits (η'.fibre (ϱ v)) (𝐳 W) (η.fibre .infty) := by
    rw [value, value']
    exact (g.isPeriodSum.splits_red hW g.isSupportedIn_right g'.isSupportedIn).rotate
  rw [← mass] at tight
  calc ⟪η, η'⟫ ≤ ⟪η.fibre .infty, η'.fibre (ϱ v)⟫ :=
        full.inner_le_inner_fibre (g.hasFiniteDegree_red.pullback _) tight splits
    _ = _ := by rw [value, value', coneAdd_comm (ζ c' U)]

end SplittingHoms.NarrowPencil

theorem IsPeriodSum.tendsto_red_coneAdd_cutBelow (fills : IsPeriodSum 𝔭.p m θ) {y : A}
    (full : ∀ k, (a k).IsSupportedIn θ) (hV : UniformMod (𝔭.p ^ m) V U) (le : c ≤ a)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → t < μ) :
    Tendsto (fun lo => red (ζ (cutBelow a c lo) V ∔ y)) (𝓝[>] t) (𝓝 (red (ζ a V ∔ y))) :=
  ((by fun_prop : Continuous fun x => red (x ∔ y)).tendsto _).comp
    ((fills.hasFullNorm full hV).tendsto_digitPoint_cutBelow le gap)

theorem SplittingHoms.IsFrobenius.inner_red_coneAdd_le_swap {φ} (hφ : Φ.IsFrobenius 𝔭 φ)
    (fills : IsPeriodSum 𝔭.p m θ) (under : ∀ k, (a k).IsSupportedIn θ)
    (under' : ∀ k, (a' k).IsSupportedIn θ)
    (hV : UniformMod (𝔭.p ^ m) V U) (hU : UniformMod (𝔭.p ^ m) U V) {j j' : ℕ}
    (interlaced : ∀ k, (a k).Interlaced (c k)) (interlaced' : ∀ k, (a' k).Interlaced (c' k))
    {k₀ : κ} {β : ℝ} (below : ∀ k i μ, a k i μ ≠ c k i μ →
      μ ∈ period 𝔭.p t j ∧ ((φ ^ j) k = k₀ → μ / 𝔭.p ^ j ≤ β))
    (above : ∀ k i μ, a' k i μ ≠ c' k i μ →
      μ ∈ period 𝔭.p t j' ∧ (φ ^ j') k = k₀ ∧ β < μ / 𝔭.p ^ j') :
    ⟪red (ζ a V ∔ ζ c U), red (ζ a' V ∔ ζ c' U)⟫ ≤
      ⟪red (ζ a V ∔ ζ c U), red (ζ a' U ∔ ζ c' V)⟫ := by
  obtain ⟨k₁, rfl⟩ := (φ ^ (j + j')).surjective k₀
  obtain ⟨r, apart, alone⟩ := hφ.exists_injOn ((φ ^ j') k₁)
  let τ := max t β.toNNReal
  have low (k i μ) (ne : a k i μ ≠ c k i μ) (same : Φ r k = Φ r ((φ ^ j') k₁)) :
      μ ≤ 𝔭.p ^ j * τ := by
    have le := (below k i μ ne).2 (by simp [alone k same, pow_add])
    exact (div_le_iff₀' (cast_prime_pow_pos 𝔭.p j)).1 (by simp [τ, le])
  have high (k i μ) (ne : a' k i μ ≠ c' k i μ) : k = (φ ^ j) k₁ ∧ 𝔭.p ^ j' * τ < μ := by
    obtain ⟨mem, sheet, lt⟩ := above k i μ ne
    have pos := cast_prime_pow_pos 𝔭.p j'
    have start := (lt_div_iff₀' pos).2 mem.1
    exact ⟨by simpa [add_comm j, pow_add] using sheet,
      (lt_div_iff₀' pos).1 (by simp [τ, start, lt, t.2.trans_lt start])⟩
  have root (n : ℕ) :
      𝔭.toResidue (Φ r k₁) ^ 𝔭.p ^ n = 𝔭.toResidue (Φ r ((φ ^ n) k₁)) :=
    (hφ.toResidue_hom_pow n k₁ r).symm
  obtain ⟨X, rfl⟩ : ∃ X, U = X + r • V := ⟨_, (sub_add_cancel U _).symm⟩
  have uniform : UniformMod (𝔭.p ^ m) (pair X V) := by
    simpa using (hU.prodMk hV .rfl).pair_add_smul (-r)
  set U := X + r • V
  let x (lo) := red (ζ (cutBelow a c lo) V ∔ ζ c U)
  let x' (lo') (T W) := red (ζ (cutBelow a' c' lo') T ∔ ζ c' W)
  have cuts {lo lo'} (lt : 𝔭.p ^ j * t < lo) (lt' : 𝔭.p ^ j' * τ < lo') :
      ⟪x lo, x' lo' V U⟫ ≤ ⟪x lo, x' lo' U V⟫ := by
    obtain ⟨Ω, g⟩ : ∃ Ω, Φ.NarrowPencil 𝔭 (cutBelow a c lo) c m X V θ (𝔭.p ^ j * t) lo Ω :=
      fills.exists_narrowPencil A under uniform interlaced (fun k i μ ne => (below k i μ ne).1.2) lt
    obtain ⟨Ω', g'⟩ :
        ∃ Ω', Φ.NarrowPencil 𝔭 (cutBelow a' c' lo') c' m X V θ (𝔭.p ^ j' * t) lo' Ω' :=
      fills.exists_narrowPencil A under' uniform interlaced' (fun k i μ ne => (above k i μ ne).1.2)
        ((mul_le_mul_right (le_max_left t _) _).trans_lt lt')
    calc ⟪x lo, x' lo' V U⟫
      _ ≤ ⟪(𝔭.redBundleFiltration Ω).pullback (.pow _ (𝔭.p ^ j')),
        (𝔭.redBundleFiltration Ω').pullback (.pow _ (𝔭.p ^ j))⟫ :=
          g.inner_red_coneAdd_le_inner_pullback (g.isLine_add_smul r) hV g'
      _ ≤ ⟪x lo, x' lo' U V⟫ :=
          g.inner_pullback_le_inner_red_coneAdd (g.isLine_add_smul r) g' hV hU apart
            (root j') (root j) (above := lt')
            (gap := fun k i μ ne => by rw [(high k i μ (lt_and_ne_of_cutBelow_ne ne).2).1])
            (below := fun k i μ ne => low k i μ (lt_and_ne_of_cutBelow_ne ne).2)
  have limit : Tendsto x (𝓝[>] (𝔭.p ^ j * t)) (𝓝 (red (ζ a V ∔ ζ c U))) :=
    fills.tendsto_red_coneAdd_cutBelow under hV (fun k => (interlaced k).le)
      fun k i μ ne => (below k i μ ne).1.1
  have limit' {T W} (hT : UniformMod (𝔭.p ^ m) T W) :
      Tendsto (x' · T W) (𝓝[>] (𝔭.p ^ j' * τ)) (𝓝 (red (ζ a' T ∔ ζ c' W))) :=
    fills.tendsto_red_coneAdd_cutBelow under' hT (fun k => (interlaced' k).le)
      fun k i μ ne => (high k i μ ne).2
  refine le_of_tendsto_of_tendsto
    ((limit.comp tendsto_fst).coneInner ((limit' hV).comp tendsto_snd))
    ((limit.comp tendsto_fst).coneInner ((limit' hU).comp tendsto_snd)) ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with ⟨lo, lo'⟩ ⟨lt, lt'⟩
  exact cuts lt lt'

end FiltrationCone
