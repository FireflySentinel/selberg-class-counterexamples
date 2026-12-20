module

public import Lib.Growth.Magnitudes
public import New.Lift.Pencil.CheapestLifts
public import New.Lift.Pencil.Pairs
public import New.Lift.Residue.Supermodular

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology House

noncomputable section

namespace FiltrationCone

variable {F R κ δ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  [Fintype δ] {A : FiltrationCone F}
  {ω : Module.Basis δ ℤ R} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a : κ → DigitProfile} {lo : ℝ≥0} {𝔮 : Ideal R} {r : ℕ} {ϖ : R}

local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

theorem norm_info_sq_eq_profileInner (A : FiltrationCone F) {p : ℕ}
    {e : κ → ℕ} (h : ∀ k, IsPeriodSum p (e k) (a k)) {Γ : Type}
    {E : SampleSpace → Γ} (uniform : Uniform E) (card : Nat.card Γ = ∏ k, p ^ e k) :
    ‖info A E‖ ^ 2 = profileInner a a := by
  have ne (k) : (p : ℝ) ^ e k ≠ 0 := by positivity [(h k).prime.pos]
  rw [uniform.norm_info_sq, card, profileInner_eq_profileMass fun k => (h k).eq_one]
  simp [Real.log_prod fun k _ => ne k, profileMass, (h _).logMass_eq]

theorem hasFullNorm_and_reduce_eq_of_red_eq {p : ℕ} {e : κ → ℕ}
    (h : ∀ k, IsPeriodSum p (e k) (a k)) {V : SampleSpace → κ → 𝓞 F} (hV : DependsOnFinite V)
    {Γ : Type} {E : SampleSpace → Γ} (uniform : Uniform E) (card : Nat.card Γ = ∏ k, p ^ e k)
    (reads : red (A.digitPoint a V) = red (info A E)) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  have long : ‖A.digitPoint a V‖ ^ 2 = profileInner a a := by
    rw [← 𝔭.norm_red, reads, 𝔭.norm_red, norm_info_sq_eq_profileInner A h uniform card]
  exact hasFullNorm_and_reduce_eq (isCompactlySupported_of_isPeriodSum h) hV long.ge

structure IsOneDigitExtension (p r : ℕ) (lo : ℝ≥0) (a c : Unit → DigitProfile) :
    Prop extends IsPencilProfile a c where
  left : ∀ s, IsPeriodSum p (r + 1) (a s)
  right : ∀ s, IsPeriodSum p r (c s)
  lo_pos : 0 < lo
  gap : ∀ s i μ, a s i μ ≠ c s i μ → μ ∈ Set.Ioc (lo : ℝ) (p * lo)
  compact := isCompactlySupported_of_isPeriodSum left

variable {a c : Unit → DigitProfile} {p : ℕ}

namespace IsOneDigitExtension

variable (h : IsOneDigitExtension p r lo a c)
include h

theorem profileNorm_sq_eq : profileNorm (Sum.elim a c) ^ 2 = profileMass a + profileMass c := by
  simp [profileNorm_sq, ← profileInner_eq_profileMass (h.left · |>.eq_one),
    ← profileInner_eq_profileMass (h.right · |>.eq_one)]

theorem hasSmallGaps : (linearPolynomialCoords Unit).HasSmallGaps (lo • Sum.elim a c) :=
  .linear fun x d μ pos => by
    suffices (lo : ℝ) * a x d μ ≤ lo * c x d μ + μ by simpa
    obtain eq | ne := eq_or_ne (a x d μ) (c x d μ)
    · simp [eq, pos.le]
    · rw [(h.left x).eq_one (h.ne_zero ne), NNReal.coe_one, mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (h.gap x d μ ne).1.le

theorem orbitDegreeBound_le_gapWeight_add {t θ : ℝ≥0} (pos : 0 < t) (eq : p * lo = (1 + θ) * t) :
    (linearPolynomialCoords Unit).orbitDegreeBound (Sum.elim a c) ≤
      h.gapWeight t + t * ((r + 1) * θ ^ 2) := by
  set u : ℝ≥0 := p * lo
  let w (_ : Unit) := DigitProfile.window (r + 1) t u
  have le : a ≤ 1 := fun k => (h.left k).le_one
  have t_le : (t : ℝ) ≤ u := eq ▸ le_mul_of_one_le_left t.2 (by simp)
  have strip := calc h.gapIntegral w
    _ ≤ profileInner a w := sub_le_self _ (profileInner_nonneg c w)
    _ ≤ profileMass w := by
        grw [profileInner_comm, profileInner_mono (a := w)
          ⟨pos, fun _ => DigitProfile.isSupportedIn_window ..⟩ le_rfl le,
          profileInner_one_right]
    _ = (r + 1) * Real.log (1 + θ) := by
        simp only [profileMass, w, DigitProfile.logMass_window (NNReal.coe_pos.2 pos) t_le]
        simp [eq, pos.ne']
    _ ≤ (r + 1) * θ := by grw [Real.log_le_sub_one_of_pos (by positivity), add_sub_cancel_left]
  have above (x i μ) (ne : a x i μ ≠ c x i μ) : μ ≤ u := (h.gap x i μ ne).2
  have cut : h.gapWeight u ≤ h.gapWeight t + h.gapIntegral ((θ * t) • w) := by
    rw [← map_add]
    refine h.gapIntegral_mono fun x i μ ne => ?_
    obtain ⟨_, -, _, box⟩ := (h.left x).exists_isSupportedIn
    have digit : i < r + 1 := (box.mem_box (h.ne_zero ne)).1
    obtain low | high := le_or_gt μ t
    · simp [MeasureTheory.Profile.ramp, Real.toNNReal_le_iff_le_coe.2 low]
    · have inside : w x i μ = 1 := by
        simp [w, DigitProfile.window_apply, digit, above x i μ ne, high]
      simp [MeasureTheory.Profile.ramp, inside, eq, one_add_mul,
        (Real.lt_toNNReal_iff_coe_lt.2 high).le]
  calc _ ≤ h.gapWeight u := h.orbitDegreeBound_le_gapWeight above
    _ ≤ h.gapWeight t + θ * t * ((r + 1) * θ) := by
        grw [cut, map_smul, NNReal.smul_def, smul_eq_mul, strip, NNReal.coe_mul]
    _ = _ := by ring

end IsOneDigitExtension

variable {q i j B : ℕ} {η χ Λ : ℝ≥0}

local notation "𝐚" => Sum.elim a c

variable (δ) in

structure HasScales (p r : ℕ) (lo : ℝ≥0) (q i B : ℕ) (η χ : ℝ≥0) : Prop where
  sizes : 10 + p + r + Fintype.card δ ≤ B
  eq_pow : q = p ^ B
  pos : 0 < i
  large : (2 * i ^ 8 : ℝ) ≤ q
  small : (η : ℝ) ≤ 1 / i ^ 8
  cheap : (χ * lo : ℝ) ≤ 1 / i ^ 18

namespace HasScales

section

variable (S : HasScales δ p r lo q i B η χ)
include S

theorem cast_le {n : ℕ} (le : n ≤ 10 + p + r + Fintype.card δ := by omega) : (n : ℝ) ≤ B :=
  mod_cast le.trans S.sizes

def magnitudes : Magnitudes ![10, 1] :=
  ⟨![B, i], by simpa [S.pos.nat_succ_le] using S.cast_le (n := 10)⟩

instance : S.magnitudes.IsMonomial B 1 (Pi.single 0 1) := S.magnitudes.isMonomial_var 0

instance : S.magnitudes.IsMonomial i 1 (Pi.single 1 1) := S.magnitudes.isMonomial_var 1

local notation "AtMostB" x:max => Magnitudes.IsBoundedBy (magnitudes S) x |1| (Pi.single 0 1)

instance : AtMostB p := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le

instance : AtMostB r := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le

instance : AtMostB (Fintype.card δ) := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le

theorem log_le : Real.log q ≤ B * p := by
  grw [S.eq_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self (by simp)]

theorem lt : r < B := by lia [S.sizes]

theorem pow_dvd (le : j ≤ r + 1) : p ^ j ∣ q := S.eq_pow ▸ pow_dvd_pow p (le.trans S.lt)

theorem profileNorm_le (h : IsOneDigitExtension p r lo a c) : profileNorm 𝐚 ≤ B ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have mass : profileNorm 𝐚 ^ 2 = (2 * r + 1) * Real.log p := by
    simp [h.profileNorm_sq_eq, profileMass, (h.left _).logMass_eq, (h.right _).logMass_eq]
    ring
  grw [mass, Real.log_le_self (by simp)]
  exact S.magnitudes.le_monomial

theorem p_dvd : p ∣ q := S.eq_pow ▸ dvd_pow_self _ S.lt.ne_zero

theorem p_le [NeZero q] : p ≤ q := Nat.le_of_dvd (NeZero.pos q) S.p_dvd

variable [NeZero q] {V : SampleSpace → R} (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) V)
include fills

local notation "U" => coordMod ω (q ^ (j + 1)) ∘ V

theorem dist_info_le : dist (info A V) (info A U) ≤ B ^ 2 / i ^ 2 := by
  have margin : (i ^ 2 : ℝ) ^ 4 * (2 * q ^ j : ℕ) ≤ (q ^ (j + 1) : ℕ) := calc
    _ = (2 * i ^ 8 : ℝ) * q ^ j := by push_cast; ring
    _ ≤ q * q ^ j := by grw [S.large]
    _ = _ := by simp [pow_succ']
  have root : 2 * √(Fintype.card δ) ≤ B ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by simp)]
    exact S.magnitudes.le_monomial
  calc _ ≤ 2 * √(Fintype.card δ) / i ^ 2 :=
        fills.dist_info_le (one_le_pow₀ (mod_cast S.pos)) margin
    _ ≤ _ := by grw [root]

theorem norm_info_le (hj : j + 1 ≤ 7) : ‖info A U‖ ≤ B ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ = Fintype.card δ * ((j + 1 : ℕ) * Real.log q) := by
        simp [fills.uniform.norm_info_sq, Nat.card_fun]
    _ ≤ Fintype.card δ * (7 * (B * p)) := by grw [hj, S.log_le, Nat.cast_ofNat]
    _ ≤ _ := S.magnitudes.le_monomial

end

variable [Algebra R (𝓞 F)] [NeZero q] (S : HasScales δ 𝔭.p r lo q i B η χ)
  (h : IsOneDigitExtension 𝔭.p r lo a c) {X Y : SampleSpace → R} (box : IsBoxPair ω q X Y)
  {ρ : R →+* ZMod (𝔭.p ^ (r + 1))} {π : R →+* ZMod (𝔭.p ^ r)}
include S h

local notation "ι" => algebraMap R (Unit → 𝓞 F)
local notation "𝓘" => info A
local notation "W" => concat (ι ∘ X) (ι ∘ Y)
local notation "Δ" =>
  SpectralMeasure.PolynomialCoords.orbitDegreeBound 𝐚 (linearPolynomialCoords Unit)
local notation "T" => OnePoint.infty :: List.map OnePoint.some
  ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p))
local notation "Test" => IsLightCondition (linearPolynomialCoords Unit) 𝐚 W η Λ χ
  (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) T
local notation "θ" => (i : ℝ≥0)⁻¹
local notation "ε" => (B ^ 19 / i ^ 2 : ℝ)

theorem isLightCondition_info {s V} (top : line s ∘ W = ι ∘ V)
    (listed : s ∈ T) (hj : j + 1 ≤ 7)
    (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) V) {t : ℝ≥0} (t_le : t ≤ 𝔭.p * lo) {b}
    (le : b ≤ t * profileMass c + h.gapWeight t) :
    Test s (t • 𝓘 (coordMod ω (q ^ (j + 1)) ∘ V)) b := by
  set U := coordMod ω (q ^ (j + 1)) ∘ V
  have le_one : a ≤ (1 : ℝ≥0) • 1 := fun x => by simp [(h.left x).le_one]
  have absorbs : A.AbsorbsTranslation a (ι ∘ V) (A.reduce (𝓘 V)) := by
    simpa using A.absorbsTranslation_info fills.dependsOnFinite (.comp_left .rfl ι) le_one
  let b' := t * profileMass c + h.gapWeight t - t * (η * profileNorm a)
  have exact : IsLocalDegreeCondition _ 𝐚 W s b' (t • 𝓘 V) η :=
    h.isCondition_smul_of_eq_one h.compact (fun x => (h.left x).eq_one) (top ▸ absorbs)
      (by simp [b'])
  have short : profileNorm a ≤ profileNorm 𝐚 :=
    Real.sqrt_le_sqrt (by simpa [profileInner] using profileInner_nonneg c c)
  have errors := calc t * (profileNorm 𝐚 * dist (𝓘 V) (𝓘 U) + η * profileNorm a)
    _ ≤ lo * (𝔭.p * (B ^ 4 / i ^ 2 + B ^ 2 / i ^ 8)) := by
        grw [t_le, S.dist_info_le fills, S.small, short, S.profileNorm_le h]
        exact le_of_eq (by push_cast; ring)
    _ ≤ lo * (B ^ 6 / i ^ 2) := mul_le_mul_of_nonneg_left S.magnitudes.le_monomial lo.2
  have moved : b - lo * (B ^ 6 / i ^ 2) + profileNorm 𝐚 * (t * dist (𝓘 V) (𝓘 U)) ≤ b' := by
    linear_combination le + errors
  have light : t * ‖𝓘 U‖ ≤ lo * B ^ 3 := by
    grw [S.norm_info_le fills hj, t_le, NNReal.coe_mul, NNReal.coe_natCast, S.cast_le (n := 𝔭.p)]
    exact le_of_eq (by ring)
  refine ⟨⟨exact.of_dist_le ?_, inferInstance⟩, listed, (CatZeroCone.norm_smul ..).trans_le light⟩
  rw [dist_smul_smul, dist_comm, lipschitzHeight_smul, lipschitzHeight_info]
  simpa using moved

theorem exists_meetsConditions (loss : ∀ u : 𝓞 F, A.HasFullNorm 𝐚 (taylorCoordsAt u ∘ W) η)
    (near : ‖algebraMap R (𝓞 F) ϖ‖₊ ≤ q ^ 3) :
    letI y (u : 𝓞 F) := cheapestLift Λ χ (A.limitDigitFiltration 𝐚 (taylorCoordsAt u ∘ W))
    ∃ ξ : LimitBundleFiltration A, ξ.MeetsConditions Test (Δ + lo * ε) ∧
      (∀ o, ∃ u, dist ξ (.const o) ≤ dist (y u) o) ∧
      ∀ o b, (∀ u, b ≤ ⟪y u, o⟫) → b ≤ ⟪ξ, .const o⟫ := by
  have few : (T).length ≤ B := by simpa using by lia [S.sizes]
  have small : ∀ s ∈ T, ‖s.elim 0 id‖₊ ≤ (q ^ 3 : ℕ) := by
    have cube_le : ‖(q : 𝓞 F) ^ 3‖₊ ≤ q ^ 3 := by grw [nnnorm_pow_le, nnnorm_natCast]
    have p_le : 𝔭.p ≤ q ^ 3 := S.p_le.trans (Nat.le_self_pow (by simp) q)
    simpa [near, cube_le] using mod_cast fun v lt => lt.le.trans p_le
  obtain ⟨lo_pos, i_pos⟩ := And.intro h.lo_pos S.pos
  have : NeZero i := .of_pos i_pos
  have many : i ^ 6 < q ^ 3 := by
    rify [← Nat.add_one_le_iff]
    grw [← S.large]
    exact S.magnitudes.le_monomial
  have log_le : Real.log (4 * q ^ 3) ≤ 4 + 3 * (B * 𝔭.p) := by
    grw [← S.log_le]
    simp [Real.log_mul, NeZero.ne, Real.log_le_self]
  let e : ℝ := profileNorm 𝐚 ^ 2 / 2 / i ^ 2 + i ^ 6 * η * profileNorm 𝐚 + B ^ 7 / i ^ 2 +
    B ^ 8 / i ^ 2 + χ * lo * (4 * (i ^ 6 + B + 1) ^ 2 * Real.log (4 * q ^ 3) *
      (i ^ 2 * profileNorm 𝐚 + B ^ 4) ^ 2)
  have errors : e ≤ ε := by
    unfold e
    grw [log_le, S.small, S.cheap, S.profileNorm_le h]
    exact S.magnitudes.le_monomial
  refine A.exists_meetsConditions (t := θ ^ 4) (.linear h.interlaced) loss h.hasSmallGaps
    (by positivity) many few small ?_
  calc _ = Δ + lo * e := by
        push_cast [e]
        field
    _ ≤ Δ + lo * ε := by grw [errors]

include box

theorem profileMass_le_inner_fibre [𝔭.asIdeal.LiesOver 𝔮] {ξ : LimitBundleFiltration A}
    (meets : ξ.MeetsConditions Test (Δ + lo * ε))
    (cap : ∀ x {β} (Z : SampleSpace → β), -(profileMass a + profileMass c) ≤
      ⟪(𝔭.redBundleFiltration ξ).fibre x, red (oppositeInfo A Z)⟫)
    {s} (mem : s ∈ 𝔮) (listed : ↑(algebraMap R (𝓞 F) s) ∈ T) (hj : j + 1 ≤ 7)
    (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) (X + s • Y)) :
    letI Z := coordMod ω (q ^ (j + 1)) ∘ (X + s • Y)
    profileMass a ≤ ⟪(𝔭.redBundleFiltration ξ).fibre (.some 0), red (𝓘 Z)⟫ + B ^ 20 / i := by
  set ξ' := 𝔭.redBundleFiltration ξ
  let U (j) (s : R) := coordMod ω (q ^ (j + 1)) ∘ (X + s • Y)
  have finite {j s} listed hj fills :
      Test (algebraMap R (𝓞 F) s) (lo • 𝓘 (U j s)) (lo * profileMass a) :=
    S.isLightCondition_info h (by simp [funext_iff, Algebra.smul_def]) listed hj fills
      (le_mul_of_one_le_left' (mod_cast 𝔭.prime_p.one_le))
      (h.mul_profileMass_le_add_gapWeight (h.gap · · · · |>.1.le))
  have linear (v : Fin 𝔭.p) : Test (v : 𝓞 F) (lo • 𝓘 (U 5 v)) (lo * profileMass a) := by
    have fills : FillsBox ω (q ^ 6) (2 * q ^ 5) (X + (v : R) • Y) :=
      box.fillsBox_add_smul (box.coordLE_natCast_smul (v.2.le.trans S.p_le))
    simpa only [map_natCast] using finite (by grind [map_natCast]) (Nat.le_succ 6) fills
  obtain ⟨lo_pos, i_pos, p_pos⟩ := And.intro h.lo_pos (And.intro S.pos 𝔭.prime_p.pos)
  obtain ⟨t, t_pos, eq⟩ : ∃ t > 0, lo = (1 + θ) * t := ⟨lo / (1 + θ), by positivity, by field⟩
  have lt : t < lo := eq ▸ lt_mul_left t_pos (lt_add_of_pos_right _ (by positivity))
  let K := coordMod ω (q ^ 4) ∘ Y
  let g := h.gapWeight (𝔭.p * t)
  have hub : Test .infty ((𝔭.p * t) • 𝓘 K) (𝔭.p * t * profileMass c + g) :=
    have fills : FillsBox ω (q ^ 4) (2 * q ^ 3) Y := box.right.mono zero_le
    S.isLightCondition_info h
      (by simp [funext_iff]) (by simp) (by norm_num) fills (by gcongr) le_rfl
  have degree : Δ ≤ g + 𝔭.p * t * ((r + 1) * θ ^ 2) :=
    h.orbitDegreeBound_le_gapWeight_add (by positivity) (by rw [eq, mul_left_comm])
  have flat (v : R) : Uniform (pair (U 5 v) K) :=
    have given := box.uniformMod_add_smul v
    (given.independent.comp id _).uniform_pair given.uniform box.right.uniform
  have sum_le (v : Fin 𝔭.p) (x) : ⟪ξ'.fibre x, red (𝓘 (U 5 v))⟫ + ⟪ξ'.fibre x, red (𝓘 K)⟫ ≤
      profileMass a + profileMass c := 𝔭.inner_red_info_add_le (cap x _) (flat v)
  have loss := calc (Δ + lo * ε - g) / (lo - t)
    _ ≤ 𝔭.p * (r + 1) / i + (i + 1) * ε := by
        grw [degree, eq]
        · exact le_of_eq (by push_cast; field)
        · simpa using lt.le
    _ ≤ B ^ 20 / i := S.magnitudes.le_monomial
  have residue : 𝔭.toResidue (algebraMap R (𝓞 F) s) = 0 := by
    rwa [← RingHom.mem_ker, 𝔭.ker_toResidue, ← Ideal.mem_of_liesOver _ 𝔮]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 lo_pos)
  calc lo * profileMass a
    _ ≤ localParabolicDegree (.some 0) (red (lo • 𝓘 (U j s))) ξ' +
        lo * (Δ + lo * ε - g) / (lo - t) :=
        residue ▸ meets.le_localParabolicDegree lt hub linear sum_le (finite listed hj fills)
    _ ≤ lo * (⟪ξ'.fibre (.some 0), red (𝓘 (U j s))⟫ + B ^ 20 / i) := by
        grw [localParabolicDegree_le_inner_fibre, 𝔭.red_smul, CatZeroCone.inner_smul_right,
          mul_div_assoc, loss, mul_add]

theorem exists_dist_sq_le [𝔭.asIdeal.LiesOver 𝔮] (ker : 𝔮 * RingHom.ker π = RingHom.ker ρ)
    (span_eq : Ideal.span {(q ^ 3 : R), ϖ} = 𝔮)
    (short : CoordLE ω (ϖ • Y) (q ^ 5)) (near : ‖algebraMap R (𝓞 F) ϖ‖₊ ≤ q ^ 3)
    (loss : ∀ u : 𝓞 F, A.HasFullNorm 𝐚 (taylorCoordsAt u ∘ W) η)
    (ih : ∀ {V}, DependsOnFinite V → Uniform (π ∘ V) →
      red (A.digitPoint c (ι ∘ V)) = red (𝓘 (π ∘ V))) :
    letI y (u : 𝓞 F) := cheapestLift Λ χ (A.limitDigitFiltration 𝐚 (taylorCoordsAt u ∘ W))
    letI Z := pair (ρ ∘ X) (π ∘ Y)
    letI e : ℝ := 3 * (χ * lipschitzHeight Λ (A.digitPoint c (ι ∘ Y)) + B ^ 20 / i)
    ∃ w, (∃ u, dist w (red (𝓘 Z)) ^ 2 ≤ ‖y u‖ ^ 2 - profileNorm 𝐚 ^ 2 + 2 * e) ∧
      (∀ {β} {E : SampleSpace → β}, Uniform (pair E Z) → ⟪w, red (𝓘 E)⟫ ≤ e) ∧
      ∀ o, ∃ u, dist w (red o) ≤ dist (y u) o := by
  obtain ⟨ξ, meets, mean, inner_mean⟩ := S.exists_meetsConditions (Λ := Λ) h loss near
  set ξ' := 𝔭.redBundleFiltration ξ
  let τ (u : 𝓞 F) := A.limitDigitFiltration 𝐚 (taylorCoordsAt u ∘ W)
  let N (o : A) := χ * lipschitzHeight Λ o
  have sees {o b} [IsCentered o] (le : ∀ u, b ≤ ⟪τ u, A.reduce o⟫) (x) :
      b ≤ ⟪ξ'.fibre x, red o⟫ + N o := by
    have seen : b - N o ≤ ⟪ξ, .const o⟫ := inner_mean o _ fun u => by
      grw [← isGradientOn_cheapestLift.le_inner o IsCentered.mem, le u]
    grw [← ξ'.inner_const_le_inner_fibre, ← 𝔭.inner_const_le_redBundleFiltration, ← seen,
      sub_add_cancel]
  have cap (x) {β} (Z : SampleSpace → β) :
      -(profileMass a + profileMass c) ≤ ⟪ξ'.fibre x, red (oppositeInfo A Z)⟫ := by
    simpa [N, lipschitzHeight_oppositeInfo, profileMass] using sees (fun u =>
      A.neg_profileMass_le_inner_oppositeInfo Z h.isCompactlySupported (loss u).dependsOnFinite) x
  set w := ξ'.fibre (.some 0)
  have nearer (o) : ∃ u, dist w (red o) ≤ dist (cheapestLift Λ χ (τ u)) o :=
    (mean o).imp fun _ => (𝔭.dist_fibre_redBundleFiltration_le ..).trans
  set y := A.digitPoint c (ι ∘ Y)
  set z := red (𝓘 (pair (ρ ∘ X) (π ∘ Y)))
  have residues : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
    box.uniform_pair (S.pow_dvd le_rfl) (S.pow_dvd r.le_succ)
  have norm_z : ‖z‖ ^ 2 = profileNorm 𝐚 ^ 2 := by
    rw [𝔭.norm_red, profileNorm_sq]
    exact A.norm_info_sq_eq_profileInner (e := Sum.elim (fun _ => r + 1) fun _ => r)
      (Sum.rec h.left h.right) residues (by simp)
  suffices paired : profileMass a + profileMass c ≤ ⟪w, z⟫ + 3 * (N y + B ^ 20 / i) by
    obtain ⟨u, shorter⟩ : ∃ u, ‖w‖ ≤ ‖cheapestLift Λ χ (τ u)‖ := by
      simpa [norm_def] using! nearer 0
    refine ⟨w, ⟨u, ?_⟩, fun {_ E} rest => ?_, nearer⟩
    · rw [dist_sq_eq, norm_z, h.profileNorm_sq_eq]
      linarith only [paired, pow_le_pow_left₀ (CatZeroCone.norm_nonneg w) shorter 2]
    ·
      have holds : ⟪w, red (𝓘 E)⟫ + ⟪w, z⟫ ≤ profileMass a + profileMass c :=
        𝔭.inner_red_info_add_le (cap _ _) rest
      linarith only [paired, holds]
  have reduces : red y = red (𝓘 (π ∘ Y)) := ih box.independent.right residues.snd
  have product : profileInner c c = profileMass c :=
    profileInner_eq_profileMass fun k => (h.right k).eq_one
  obtain ⟨full, lifts⟩ : A.HasFullNorm c (ι ∘ Y) ∧ A.reduce y = A.limitDigitFiltration c (ι ∘ Y) :=
    hasFullNorm_and_reduce_eq_of_red_eq h.right (box.independent.right.comp _) residues.snd
      (by simp) reduces
  have seen (u) : profileMass c ≤ ⟪τ u, A.reduce y⟫ :=
    product.ge.trans <| lifts ▸ full.profileInner_le_inner_of_eq_comp
      (loss u).dependsOnFinite .inr rfl (funext fun _ => by simp)
  let φ (j) (s : R) := ⟪w, red (𝓘 (coordMod ω (q ^ j) ∘ (X + s • Y)))⟫
  have count {j s} := S.profileMass_le_inner_fibre (𝔮 := 𝔮) (j := j) (s := s) h box meets cap
  have mem : {(q ^ 3 : R), ϖ} ⊆ (𝔮 : Set R) := span_eq ▸ Ideal.subset_span
  have far : profileMass a ≤ φ 7 (q ^ 3) + B ^ 20 / i :=
    count (mem (by simp)) (by simp) le_rfl box.fillsBox_add_pow_smul
  have zero : profileMass a ≤ φ 6 0 + B ^ 20 / i :=
    count 𝔮.zero_mem (by simp [𝔭.prime_p.pos]) (by simp)
      (box.fillsBox_add_smul fun _ _ => by simp)
  replace near : profileMass a ≤ φ 6 ϖ + B ^ 20 / i :=
    count (mem (by simp)) (by simp) (by simp) (box.fillsBox_add_smul short)
  have bottom : profileMass c ≤ ⟪w, red (𝓘 (π ∘ Y))⟫ + N y := reduces ▸ sees seen _
  have generate : Ideal.span {(q ^ 3 : R), ϖ} * RingHom.ker π = RingHom.ker ρ := by
    rw [span_eq, ker]
  have erased : φ 7 (q ^ 3) + φ 6 0 + φ 6 ϖ + 3 * ⟪w, red (𝓘 (π ∘ Y))⟫ ≤
      ⟪w, z⟫ + 2 * (profileMass a + profileMass c) := by
    linarith only [box.sub_inner_red_info_le (w := w) (cap _) generate (S.pow_dvd r.le_succ)]
  linarith only [erased, far, zero, near, bottom]

end HasScales

end FiltrationCone
