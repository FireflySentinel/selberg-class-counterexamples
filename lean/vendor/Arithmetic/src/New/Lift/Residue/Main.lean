module

public import New.Lift.Residue.OneDigit

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology House

noncomputable section

open Ideal in

theorem IsDedekindDomain.exists_forall_span_pow_pair_eq {R : Type*} [CommRing R]
    [IsDedekindDomain R] {𝔮 : Ideal R} {x : R} (ne : x ≠ 0) (mem : x ∈ 𝔮) :
    ∃ ϖ, ∀ k ≠ 0, span {x ^ k, ϖ} = 𝔮 := by
  obtain ⟨ϖ, eq⟩ : ∃ ϖ, span {x} * 𝔮 ⊔ span {ϖ} = 𝔮 := exists_sup_span_eq mul_le_right (by aesop)
  refine ⟨ϖ, fun (k : ℕ) ne => ?_⟩
  have nilpotent : span {x} ≤ (span {x} ^ k).jacobson := by
    grw [← radical_le_jacobson, radical_pow _ ne, ← le_radical]
  have nakayama : span {ϖ} ⊔ 𝔮 = span {ϖ} ⊔ span {x} ^ k * 𝔮 :=
    Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson (IsNoetherian.noetherian 𝔮)
      nilpotent (eq.ge.trans_eq (sup_comm ..))
  rw [span_insert, ← span_singleton_pow]
  apply le_antisymm
  · exact sup_le ((pow_le_self ne).trans (by simpa)) (le_sup_right.trans eq.le)
  · calc 𝔮 ≤ span {ϖ} ⊔ span {x} ^ k * 𝔮 := le_sup_right.trans_eq nakayama
      _ ≤ span {x} ^ k ⊔ span {ϖ} := by grw [mul_le_left, sup_comm]

theorem ZMod.ker_intCastRingHom_pow (p j : ℕ) :
    RingHom.ker (Int.castRingHom (ZMod (p ^ j))) = .span {(p : ℤ)} ^ j := by
  rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Nat.cast_pow]

namespace FiltrationCone

variable {β F R δ : Type} [Field F] [NumberField F] [CommRing R] [Algebra R (𝓞 F)]
  [Fintype δ] {A : FiltrationCone F}
  {ω : Module.Basis δ ℤ R} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c : Unit → DigitProfile} {𝔮 : Ideal R}
  {r : ℕ} {ε : ℝ} {lo η : ℝ≥0} {V X Y : SampleSpace → R}

local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭
local notation "𝓘" => info A
local notation "ι" => algebraMap R (Unit → 𝓞 F)
local notation "ζ" a:max V:max => digitPoint (A := A) a (ι ∘ V)

variable (δ) in

theorem eventually_hasScales {p : ℕ} (one_lt : 1 < p) (r : ℕ) (lo : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, HasScales δ p r lo (p ^ k) (k ^ 21) k ((k : ℝ≥0)⁻¹ ^ (21 * 8)) 0 := by
  have large : ∀ᶠ k : ℕ in atTop, ‖2 * (k : ℝ) ^ (21 * 8)‖ ≤ ‖(p : ℝ) ^ k‖ :=
    ((isLittleO_pow_const_const_pow_of_one_lt _ (mod_cast one_lt)).const_mul_left 2).eventuallyLE
  filter_upwards [eventually_gt_atTop 0, large, eventually_ge_atTop _] with k pos large sizes
  exact
    { sizes
      eq_pow := rfl
      pos := by positivity
      large := by simpa [← pow_mul] using large
      small := by simp [← pow_mul]
      cheap := by simp }

namespace IsOneDigitExtension

variable {ρ : R →+* ZMod (𝔭.p ^ (r + 1))} {π : R →+* ZMod (𝔭.p ^ r)}

local notation "𝐚" => Sum.elim a c
local notation "𝐖" s:max => taylorCoordsAt s ∘ concat (ι ∘ (V + X)) (ι ∘ Y)
local notation "𝐳" X:max Y:max => red (𝓘 (pair (ρ ∘ X) (π ∘ Y)))

variable (h : IsOneDigitExtension 𝔭.p r lo a c)
include h

omit [Fintype δ] in

theorem dist_digitPoint_sq_le {B : SampleSpace → β} (fresh : Independent B V)
    (known : (pair X Y).FactorsThrough B)
    {s : 𝓞 F} (loss : A.HasFullNorm 𝐚 (𝐖 s) η) :
    dist (A.digitPoint 𝐚 (𝐖 s)) (ζ a V ∔ 𝓘 B) ^ 2 ≤
      ‖𝓘 B‖ ^ 2 - profileInner c c + 2 * (η * profileNorm 𝐚) := by
  classical
  set W := concat (ι ∘ (V + X)) (ι ∘ Y)
  replace fresh : Independent B (ι ∘ V) := fresh.comp id ι
  set f := 𝓘 B
  let τ := A.limitDigitFiltration 𝐚 (taylorCoordsAt s ∘ W)
  let σ := A.limitDigitFiltration a (ι ∘ V) ∔ A.reduce f
  have lift : A.nearestLift σ = ζ a V ∔ f := by
    simpa using A.nearestLift_coneAdd_info (ϱ := 1) fresh
  have near : dist (A.digitPoint 𝐚 (taylorCoordsAt s ∘ W)) (ζ a V ∔ f) ≤ dist τ σ := by
    rw [← lift, FiltrationCone.digitPoint]
    exact dist_nearestLift_le ..
  let T : (Unit → 𝓞 F) →ₗ[𝓞 F] Unit ⊕ Unit → 𝓞 F := .pi (Sum.elim .proj 0)
  let N := taylorCoordsAt s ∘ concat (ι ∘ X) (ι ∘ Y)
  have split : taylorCoordsAt s ∘ W = T ∘ ι ∘ V + N := by simp [W, T, N, funext_iff, add_assoc]
  have by_digits : A.AbsorbsTranslation 𝐚 (T ∘ ι ∘ V) (A.limitDigitFiltration a (ι ∘ V)) :=
    (A.absorbsTranslation_limitDigitFiltration fresh.right).comp T (by simp +contextual [T])
  have by_info : A.AbsorbsTranslation 𝐚 N (A.reduce f) := by
    have on_B : N.FactorsThrough B :=
      (known.comp_left fun x => Sum.elim (ι x.1) (ι x.2)).comp_left _
    simpa using A.absorbsTranslation_info (ϱ := 1) fresh.left on_B
      (by rintro (k | k) <;> simp [(h.left k).le_one, (h.right k).le_one])
  have absorbs : A.AbsorbsTranslation 𝐚 (taylorCoordsAt s ∘ W) σ :=
    split ▸ by_digits.coneAdd by_info
  have compact := h.isCompactlySupported
  have law : profileInner a a + profileInner c c ≤ ⟪τ, σ⟫ + η * profileNorm 𝐚 := by
    simpa using absorbs.profileInner_le_inner compact loss
  have orthogonal : ⟪A.reduce f, A.limitDigitFiltration a (ι ∘ V)⟫ = 0 := by
    simpa using A.inner_limitDigitFiltration_info (ϱ := 1) fresh
  have norm_σ : ‖σ‖ ^ 2 ≤ profileInner a a + ‖f‖ ^ 2 := by
    grw [norm_coneAdd_sq, inner_comm, orthogonal, mul_zero, add_zero,
      A.norm_limitDigitFiltration_sq_le h.compact, A.isConeEmbedding_reduce.norm_map]
  have norm_τ : ‖τ‖ ^ 2 ≤ profileInner a a + profileInner c c := by
    simpa using A.norm_limitDigitFiltration_sq_le compact
  calc _ ≤ ‖τ‖ ^ 2 + ‖σ‖ ^ 2 - 2 * ⟪τ, σ⟫ := by grw [near, dist_sq_eq]
    _ ≤ _ := by linarith only [law, norm_σ, norm_τ]

omit [Fintype δ] in

theorem dist_red_digitPoint_sq_le (noise : Independent (pair X Y) V)
    (uniform : Uniform (ρ ∘ V)) (flat : Uniform (π ∘ Y))
    (loss : ∀ u : 𝓞 F, A.HasFullNorm 𝐚 (𝐖 u) η) {w} (close : dist w (𝐳 (V + X) Y) ^ 2 ≤ 2 * ε)
    (blind : ∀ {β} {E : SampleSpace → β},
      Uniform (pair E (pair (ρ ∘ (V + X)) (π ∘ Y))) → ⟪w, red (𝓘 E)⟫ ≤ ε)
    (mean : ∀ o, ∃ u : 𝓞 F, dist w (red o) ≤ dist (A.digitPoint 𝐚 (𝐖 u)) o) :
    dist (red (ζ a V)) (red (𝓘 (ρ ∘ V))) ^ 2 ≤ 4 * (2 * ε + η * profileNorm 𝐚) := by
  obtain ⟨β, _, B, G, n, u, joint, on_B, eq⟩ := noise
  have known : (pair X Y).FactorsThrough B := on_B ▸ .comp_left .rfl n
  have on_G : V.FactorsThrough G := eq ▸ .comp_left .rfl u
  have fresh : Independent B V := joint.independent.mono .rfl on_G
  obtain ⟨e, f, rfl, rfl⟩ : ∃ e f, X = e ∘ B ∧ Y = f ∘ B :=
    ⟨Prod.fst ∘ n, Prod.snd ∘ n, congr(Prod.fst ∘ $on_B), congr(Prod.snd ∘ $on_B)⟩
  obtain ⟨_, g, coords : Bijective fun b => (π (f b), g b)⟩ :=
    joint.fst.isBalanced_of_comp (f := π ∘ f) flat
  set E := pair (ρ ∘ (V + e ∘ B)) (π ∘ f ∘ B)
  have both : Uniform (pair (ρ ∘ V) B) :=
    (fresh.symm.comp ρ id).uniform_pair uniform joint.fst
  let regroup (x : _ × β) := ((x.1 + ρ (e x.2), π (f x.2)), g x.2)
  have bijective : Bijective regroup :=
    ((Equiv.prodAssoc ..).symm.bijective.comp (bijective_id.prodMap coords)).comp
      (bijective_shear (ρ ∘ e))
  have parts : pair E (g ∘ B) = regroup ∘ pair (ρ ∘ V) B := by simp [E, regroup, funext_iff]
  have rest : Uniform (pair E (g ∘ B)) := parts ▸ both.comp (.of_bijective bijective)
  set z := red (𝓘 E)
  let y := red (ζ a V ∔ 𝓘 B)
  let y' := red (𝓘 (ρ ∘ V) ∔ 𝓘 B)
  let φ := 𝓘 (g ∘ B)
  have reads : DependsOnVar (ζ a V) V := dependsOnVar_digitPoint_comp
  have part : (g ∘ B).FactorsThrough B := .comp_left .rfl g
  have pythagoras : ‖𝓘 B‖ ^ 2 = profileInner c c + ‖φ‖ ^ 2 := by
    have apart : Independent (π ∘ f ∘ B) (g ∘ B) := rest.independent.symm.of_pair_right.symm
    rw [← info_comp_of_injective coords.injective,
      ← A.norm_info_sq_eq_profileInner h.right flat (by simp)]
    exact apart.norm_info_pair_sq
  have ball : dist w y ^ 2 ≤ ‖φ‖ ^ 2 + 2 * (η * profileNorm 𝐚) := by
    obtain ⟨s, le⟩ := mean (ζ a V ∔ 𝓘 B)
    calc _ ≤ ‖𝓘 B‖ ^ 2 - profileInner c c + 2 * (η * profileNorm 𝐚) := by
          grw [le, h.dist_digitPoint_sq_le fresh known (loss s)]
      _ = _ := by rw [pythagoras, add_sub_cancel_left]
  have little : ⟪w, red φ⟫ ≤ ε := blind rest.swap
  have orthogonal : ⟪φ, ζ a V⟫ = 0 := fresh.inner_eq_zero (dependsOnVar_info.mono part) reads
  have centre : ‖φ‖ ^ 2 ≤ ⟪y, red φ⟫ :=
    calc ‖φ‖ ^ 2 ≤ ⟪φ, ζ a V⟫ + ⟪φ, 𝓘 B⟫ := by
          grw [orthogonal, zero_add, inner_comm,
            norm_sq_le_inner_info joint.fst.dependsOnFinite part]
      _ ≤ ⟪φ, ζ a V ∔ 𝓘 B⟫ := inner_add_inner_le ..
      _ ≤ ⟪y, red φ⟫ := by grw [𝔭.inner_le_inner_red, inner_comm]
  have near : dist y (w ∔ red φ) ^ 2 ≤ 2 * (ε + η * profileNorm 𝐚) :=
    calc _ ≤ dist w y ^ 2 + ‖φ‖ ^ 2 - 2 * (⟪y, red φ⟫ - ⟪w, red φ⟫) := by
          grw [dist_coneAdd_sq_le, dist_comm, 𝔭.norm_red, inner_comm _ y, inner_comm _ w]
      _ ≤ _ := by linarith only [ball, centre, little]
  have sum := calc y'
    _ = red (𝓘 (pair (ρ ∘ V) B)) := by rw [info_pair both.independent]
    _ = red (𝓘 (pair E (g ∘ B))) := by rw [parts, info_comp_of_injective bijective.injective]
    _ = z ∔ red φ := 𝔭.red_info_pair rest
  let v := red (𝓘 G ∔ oppositeInfo A (pair B G))
  have triangle := calc dist (red (ζ a V)) (red (𝓘 (ρ ∘ V)))
    _ = dist (y ∔ v) (y' ∔ v) := by
        rw [𝔭.red_coneAdd_info_coneAdd joint (reads.mono on_G),
          𝔭.red_coneAdd_info_coneAdd joint (dependsOnVar_info.mono (on_G.comp_left ρ))]
    _ ≤ dist y (z ∔ red φ) := by grw [dist_coneAdd_right_le, sum]
    _ ≤ dist y (w ∔ red φ) + dist w z := by
        grw [dist_triangle y (w ∔ red φ), dist_coneAdd_right_le w]
  calc _ ≤ 2 * (dist y (w ∔ red φ) ^ 2 + dist w z ^ 2) := by grw [triangle, add_sq_le]
    _ ≤ _ := by linarith only [near, close]

theorem red_digitPoint_eq_red_info [IsDedekindDomain R] (ω : Module.Basis δ ℤ R)
    [𝔭.asIdeal.LiesOver 𝔮] (ker : 𝔮 * RingHom.ker π = RingHom.ker ρ)
    (ih : ∀ {Y}, DependsOnFinite Y → Uniform (π ∘ Y) → red (ζ c Y) = red (𝓘 (π ∘ Y)))
    (hV : DependsOnFinite V) (uniform : Uniform (ρ ∘ V)) :
    red (ζ a V) = red (𝓘 (ρ ∘ V)) := by
  suffices ∀ᶠ k : ℕ in atTop,
      dist (red (ζ a V)) (red (𝓘 (ρ ∘ V))) ^ 2 ≤ 4 * (2 * 3 + profileNorm 𝐚) / k by
    simpa using ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) this
  have ne : (𝔭.p : R) ≠ 0 := ne_zero_of_map (f := algebraMap R (𝓞 F)) (by simp [𝔭.prime_p.ne_zero])
  have mem : ↑𝔭.p ∈ 𝔮 := by simp [Ideal.mem_of_liesOver 𝔭.asIdeal, 𝔭.natCast_mem_iff]
  obtain ⟨ϖ, span_eq : ∀ k ≠ 0, Ideal.span {(𝔭.p ^ k : R), ϖ} = 𝔮⟩ :=
    IsDedekindDomain.exists_forall_span_pow_pair_eq ne mem
  let ϖ' := algebraMap R (𝓞 F) ϖ
  obtain ⟨B, bounded : CoordLE ω V B⟩ := exists_coordLE ω hV.finite_range
  obtain ⟨B', scaled : ∀ {Y n}, CoordLE ω Y n → CoordLE ω (ϖ • Y) (B' * n)⟩ :=
    exists_coordLE_comp ω (.mulLeft ϖ)
  have exceeds (n) : ∀ᶠ k in atTop, n ≤ 𝔭.p ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt 𝔭.prime_p.one_lt).eventually_ge_atTop n
  filter_upwards [eventually_hasScales δ 𝔭.prime_p.one_lt r lo,
    exceeds B, exceeds B', exceeds ⌈‖ϖ'‖₊⌉₊,
    A.eventually_hasFullNorm_taylorCoordsAt (ω := ω) 𝔭.prime_p.one_lt
      h.isCompactlySupported (21 * 8)]
    with k scales B_le B'_le ϖ'_le loss
  let q := 𝔭.p ^ k
  obtain ⟨T, Y, box : IsBoxPair ω q (V + T) Y, fresh : Independent (pair T Y) V⟩ :=
    exists_isBoxPair hV <| bounded.mono <| B_le.trans (Nat.le_self_pow (by simp) _)
  have short : CoordLE ω (ϖ • Y) (q ^ 5) :=
    (scaled box.right.coordLE).mono (show B' * q ^ 4 ≤ q ^ 5 by grw [B'_le, pow_succ' q 4])
  have near : ‖ϖ'‖₊ ≤ q ^ 3 :=
    (Nat.le_ceil _).trans (mod_cast ϖ'_le.trans (Nat.le_self_pow (by simp) _))
  have lt : r < k := scales.lt
  have flat : Uniform (π ∘ Y) :=
    box.uniformMod_right.uniform_zmod ((scales.pow_dvd r.le_succ).pow four_ne_zero)
  have generate : Ideal.span {(q ^ 3 : R), ϖ} = 𝔮 := by
    rw [Nat.cast_pow, ← pow_mul, span_eq _ (by omega)]
  let x (u : 𝓞 F) := A.digitPoint 𝐚 (taylorCoordsAt u ∘ concat (ι ∘ (V + T)) (ι ∘ Y))
  let Z := pair (ρ ∘ (V + T)) (π ∘ Y)
  let θ := (k : ℝ≥0)⁻¹
  have error : (k ^ 20 / ↑(k ^ 21) : ℝ) = θ := by simp [θ, field]
  obtain ⟨w, ⟨u, close⟩, blind, mean⟩ : ∃ w,
      (∃ u, dist w (red (𝓘 Z)) ^ 2 ≤ ‖x u‖ ^ 2 - profileNorm 𝐚 ^ 2 + 2 * (3 * θ)) ∧
      (∀ {β} {E : SampleSpace → β}, Uniform (pair E Z) → ⟪w, red (𝓘 E)⟫ ≤ 3 * θ) ∧
      ∀ o, ∃ u, dist w (red o) ≤ dist (x u) o := by
    simpa only [cheapestLift_zero, error, NNReal.coe_zero, zero_mul, zero_add] using
      scales.exists_dist_sq_le (Λ := 0) h box ker generate short near (loss box) ih
  have short_point : ‖x u‖ ^ 2 ≤ profileNorm 𝐚 ^ 2 := by
    grw [A.norm_digitPoint_sq_le, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported,
      profileNorm_sq]
  replace close : dist w (red (𝓘 Z)) ^ 2 ≤ 2 * (3 * θ) := by linarith only [close, short_point]
  have small : θ ^ (21 * 8) ≤ θ := pow_le_of_le_one zero_le k.cast_inv_le_one (by simp)
  calc _ ≤ 4 * (2 * (3 * θ) + ↑(θ ^ (21 * 8)) * profileNorm 𝐚) :=
        h.dist_red_digitPoint_sq_le fresh uniform flat (loss box) close blind mean
    _ ≤ 4 * (2 * (3 * θ) + θ * profileNorm 𝐚) := by gcongr
    _ = 4 * (2 * 3 + profileNorm 𝐚) / k := by simp [θ, field]

end IsOneDigitExtension

open DigitProfile in

theorem IsPeriodSum.red_digitPoint_eq_red_info [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] [𝔭.asIdeal.LiesOver 𝔮] {θ} (h : IsPeriodSum 𝔭.p r θ)
    {π : ∀ j : ℕ, R →+* ZMod (𝔭.p ^ j)} (ker : ∀ j : ℕ, RingHom.ker (π j) = 𝔮 ^ j)
    (hV : DependsOnFinite V) (uniform : Uniform (π r ∘ V)) :
    red (ζ (fun _ => θ) V) = red (𝓘 (π r ∘ V)) := by
  obtain @⟨_, s, t, prime, pos⟩ := h
  induction s using Finset.cons_induction generalizing V with
  | empty =>
    have : Subsingleton (ZMod (𝔭.p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
    have profile : (fun _ : Unit => ofCount 0 measurable_zero) = 0 := by ext; simp [ofCount_apply]
    rw [Finset.card_empty, info_const fun _ _ => Subsingleton.elim ..]
    simp [profile, A.digitPoint_zero]
  | cons i s new ih =>
    let θ (s : Finset _) :=
      ofCount (∑ i ∈ s, (Set.Ioc (t i) (𝔭.p * t i)).indicator 1) (by measurability)
    have windows (s) : IsPeriodSum 𝔭.p s.card (θ s) := .mk s prime pos
    have step : IsOneDigitExtension 𝔭.p s.card ⟨t i, (pos i).le⟩
        (fun _ : Unit => θ (s.cons i new)) fun _ => θ s :=
      { left _ := Finset.card_cons new ▸ windows _
        right _ := windows s
        lo_pos := pos i
        interlaced _ := interlaced_ofCount fun μ => by
          simpa [add_comm] using! Set.indicator_le_self _ 1 μ
        gap _ j μ differ := by_contra fun off : μ ∉ Set.Ioc (t i) (𝔭.p * t i) =>
          differ (by simp [θ, ofCount_apply, off]) }
    rw [Finset.card_cons] at uniform ⊢
    exact step.red_digitPoint_eq_red_info (Module.finBasis ℤ R) (by rw [ker, ker, pow_succ'])
      ih hV uniform

end FiltrationCone
