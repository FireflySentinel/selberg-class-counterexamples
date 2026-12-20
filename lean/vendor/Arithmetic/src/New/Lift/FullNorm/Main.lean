module

public import Lib.Analysis.Integral.StepApproximation
public import New.Lift.FullNorm.Criterion

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP DigitProfile AdelicModel Set
  MeasureTheory LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  {a b : κ → DigitProfile} {V H : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}
  {d : κ → ℕ} {lo hi : ℝ}

local notation "τ" => limitDigitFiltration A
local notation "ζ" => digitPoint (A := A)

local notation "𝓛" => range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)

theorem lifts_zero : τ (0 : κ → DigitProfile) V ∈ 𝓛 := by
  simpa using A.isConeEmbedding_reduce_centered.isSubcone_range.zero_mem

namespace HasFullNorm

theorem lifts_add (h : A.HasFullNorm (a + b) V) (ha : τ a V ∈ 𝓛)
    (hb : τ b V ∈ 𝓛) : τ (a + b) V ∈ 𝓛 :=
  h.limitDigitFiltration_add ▸ A.isConeEmbedding_reduce_centered.isSubcone_range.coneAdd_mem
    _ ha _ hb

theorem of_isSupportedIn {γ} (h : A.HasFullNorm (fun _ => γ) V)
    (inside : ∀ k, (a k).IsSupportedIn γ) : A.HasFullNorm a V :=
  h.of_le_smul (exists_le_smul_of_isSupportedIn inside).choose_spec

theorem add_and_coneAdd_eq_of_absorbsTranslation (h : A.HasFullNorm a V) {ξ}
    (absorbs : A.AbsorbsTranslation a H ξ) (hH : DependsOnFinite H) (obtuse : ⟪ξ, τ a V⟫ ≤ 0) :
    A.HasFullNorm a (V + H) ∧ τ a (V + H) ∔ ξ = τ a V ∔ ξ := by
  have finite := h.dependsOnFinite.add hH
  set w := τ a (V + H) ∔ ξ
  have difference : A.AbsorbsTranslation a V w := by
    simpa using (A.absorbsTranslation_limitDigitFiltration finite).coneAdd absorbs.neg
  have bound := calc dist w (ξ ∔ τ a V) ^ 2
    _ ≤ dist w ξ ^ 2 + ‖τ a V‖ ^ 2 - 2 * (⟪τ a V, w⟫ - ⟪τ a V, ξ⟫) := dist_coneAdd_sq_le ..
    _ ≤ ‖τ a (V + H)‖ ^ 2 - profileInner a a := by
        rw [dist_coneAdd_self, h.norm_limitDigitFiltration_sq, inner_comm _ ξ]
        linarith [h.profileInner_le_inner difference]
  have full : A.HasFullNorm a (V + H) :=
    ⟨h.isCompactlySupported, finite, by simpa using (sq_nonneg _).trans bound⟩
  exact ⟨full, by simpa [full.norm_limitDigitFiltration_sq, coneAdd_comm ξ] using bound⟩

theorem lifts_and_eq_coneAdd (h : A.HasFullNorm a V) {x y : A}
    (near : dist x y ^ 2 ≤ profileInner a a) (gain : ⟪ζ a V, y⟫ + profileInner a a ≤ ⟪ζ a V, x⟫) :
    A.reduce (ζ a V) = τ a V ∧ x = y ∔ ζ a V := by
  have bound := calc dist x (y ∔ ζ a V) ^ 2
    _ ≤ dist x y ^ 2 + ‖ζ a V‖ ^ 2 - 2 * (⟪ζ a V, x⟫ - ⟪ζ a V, y⟫) := dist_coneAdd_sq_le ..
    _ ≤ ‖ζ a V‖ ^ 2 - profileInner a a := by linarith
  have long : profileInner a a ≤ ‖ζ a V‖ ^ 2 := sub_nonneg.1 ((sq_nonneg _).trans bound)
  have short : ‖ζ a V‖ ^ 2 ≤ profileInner a a :=
    h.norm_limitDigitFiltration_sq ▸ A.norm_digitPoint_sq_le
  exact ⟨(hasFullNorm_and_reduce_eq h.isCompactlySupported h.dependsOnFinite long).2,
    by simpa using bound.trans (sub_nonpos.2 short)⟩

variable (h : A.HasFullNorm a V) (hb : A.HasFullNorm b H)
    (sum : A.HasFullNorm (b + a) (V + H)) {s : ℝ≥0}
  (level : ∀ k, b k = (b k + a k) ⊓ s • 1)
include h hb sum level

theorem lifts_and_coneAdd_info_eq {C : ℝ≥0} (le : b + a ≤ C • 1) {β : Type}
    {G : SampleSpace → β} (joint : Uniform (pair G Z)) (hV : V.FactorsThrough G)
    (hH : H.FactorsThrough Z) {x : A} [IsCentered x]
    (lifts : A.reduce x = τ (b + a) (V + H)) :
    A.reduce (ζ a V) = τ a V ∧
      x ∔ s • info _ G ∔ C • info _ Z = (ζ a V ∔ s • info _ G) ∔ (ζ b H ∔ C • info _ Z) := by
  have embeds := A.isConeEmbedding_reduce
  have indep : Independent Z G := joint.swap.independent
  set f : A := s • info _ G
  set g : A := C • info _ Z
  have on_G : DependsOnVar f G := dependsOnVar_info.nnreal_smul s
  have on_Z : DependsOnVar g Z := dependsOnVar_info.nnreal_smul C
  have on_H : DependsOnVar (ζ b H) Z := dependsOnVar_digitPoint.mono hH
  have on_V : DependsOnVar (ζ a V) G := dependsOnVar_digitPoint.mono hV
  have apart : Independent G H := indep.symm.mono .rfl hH
  have b_le : b ≤ s • 1 := fun k i μ => congr($(level k) i μ).trans_le (min_le_right ..)
  have hf : A.AbsorbsTranslation b V (A.reduce f) := A.absorbsTranslation_info indep.right hV b_le
  have hg : A.AbsorbsTranslation (b + a) H (A.reduce g) :=
    A.absorbsTranslation_info indep.left hH le
  have hx : A.AbsorbsTranslation (b + a) (V + H) (A.reduce x) :=
    lifts ▸ A.absorbsTranslation_limitDigitFiltration sum.dependsOnFinite
  have absorbs : A.AbsorbsTranslation (b + a) V (A.reduce (x ∔ f ∔ g)) := by
    have terms : A.AbsorbsTranslation (b + a) (V + H + 0 + -H)
        (A.reduce x ∔ A.reduce f ∔ A.reduce g) := (hx.coneAdd hf.zero).coneAdd hg.neg
    simpa [embeds.map_coneAdd] using terms
  have moved : τ b (V + H) ∔ A.reduce f = τ b H ∔ A.reduce f := by
    have orthogonal : ⟪A.reduce f, τ b H⟫ = 0 := A.inner_limitDigitFiltration_info apart
    exact add_comm V H ▸
      (hb.add_and_coneAdd_eq_of_absorbsTranslation hf h.dependsOnFinite orthogonal.le).2
  have dist_le := calc dist (x ∔ f ∔ g) (ζ b H ∔ f ∔ g)
    _ ≤ dist (x ∔ f) (ζ b H ∔ f) := dist_coneAdd_right_le ..
    _ = dist (A.nearestLift (A.reduce (x ∔ f))) (A.nearestLift (τ b H ∔ A.reduce f)) := by
        rw [nearestLift_reduce, A.nearestLift_coneAdd_info apart]
    _ ≤ dist (A.reduce (x ∔ f)) (τ b H ∔ A.reduce f) := dist_nearestLift_le ..
    _ = dist (τ (b + a) (V + H) ∔ A.reduce f) (τ b (V + H) ∔ A.reduce f) := by
        rw [embeds.map_coneAdd, lifts, moved]
    _ ≤ dist (τ (b + a) (V + H)) (τ b (V + H)) := dist_coneAdd_right_le ..
    _ = ‖τ a (V + H)‖ := by rw [sum.limitDigitFiltration_add, coneAdd_comm, dist_coneAdd_self]
  have near : dist (x ∔ f ∔ g) (ζ b H ∔ f ∔ g) ^ 2 ≤ profileInner a a := by
    grw [dist_le, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported]
  have regroup : ζ b H ∔ f ∔ g = ζ b H ∔ g ∔ f := indep.coneAdd_right_comm on_H on_G on_Z
  have inner_le := calc ⟪ζ a V, ζ b H ∔ f ∔ g⟫
    _ = ⟪ζ a V, f⟫ := by
        rw [regroup, inner_comm, indep.inner_coneAdd_left (on_H.coneAdd on_Z) on_G on_V, inner_comm]
    _ = profileInner a (s • 1) := by
        rw [CatZeroCone.inner_smul_right, h.inner_digitPoint_info joint.fst hV,
          profileInner_smul_right, profileInner_one_right]
    _ ≤ profileInner a b := profileInner_le_profileInner_of_le_on_support h.isCompactlySupported
        fun k i μ ne => by simpa [ne] using congr($(level k) i μ).ge
  have gain := calc ⟪ζ a V, ζ b H ∔ f ∔ g⟫ + profileInner a a
    _ ≤ profileInner a (b + a) := by grw [inner_le, profileInner_add_right h.isCompactlySupported]
    _ ≤ ⟪ζ a V, x ∔ f ∔ g⟫ := h.profileInner_le_inner_digitPoint absorbs
  obtain ⟨reduces, eq : x ∔ f ∔ g = ζ b H ∔ f ∔ g ∔ ζ a V⟩ := h.lifts_and_eq_coneAdd near gain
  exact ⟨reduces, calc x ∔ f ∔ g
    _ = (ζ b H ∔ g) ∔ f ∔ ζ a V := by rw [eq, regroup]
    _ = (ζ b H ∔ g) ∔ (f ∔ ζ a V) := indep.coneAdd_assoc (on_H.coneAdd on_Z) on_G on_V
    _ = (ζ a V ∔ f) ∔ (ζ b H ∔ g) := by rw [coneAdd_comm, coneAdd_comm f]⟩

end HasFullNorm

variable (F κ) in

def uniformVectors : Filter (SampleSpace → κ → 𝓞 F) where
  sets := {S | ∃ m ≠ 0, ∀ V, UniformMod m V → V ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨m, ne, mem⟩ subset => ⟨m, ne, fun V hV => subset (mem V hV)⟩
  inter_sets := fun ⟨m, ne, mem⟩ ⟨m', ne', mem'⟩ => ⟨m * m', mul_ne_zero ne ne', fun V hV =>
    ⟨mem V (hV.mono (by simp)), mem' V (hV.mono (by simp))⟩⟩

theorem exists_independent_of_eventually {P : (SampleSpace → κ → 𝓞 F) → Prop}
    (hV : DependsOnFinite V)
    (hP : ∀ᶠ W in uniformVectors F κ, P W) : ∃ H, Independent H V ∧ P H ∧ P (V + H) := by
  obtain ⟨m, ne, uniform⟩ := hP
  have := NeZero.mk ne
  obtain ⟨H, noise : UniformMod m H V, fresh⟩ :=
    hV.exists_uniformMod m (Module.finBasis ℤ (κ → 𝓞 F))
  have shifted : UniformMod m (H + V) V := noise.add .rfl
  exact ⟨H, fresh, uniform _ noise.unconditional, add_comm V H ▸ uniform _ shifted.unconditional⟩

local notation "θ" lo:max hi:max => fun k => window (d k) lo hi

variable (A d) in

theorem eventually_hasFullNorm_and_lifts_period (v : PadicIntPoint F) (pos : 0 < lo) :
    ∀ᶠ V in uniformVectors F κ,
      A.HasFullNorm (θ lo (v.p * lo)) V ∧ τ (θ lo (v.p * lo)) V ∈ 𝓛 := by
  classical
  obtain ⟨n, le⟩ := Finite.exists_le d
  refine ⟨v.p ^ n, NeZero.ne _, fun V hV => ?_⟩
  let π (k) := v.toZModPow (d k)
  have kills (k) : (v.p : ZMod (v.p ^ d k)) ^ n = 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff ..).2 (pow_dvd_pow _ (le k))
  have residues : Uniform fun o k => π k (V o k) :=
    (hV.uniform_comp (.piMap fun k => (π k).toAddMonoidHom)
      (.piMap fun k => ZMod.ringHom_surjective (π k)) fun x => funext fun k => by simp [kills]).1
  obtain ⟨full, reduces⟩ := hasFullNorm_and_reduce_eq_of_isPeriodSum A v
    (fun k => isPeriodSum_period v.prime_p pos (d k)) hV.dependsOnFinite residues
  exact ⟨full, ⟨_, IsCentered.mem⟩, reduces⟩

theorem exists_le_p_mul (pos : 0 < lo) (hi : ℝ) : ∃ v : PadicIntPoint F, hi ≤ v.p * lo :=
  (PadicIntPoint.exists_lt_p F ⌈hi / lo⌉₊).imp fun v lt => by
    grw [← div_le_iff₀ pos, Nat.le_ceil (hi / _), lt]

theorem eventually_hasFullNorm (compact : IsCompactlySupported a) :
    ∀ᶠ V in uniformVectors F κ, A.HasFullNorm a V := by
  obtain @⟨n, lo, hi, pos, inside⟩ := compact
  obtain ⟨v, up⟩ := exists_le_p_mul (F := F) pos hi
  filter_upwards [A.eventually_hasFullNorm_and_lifts_period (fun _ => n) v pos] with V ⟨box, _⟩
  exact box.of_isSupportedIn fun k => (inside k).mono le_rfl le_rfl up

theorem HasFullNorm.lifts_of_cut (h : A.HasFullNorm a V) {s : ℝ≥0}
    (level : ∀ i, b i = (b i + a i) ⊓ s • 1) (compact : IsCompactlySupported (b + a))
    (lifts : ∀ᶠ W in uniformVectors F κ, τ (b + a) W ∈ 𝓛) : A.reduce (ζ a V) = τ a V := by
  obtain ⟨H, fresh : Independent H V, ⟨noise : A.HasFullNorm (b + a) H, -⟩,
      sum : A.HasFullNorm (b + a) (V + H), x, reduces : A.reduce x.1 = τ (b + a) (V + H)⟩ :=
    exists_independent_of_eventually h.dependsOnFinite
      ((eventually_hasFullNorm compact).and lifts)
  have hb : A.HasFullNorm b H := noise.of_le (by simp)
  obtain ⟨_, _, E, G, e, u, joint : Uniform (pair E G), on_E, on_G⟩ := fresh
  have hH : H.FactorsThrough E := on_E ▸ .comp_left .rfl e
  have hV : V.FactorsThrough G := on_G ▸ .comp_left .rfl u
  obtain ⟨C, le : b + a ≤ C • 1⟩ := exists_le_smul_one (b + a)
  exact (h.lifts_and_coneAdd_info_eq hb sum level le joint.swap hV hH reduces).1

namespace HasFullNorm

theorem lifts_window (h : A.HasFullNorm (θ lo hi) V) (pos : 0 < lo) :
    τ (θ lo hi) V ∈ 𝓛 := by
  obtain empty | le := le_total hi lo
  · rw [show (θ lo hi) = 0 by ext; simp [window_apply, empty]]
    exact lifts_zero
  obtain ⟨v, up⟩ := exists_le_p_mul (F := F) pos hi
  have p_pos : (0 : ℝ) < v.p := mod_cast v.prime_p.pos
  obtain ⟨t, rfl⟩ : ∃ t, hi = v.p * t := ⟨_, (mul_div_cancel₀ _ p_pos.ne').symm⟩
  have t_pos : 0 < t := pos_of_mul_pos_right (pos.trans_le le) p_pos.le
  have t_le : t ≤ lo := le_of_mul_le_mul_left up p_pos
  let a := θ lo (v.p * t)
  let b := θ t (v.p * lo)
  have periods : b + a = (θ t (v.p * t)) + θ lo (v.p * lo) :=
    funext fun _ => window_add_window t_le le up
  have level (k) : b k = (b k + a k) ⊓ (1 : ℝ≥0) • 1 := window_eq_add_inf t_le up
  have compact : IsCompactlySupported (b + a) := .of_forall fun k => ⟨_, t, t_pos, _,
    (isSupportedIn_window ..).add ((isSupportedIn_window ..).mono le_rfl t_le up)⟩
  have lifts : ∀ᶠ W in uniformVectors F κ, τ (b + a) W ∈ 𝓛 := by
    rw [periods] at compact ⊢
    filter_upwards [eventually_hasFullNorm compact,
      A.eventually_hasFullNorm_and_lifts_period d v t_pos,
      A.eventually_hasFullNorm_and_lifts_period d v pos] with W sum ⟨_, first⟩ ⟨_, second⟩
    exact sum.lifts_add first second
  exact ⟨⟨_, IsCentered.mem⟩, h.lifts_of_cut level compact lifts⟩

open Filter Topology in

theorem lifts_smul_window {n} (h : A.HasFullNorm (fun _ => window n lo hi) V) (pos : 0 < lo)
    (γ : κ → MeasureTheory.Profile) : τ (γ • fun _ => window n lo hi) V ∈ 𝓛 := by
  classical
  set box : κ → DigitProfile := fun _ => window n lo hi
  have full (δ : κ → MeasureTheory.Profile) : A.HasFullNorm (δ • box) V :=
    h.of_isSupportedIn fun k => isSupportedIn_smul_window le_rfl _
  have cone := A.isConeEmbedding_reduce_centered.isSubcone_range
  induction γ using Profile.induction_on_Ioc with
  | zero => simpa only [zero_smul] using lifts_zero
  | interval k s t =>
    let w (k') := window (if k' = k then n else 0) (max lo s) (min hi t)
    have eq : (Pi.single k (.indicator 1 (Ioc s t)) : κ → Profile) • box = w := by
      ext k'
      by_cases same : k' = k <;> simp [w, box, same, window_apply, Set.indicator_apply, ← ite_and,
        and_assoc, and_left_comm, and_comm]
    have full_w : A.HasFullNorm w V := eq ▸ full _
    rw [eq]
    exact full_w.lifts_window (lt_max_of_lt_left pos)
  | add γ δ hγ hδ =>
    have sum : A.HasFullNorm (γ • box + δ • box) V := add_smul γ δ box ▸ full _
    rw [add_smul]
    exact sum.lifts_add hγ hδ
  | smul s γ hγ =>
    rw [smul_assoc, limitDigitFiltration_smul]
    exact cone.smul_mem s _ hγ
  | @limit γ δ C hδ δ_le γ_le lim =>
    have bounded {δ : κ → Profile} (le : δ ≤ C • 1) : δ • box ≤ (C • 1 : κ → Profile) • box :=
      fun k i μ => mul_le_mul_left (le k μ) _
    have weights : ∀ᵐ μ, ∀ k i,
        Tendsto (fun m => (δ m • box) k i μ) atTop (𝓝 ((γ • box) k i μ)) :=
      lim.mono fun μ lim k i => (lim k).mul_const _
    have limit : Tendsto (fun m => τ (δ m • box) V) atTop (𝓝 (τ (γ • box) V)) :=
      (full (C • 1)).tendsto_limitDigitFiltration (fun m => bounded (δ_le m)) (bounded γ_le) weights
    exact cone.isClosed.mem_of_tendsto limit (.of_forall hδ)

end HasFullNorm

theorem eventually_lifts (compact : IsCompactlySupported a) :
    ∀ᶠ V in uniformVectors F κ, τ a V ∈ 𝓛 := by
  obtain @⟨n, lo, hi, pos, inside⟩ := compact
  induction n generalizing a with
  | zero => exact .of_forall fun _ => eq_zero_of_isSupportedIn inside ▸ lifts_zero
  | succ n ih =>
    obtain ⟨c, γ, lower, rfl⟩ := exists_eq_add_smul_window inside
    filter_upwards [ih lower, eventually_hasFullNorm ⟨pos, fun _ => isSupportedIn_window ..⟩]
      with V rest (box : A.HasFullNorm (fun _ => window (n + 1) lo hi) V)
    exact (box.of_isSupportedIn inside).lifts_add rest (box.lifts_smul_window pos γ)

theorem HasFullNorm.reduce_digitPoint (h : A.HasFullNorm a V) : A.reduce (ζ a V) = τ a V := by
  have compact : IsCompactlySupported (0 + a) := by simpa using h.isCompactlySupported
  exact h.lifts_of_cut (s := 0) (fun _ => by ext; simp) compact (eventually_lifts compact)

end FiltrationCone
