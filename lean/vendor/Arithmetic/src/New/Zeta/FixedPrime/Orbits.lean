module

public import New.Zeta.FixedPrime.Swap

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Module LatticeBox Filter Topology
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  {A : FiltrationCone F} {Φ : SplittingHoms F R κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

namespace SplittingHoms

open IsDedekindDomain.HeightOneSpectrum

variable {φ : Equiv.Perm κ} {t : ℝ} {n K M : ℕ} {V : SampleSpace → R}

local notation:max "ζ " a:max V:max => A.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

omit [CommRing R] in
open Ultralimit in

theorem preservesInner_of_le_inner_smul {x y : A} (hx : DependsOnVar x V) (hy : DependsOnVar y V)
    {σ : LocalPerm} (indep : Independent (σ • V) V)
    (le : ⟪red x, red y⟫ - ⟪x, y⟫ ≤ ⟪red (σ • x), red y⟫)
    {z : (A.fibre 𝔭).M.Filtration} [IsCentered z] (sum : red (x ∔ y) = ofConst _ z) :
    𝔭.PreservesInner x y := by
  set E := ⟪red (σ • x), red y⟫
  let η := condProj (fun _ => ()) (red x)
  let d := dist (red (x ∔ y)) (red x ∔ red y)
  have carries : E ≤ ⟪η, red y⟫ := by
    have on_copy : DependsOnVar (red (σ • x)) (σ • V) := (hx.smul σ).map 𝔭.red_localPerm
    calc E ≤ ⟪condProj (fun _ => ()) (red (σ • x)), red y⟫ :=
          (on_copy.pair_right _).inner_le_of_independent indep (fun _ _ _ => rfl)
            (hy.map 𝔭.red_localPerm)
      _ = ⟪η, red y⟫ := by rw [𝔭.red_localPerm, condProj_smul rfl]
  have null : ⟪red (x ∔ y), η⟫ ≤ 0 := by
    have embeds : IsConeEmbedding (ofConst _ : _ → A.LimitFibre 𝔭) := isConeEmbedding_ofConst
    have on_V : DependsOnVar z V := by
      rw [← embeds.nearest_apply z, ← sum]
      exact ((hx.coneAdd hy).map 𝔭.red_localPerm).nearest embeds fun _ _ => ofConst_group_smul ..
    have invariant : DependsOnVar (embeds.nearest η) fun _ => () :=
      (dependsOnVar_condProj _ _).nearest embeds fun _ _ => ofConst_group_smul ..
    grw [sum, inner_comm, embeds.inner_le_inner_nearest, inner_comm]
    show ⟪z, embeds.nearest η⟫ ≤ 0
    exact indep.right.independent_unit.inner_nonpos on_V invariant
  have near : d ^ 2 ≤ 2 * E := by
    grw [𝔭.isNormPreservingContraction.dist_map_coneAdd_sq_le, le]
  have seen := calc ‖η‖ ^ 2 + E
    _ ≤ ⟪red x ∔ red y, η⟫ := by
        grw [← inner_condProj_self, carries, inner_comm, inner_add_inner_le, inner_comm]
    _ ≤ d * ‖η‖ := by
        grw [inner_le_inner_add_of_dist_le (x := red (x ∔ y)) le_rfl, null, zero_add]
    _ ≤ ‖η‖ ^ 2 + d ^ 2 / 4 := by linarith [sq_nonneg (‖η‖ - d / 2)]
    _ ≤ ‖η‖ ^ 2 + E / 2 := by linarith
  exact sub_nonpos.1 (le.trans (by linarith))

theorem IsCentral.inner_red_sub_le_of_exchange {m c f k k' T} (central : Φ.IsCentral A 𝔭 m c f)
    (le : k ≤ f) (le' : k' ≤ f) (hV : UniformMod (𝔭.p ^ m) V T)
    (hT : UniformMod (𝔭.p ^ m) T V)
    (exchange : ⟪red (ζ k' V ∔ ζ f T), red (ζ k V ∔ ζ f T)⟫ ≤
      ⟪red (ζ k' V ∔ ζ f T), red (ζ k T ∔ ζ f V)⟫) :
    ⟪red (ζ k V), red (ζ k' V)⟫ - ⟪ζ k V, ζ k' V⟫ ≤ ⟪red (ζ k T), red (ζ k' V)⟫ := by
  set w := red (ζ k' V ∔ ζ f T)
  have under {e} (le : e ≤ f) (k) := (central.isSupportedIn k).of_le (le k)
  have known {e W} : DependsOnVar (ζ e W) W := dependsOnVar_digitPoint_comp
  have left := calc ⟪w, red (ζ k V ∔ ζ f T)⟫
    _ = ⟪w, red (ζ k V)⟫ + profileInner f f :=
        central.inner_red_coneAdd hT known known (under le_rfl)
    _ = ⟪red (ζ k V), red (ζ k' V)⟫ + profileInner f f := by
        rw [inner_comm, central.inner_red_coneAdd_eq hT known known]
  have right := calc ⟪w, red (ζ k T ∔ ζ f V)⟫
    _ = ⟪w, red (ζ k T)⟫ + profileInner k' f := by
        simp only [w, coneAdd_comm _ (ζ f T)]
        exact central.inner_red_coneAdd hV known known (under le')
    _ = ⟪red (ζ k T), red (ζ k' V)⟫ + profileInner k f + profileInner f k' := by
        rw [inner_comm, profileInner_comm k', add_left_inj]
        simpa using central.inner_red_coneAdd hT known (.zero _) (under le)
  have rearranged : profileInner f k' - profileInner k k' ≤ profileInner f f - profileInner k f :=
    profileInner_sub_le_sub
      (central.isPeriodSum.isCompactlySupported_of_isSupportedIn (under le_rfl)) le
      fun i j μ _ => le' i j μ
  rw [central.isPeriodSum.inner_digitPoint_eq_profileInner (under le) (under le') hV]
  linarith only [exchange, left, right, rearranged]

section Exchange

variable {θ : ℕ → DigitProfile} {u v : ℕ → κ → DigitProfile}

variable (A Φ 𝔭 θ u v) in

structure HasDigitExchange : Prop where
  isPeriodSum : ∀ M, IsPeriodSum 𝔭.p M (θ M)
  add_eq : ∀ M, u M + v M = fun _ => θ M
  monotone_left : Monotone u
  monotone_right : Monotone v
  inner_le {m M M' : ℕ} {w w' : κ → DigitProfile} {V U : SampleSpace → R} {σ : LocalPerm}
    (under_left : ∀ k, ((u (M + 1) + w) k).IsSupportedIn (θ m))
    (under_right : ∀ k, ((v (M' + 1) + w') k).IsSupportedIn (θ m))
    (hV : UniformMod (𝔭.p ^ m) V U) (hU : UniformMod (𝔭.p ^ m) U V)
    (smul_V : σ • V = U) (smul_U : σ • U = V) :
    letI x (V U) := red (ζ (u (M + 1) + w) V ∔ ζ (u M + w) U)
    letI y (V U) := red (ζ (v (M' + 1) + w') V ∔ ζ (v M' + w') U)
    ⟪x V U, y V U⟫ ≤ ⟪x V U, y U V⟫

namespace HasDigitExchange

variable (h : Φ.HasDigitExchange A 𝔭 θ u v)
include h

theorem isSupportedIn (le : K ≤ M) (k) : (u K k).IsSupportedIn (θ M) := by
  have below : u K ≤ fun _ => θ M := by
    grw [h.monotone_left le, ← h.add_eq]
    simp
  exact (h.isPeriodSum M).eq_one.of_le (below k)

theorem eq_zero : u 0 = 0 :=
  let ⟨_, _, _, inside⟩ := (h.isPeriodSum 0).exists_isSupportedIn
  eq_zero_of_isSupportedIn fun k => (h.isSupportedIn le_rfl k).trans inside

theorem symm : Φ.HasDigitExchange A 𝔭 θ v u where
  isPeriodSum := h.isPeriodSum
  add_eq M := by rw [add_comm, h.add_eq]
  monotone_left := h.monotone_right
  monotone_right := h.monotone_left
  inner_le {_ M K w w' V U σ} under' under hV hU there back := by
    let x (V U) := red (ζ (u (K + 1) + w') V ∔ ζ (u K + w') U)
    let y (V U) := red (ζ (v (M + 1) + w) V ∔ ζ (v M + w) U)
    have move (e W) : σ • ζ e W = ζ e (σ • W) := A.smul_digitPoint ..
    have moves (e e' W W') : σ • red (ζ e W ∔ ζ e' W') = red (ζ e (σ • W) ∔ ζ e' (σ • W')) := by
      rw [← 𝔭.red_localPerm, group_smul_coneAdd, move, move]
    calc ⟪y V U, x V U⟫ = ⟪x V U, y V U⟫ := inner_comm ..
      _ ≤ ⟪x V U, y U V⟫ := h.inner_le under under' hV hU there back
      _ = ⟪σ • x V U, σ • y U V⟫ := by rw [inner_group_smul]
      _ = ⟪x U V, y V U⟫ := by rw [moves, moves, there, back]
      _ = ⟪y V U, x U V⟫ := inner_comm ..

variable (hV : UniformMod (𝔭.p ^ (M + 1)) V)
include hV

theorem preservesInner_of_isCentral (hu : Φ.IsCentral A 𝔭 M (θ M) (u M))
    (hv : ∀ K ≤ M, Φ.IsCentral A 𝔭 K (θ K) (v K)) :
    𝔭.PreservesInner (ζ (u (M + 1)) V) (ζ (v M) V) := by
  obtain ⟨σ, -, twice, hU, hV⟩ := hV.exists_copy
  set U := σ • V
  set x := ζ (u (M + 1)) V
  have given {K} (le : K ≤ M) : UniformMod (𝔭.p ^ K) U V :=
    hU.pow_mono (le.trans M.le_succ)
  have on_V {e} : DependsOnVar (ζ e V) V := dependsOnVar_digitPoint_comp
  let w := red (x ∔ ζ (u M) U)
  let b (K) := ⟪red x, red (ζ (v K) V)⟫
  let c (K) := profileInner (v K) (u M)
  have drop (J) {K} (le : K ≤ M) : ⟪red (ζ (v J) V ∔ ζ (v K) U), w⟫ = b J + c K :=
    calc _ = ⟪red (ζ (v J) V ∔ ζ (v K) U), red x⟫ + c K :=
          hu.inner_red_coneAdd (given le_rfl) on_V on_V (h.symm.isSupportedIn le)
      _ = b J + c K := by rw [inner_comm, (hv K le).inner_red_coneAdd_eq (given le) on_V on_V]
  have fills := h.isPeriodSum (M + 1)
  have on_u := h.isSupportedIn (M + 1).le_refl
  have on_v {K} (le : K ≤ M) := h.symm.isSupportedIn (le.trans M.le_succ)
  have step {K} (le : K + 1 ≤ M) : b (K + 1) + c K ≤ b K + c (K + 1) :=
    calc _ = ⟪red (ζ (v (K + 1)) V ∔ ζ (v K) U), w⟫ := (drop _ (by omega)).symm
      _ ≤ ⟪red (ζ (v K) V ∔ ζ (v (K + 1)) U), w⟫ := by
          simpa [inner_comm _ w, coneAdd_comm (ζ _ U)] using h.inner_le (w := 0) (w' := 0)
            (by simpa using on_u) (by simpa using on_v le) hV hU rfl twice
      _ = _ := drop _ le
  have bound (K) (le : K ≤ M) : b K ≤ c K := by
    induction K with
    | zero => simp [b, c, h.symm.eq_zero, digitPoint_zero]
    | succ K ih => linarith [step le, ih (by omega)]
  calc b M ≤ profileInner (v M) (u M) := bound M le_rfl
    _ ≤ profileInner (v M) (u (M + 1)) := profileInner_mono
        (fills.isCompactlySupported_of_isSupportedIn (on_v le_rfl)) le_rfl
        (h.monotone_left M.le_succ)
    _ = ⟪x, ζ (v M) V⟫ := by
        rw [profileInner_comm, fills.inner_digitPoint_eq_profileInner on_u (on_v le_rfl) hV]

theorem preservesInner_add_succ :
    𝔭.PreservesInner (ζ (v M + u (M + 1)) V) (ζ (u M + v (M + 1)) V) := by
  set k := v M + u (M + 1)
  set k' := u M + v (M + 1)
  let f (_ : κ) := θ (M + 1)
  have fills := h.isPeriodSum (M + 1)
  have central : Φ.IsCentral A 𝔭 (M + 1) (θ (M + 1)) f := by
    simpa using fills.isCentral (Φ := Φ) 1
  have top : u (M + 1) + v (M + 1) = f := h.add_eq _
  have top' : v (M + 1) + u (M + 1) = f := h.symm.add_eq _
  have le : k ≤ f := by grw [← top', ← h.monotone_right M.le_succ]
  have le' : k' ≤ f := by grw [← top, ← h.monotone_left M.le_succ]
  have under {e} (le : e ≤ f) (k) := (central.isSupportedIn k).of_le (le k)
  let z (K) := info (A.fibre 𝔭).M.Filtration (coordMod Φ.basis (𝔭.p ^ K) ∘ V)
  have model {K} (le : K ≤ M + 1) : red (ζ (fun _ => θ K) V) = .ofConst _ (z K) := by
    have hV := hV.pow_mono le
    rw [(h.isPeriodSum K).red_digitPoint hV, 𝔭.red_info hV.uniform]
  have low : v M + u M ≤ f := by grw [← le, h.monotone_left M.le_succ]
  have sum := calc red (ζ k V ∔ ζ k' V)
    _ = red (ζ (v M + u M + f) V) := by
        rw [← fills.digitPoint_add (under le) (under le') hV, add_add_add_comm, top]
    _ = red (ζ (v M + u M) V) ∔ red (ζ f V) := by
        simpa using central.red_coneAdd_add hV (.zero _) (under low)
    _ = .ofConst _ (z M ∔ z (M + 1)) := by
        rw [h.symm.add_eq, model M.le_succ, model le_rfl,
          Ultralimit.isConeEmbedding_ofConst.map_coneAdd]
  obtain ⟨σ, fresh, twice, T_given, V_given⟩ := hV.exists_copy
  set T := σ • V
  have exchange : ⟪red (ζ k' V ∔ ζ f T), red (ζ k V ∔ ζ f T)⟫ ≤
      ⟪red (ζ k' V ∔ ζ f T), red (ζ k T ∔ ζ f V)⟫ := by
    simpa only [top, top', coneAdd_comm (ζ f _)] using h.inner_le (w := v (M + 1))
      (w' := u (M + 1)) (under top.le) (under top'.le) T_given V_given twice rfl
  refine preservesInner_of_le_inner_smul dependsOnVar_digitPoint_comp dependsOnVar_digitPoint_comp
    fresh ?_ sum
  rw [A.smul_digitPoint]
  exact central.inner_red_sub_le_of_exchange le le' V_given T_given exchange

omit hV in

theorem isCentral : Φ.IsCentral A 𝔭 M (θ M) (u M) := by
  induction M using Nat.strong_induction_on generalizing u v with | _ M ih =>
  refine ⟨h.isPeriodSum M, v M, 1, by rw [h.add_eq, one_smul], fun {V} hV => ?_⟩
  obtain _ | M := M
  · simp [PreservesInner, h.eq_zero, digitPoint_zero]
  set u' := u (M + 1)
  set v' := v (M + 1)
  have left : 𝔭.PreservesInner (ζ u' V) (ζ (v M) V) :=
    h.preservesInner_of_isCentral hV (ih M M.lt_succ_self h) fun K le => ih K (by omega) h.symm
  have right : 𝔭.PreservesInner (ζ v' V) (ζ (u M) V) :=
    h.symm.preservesInner_of_isCentral hV (ih M M.lt_succ_self h.symm) fun K le => ih K (by omega) h
  have both : 𝔭.PreservesInner (ζ (v M + u') V) (ζ (u M + v') V) := h.preservesInner_add_succ hV
  have on_v : ∀ k, (v M k).IsSupportedIn (θ (M + 1)) := h.symm.isSupportedIn M.le_succ
  have on_u' : ∀ k, (u' k).IsSupportedIn (θ (M + 1)) := h.isSupportedIn le_rfl
  have on_v' : ∀ k, (v' k).IsSupportedIn (θ (M + 1)) := h.symm.isSupportedIn le_rfl
  have fills := h.isPeriodSum (M + 1)
  have half : 𝔭.PreservesInner (ζ (v M + u') V) (ζ v' V) :=
    fills.preservesInner_of_add (fun k => (on_v k).add (on_u' k)) (h.isSupportedIn M.le_succ) on_v'
      hV right.symm both
  exact (fills.preservesInner_of_add on_v' on_v on_u' hV left.symm half.symm).symm

end HasDigitExchange

end Exchange

local notation "θ" => periodStack 𝔭.p t n
local notation "𝛉" M:max => fun _ : κ => periodStack 𝔭.p t n M
local notation "𝐞" => orbitExtension φ 𝔭.p t

theorem IsFrobenius.hasDigitExchange (hφ : Φ.IsFrobenius 𝔭 φ) (ht : 0 < t) (k₀ : κ) (β : ℝ) :
    let g k := Profile.indicator 1 {μ | k = k₀ ∧ β < μ}ᶜ
    let g' k := Profile.indicator 1 {μ | k = k₀ ∧ β < μ}
    Φ.HasDigitExchange A 𝔭 θ (fun M => 𝐞 g • 𝛉 M) fun M => 𝐞 g' • 𝛉 M := by
  intro g g'
  have sum : g + g' = 1 := by
    ext
    simp [g, g', Set.indicator_compl_add_self_apply]
  refine ⟨isPeriodSum_periodStack ht, fun M => by simp [← add_smul, ← map_add, sum],
    monotone_smul_periodStack, monotone_smul_periodStack,
    fun {m M K w w' V U _} under under' hV hU _ _ => ?_⟩
  let a (M) := 𝐞 g • 𝛉 M + w
  let a' (K) := 𝐞 g' • 𝛉 K + w'
  obtain ⟨i, off_ray⟩ : ∃ i : ℕ, ∀ k j μ, a (M + 1) k j μ ≠ a M k j μ →
      μ ∈ period 𝔭.p t i ∧ ((φ ^ i) k = k₀ → μ / 𝔭.p ^ i ≤ β) := by
    simpa [a, g] using exists_period_of_smul_periodStack_ne n 𝔭.p t g φ M w
  obtain ⟨i', on_ray⟩ : ∃ i : ℕ, ∀ k j μ, a' (K + 1) k j μ ≠ a' K k j μ →
      μ ∈ period 𝔭.p t i ∧ (φ ^ i) k = k₀ ∧ β < μ / 𝔭.p ^ i := by
    simpa [a', g'] using exists_period_of_smul_periodStack_ne n 𝔭.p t g' φ K w'
  exact hφ.inner_red_coneAdd_le_swap (t := ⟨t, ht.le⟩) (isPeriodSum_periodStack ht m) under under'
    hV hU interlaced_smul_periodStack interlaced_smul_periodStack off_ray on_ray

theorem IsFrobenius.isCentral_indicator_Ioc [DecidableEq κ] (hφ : Φ.IsFrobenius 𝔭 φ)
    (ht : 0 < t) (k₀ : κ) (l l' : ℝ) :
    Φ.IsCentral A 𝔭 M (θ M) (𝐞 (Pi.single k₀ (.indicator 1 (.Ioc l l'))) • 𝛉 M) := by
  let ray (β : ℝ) k := Profile.indicator 1 {μ | k = k₀ ∧ β < μ}
  have central (β) : Φ.IsCentral A 𝔭 M (θ M) (𝐞 (ray β) • 𝛉 M) :=
    (hφ.hasDigitExchange ht k₀ β).symm.isCentral
  have sum : Pi.single k₀ (.indicator 1 (.Ioc l l')) + ray (max l l') = ray l := by
    ext k μ
    by_cases sheet : k = k₀ <;> by_cases lower : l < μ <;> by_cases upper : l' < μ <;>
      simp [ray, ← not_lt, sheet, lower, upper]
  exact (central (max l l')).add_iff.1 (by simpa only [← map_add, sum] using central l)

open MeasureTheory in

theorem IsFrobenius.isCentral_smul_periodStack (hφ : Φ.IsFrobenius 𝔭 φ) (ht : 0 < t) (n M γ) :
    Φ.IsCentral A 𝔭 M (periodStack 𝔭.p t n M) (𝐞 γ • fun _ => periodStack 𝔭.p t n M) := by
  classical
  refine Profile.induction_on_Ioc
    (P := fun δ => Φ.IsCentral A 𝔭 _ _ (𝐞 δ • fun _ => periodStack 𝔭.p t n M))
    (zero := by simpa using (isPeriodSum_periodStack ht M).isCentral 0)
    (interval := hφ.isCentral_indicator_Ioc ht)
    (add := fun _ _ h h' => by simpa only [map_add] using h'.add_iff.2 h)
    (smul := fun c _ h => by simpa only [map_smul] using h.smul c)
    (limit := fun {γ δ C} h le le' lim => ?_) γ
  have bounded {γ} (le : γ ≤ C • 1) : 𝐞 γ ≤ C • 1 :=
    fun k μ => (ite_le_sup ..).trans (sup_le (le k _) (le (φ k) _))
  have scaling := Measure.quasiMeasurePreserving_smul (volume (α := ℝ))
    (inv_ne_zero (one_pos.trans (one_lt_cast_prime 𝔭.p)).ne')
  refine .of_tendsto h (bounded <| le ·) (bounded le') ?_
  filter_upwards [lim, scaling.ae lim] with μ lim lim' k
  simp only [orbitExtension_apply, div_eq_inv_mul]
  split_ifs
  · exact lim k
  · exact lim' (φ k)

end SplittingHoms

end FiltrationCone
