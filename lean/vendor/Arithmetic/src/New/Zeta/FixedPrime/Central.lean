module

public import New.Lift.FullNorm.Shear

@[expose] public section

open Function Discrete CatZeroCone NumberField ModP DigitProfile Module Filter
  LatticeBox MeasureTheory Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ β : Type} [CommRing Λ]
  [Fintype κ]
  {C : SplittingHoms L Λ κ} {p : ℕ} {s : ℝ≥0} {a b : κ → DigitProfile}
  {V : SampleSpace → Λ} {Z : SampleSpace → β} {y : X}

theorem neg_profileMass_le_inner_info_coneAdd {α} {T : SampleSpace → α}
    (ha : IsCompactlySupported a) (hV : DependsOnFinite V) (flat : Uniform T) :
    -profileMass a ≤ ⟪X.digitPoint a (C ∘ V), info X T ∔ oppositeInfo X Z⟫ := by
  grw [← inner_add_inner_le, ← inner_info_nonneg flat dependsOnVar_digitPoint_comp hV, zero_add]
  exact X.neg_profileMass_le_inner_digitPoint Z ha (hV.comp _)

theorem IsPeriodSum.inner_digitPoint_nonneg {n γ} (h : IsPeriodSum p n γ)
    (ha : ∀ k, (a k).IsSupportedIn γ) (hV : UniformMod (p ^ n) V Z)
    [IsCentered y] (hy : IsFinitelySupported y) :
    0 ≤ ⟪X.digitPoint a (C ∘ V), y⟫ :=
  inner_comm y _ ▸ (h.hasFullNorm ha hV).inner_digitPoint_nonneg hy

theorem IsPeriodSum.inner_digitPoint_add {n γ e} (h : IsPeriodSum p n γ)
    (he : ∀ k, (e k).IsSupportedIn γ) (ha : ∀ k, (a k).IsSupportedIn γ)
    (hb : ∀ k, (b k).IsSupportedIn γ) (hV : UniformMod (p ^ n) V Z) :
    ⟪X.digitPoint e (C ∘ V), X.digitPoint (a + b) (C ∘ V)⟫ =
      ⟪X.digitPoint e (C ∘ V), X.digitPoint a (C ∘ V)⟫ + profileInner e b := by
  have hab (k) : ((a + b) k).IsSupportedIn γ := (ha k).add (hb k)
  rw [h.inner_digitPoint_eq_profileInner he hab hV,
    h.inner_digitPoint_eq_profileInner he ha hV,
    profileInner_add_right (h.isCompactlySupported_of_isSupportedIn he)]

namespace SplittingHoms

open IsDedekindDomain.HeightOneSpectrum

variable {Φ : SplittingHoms L Λ κ} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {n : ℕ} {γ : DigitProfile} {r r' u v : κ → DigitProfile}
  {W : SampleSpace → Λ} {x : X} [IsCentered x] [IsCentered y]

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

variable (X Φ 𝔭 n γ u) in

structure IsCentral : Prop where
  isPeriodSum : IsPeriodSum 𝔭.p n γ
  exists_add : ∃ (v : κ → DigitProfile) (s : ℝ≥0), u + v = s • (fun _ => γ) ∧
    ∀ {V : SampleSpace → Λ}, UniformMod (𝔭.p ^ n) V → 𝔭.PreservesInner (ζ u V) (ζ v V)

theorem _root_.FiltrationCone.IsPeriodSum.isCentral (h : IsPeriodSum 𝔭.p n γ) (s : ℝ≥0) :
    Φ.IsCentral X 𝔭 n γ (s • fun _ => γ) :=
  ⟨h, 0, s, add_zero _, fun _ => by simp [PreservesInner, digitPoint_zero]⟩

theorem _root_.FiltrationCone.IsPeriodSum.exists_isOpposite (h : IsPeriodSum 𝔭.p n γ)
    (hW : UniformMod (𝔭.p ^ n) W Z) (eq : u = s • fun _ => γ) :
    ∃ o', IsOpposite (red (ζ u W)) (red o') ∧
      ∀ {x r} [IsCentered x], DependsOnVar x Z → (∀ k, (r k).IsSupportedIn γ) →
        -profileInner r u ≤ ⟪x ∔ ζ r W, o'⟫ := by
  let A := coordMod Φ.basis (𝔭.p ^ n) ∘ W
  obtain ⟨_, T, f, joint : Uniform (pair A T), rfl⟩ :=
    (hW.uniform (ω := Φ.basis)).exists_eq_comp_of_independent hW.independent
  let o := info X T ∔ oppositeInfo X (pair A T)
  refine ⟨s • o, ?_, fun {x r _} hx hr => ?_⟩
  ·
    have reduced : red (ζ u W) = s • red (info X A) := by
      rw [eq, digitPoint_smul, 𝔭.red_smul, h.red_digitPoint hW]
    have opposite : IsOpposite (red (info X A)) (red o) := 𝔭.isOpposite_red_info joint
    rw [reduced, 𝔭.red_smul]
    exact opposite.smul s
  have acute : 0 ≤ ⟪x, o⟫ :=
    (hx.mono (.comp_left .rfl f)).inner_info_coneAdd_nonneg joint.snd.dependsOnFinite
  have cost : -profileMass r ≤ ⟪ζ r W, o⟫ := neg_profileMass_le_inner_info_coneAdd
    (h.isCompactlySupported_of_isSupportedIn hr) hW.dependsOnFinite joint.snd
  calc -profileInner r u = s * -profileMass r := by
        simp [eq, profileInner_smul_right, profileInner_eq_profileMass hr]
    _ ≤ s * (⟪x, o⟫ + ⟪ζ r W, o⟫) := by grw [← acute, ← cost, zero_add]
    _ ≤ s * ⟪x ∔ ζ r W, o⟫ := by
        simp only [inner_comm _ o]
        grw [inner_add_inner_le]
    _ = ⟪x ∔ ζ r W, s • o⟫ := (CatZeroCone.inner_smul_right ..).symm

namespace IsCentral

variable (h : Φ.IsCentral X 𝔭 n γ u)
include h

theorem isSupportedIn : ∀ k, (u k).IsSupportedIn γ :=
  let ⟨_, _, sum, _⟩ := h.exists_add
  h.isPeriodSum.isSupportedIn_of_le (sum.le.trans' (by simp))

variable (hW : UniformMod (𝔭.p ^ n) W Z)
include hW

theorem exists_isOpposite : ∃ z', IsOpposite (red (ζ u W)) (red z') ∧
    ∀ {x r} [IsCentered x], DependsOnVar x Z → (∀ k, (r k).IsSupportedIn γ) →
      Splits (ζ u W) z' (x ∔ ζ r W) ∧ ⟪x ∔ ζ r W, ζ u W⟫ = profileInner r u := by
  obtain ⟨v, s, sum, kept⟩ := h.exists_add
  have fills := h.isPeriodSum
  have under : ∀ k, ((u + v) k).IsSupportedIn γ := fills.isSupportedIn_of_le sum.le
  have on_u := h.isSupportedIn
  have on_v (k) : (v k).IsSupportedIn γ := (under k).of_le (by simp)
  obtain ⟨o', opposite, loss⟩ := fills.exists_isOpposite (X := X) hW sum
  have splits {e} (he : ∀ k, (e k).IsSupportedIn γ) : Splits (ζ (u + v) W) o' (ζ e W) := by
    have product : ⟪ζ e W, ζ (u + v) W⟫ = profileInner e (u + v) :=
      fills.inner_digitPoint_eq_profileInner he under hW
    have cost : -profileInner e (u + v) ≤ ⟪ζ e W, o'⟫ := by simpa using loss (.zero _) he
    exact (𝔭.isOpposite_of_red opposite).splits_of_nonneg (by linarith)
  have red_add : red (ζ u W) ∔ red (ζ v W) = red (ζ (u + v) W) := by
    rw [fills.digitPoint_add on_u on_v hW, (kept hW.unconditional).red_coneAdd]
  have reverse : IsOpposite (red (ζ u W)) (red (ζ v W ∔ o')) :=
    isOpposite_red_coneAdd opposite (splits on_u) (splits on_v) red_add
  refine ⟨_, reverse, fun {x r _} hx hr => ?_⟩
  have gain {e} (he : ∀ k, (e k).IsSupportedIn γ) : profileInner r e ≤ ⟪x ∔ ζ r W, ζ e W⟫ :=
    calc profileInner r e = 0 + ⟪ζ e W, ζ r W⟫ := by
          rw [zero_add, inner_comm, fills.inner_digitPoint_eq_profileInner hr he hW]
      _ ≤ ⟪ζ e W, x⟫ + ⟪ζ e W, ζ r W⟫ := by
          grw [← fills.inner_digitPoint_nonneg he hW
            (hx.isFinitelySupported hW.dependsOnFinite_right)]
      _ ≤ ⟪x ∔ ζ r W, ζ e W⟫ := by grw [inner_add_inner_le, inner_comm]
  set w := x ∔ ζ r W
  have upper : profileInner r u ≤ ⟪w, ζ u W⟫ := gain on_u
  have lower : -profileInner r u ≤ ⟪w, ζ v W ∔ o'⟫ :=
    calc _ = profileInner r v + -profileInner r (u + v) := by
          simp [profileInner_add_right (fills.isCompactlySupported_of_isSupportedIn hr)]
      _ ≤ ⟪w, ζ v W⟫ + ⟪w, o'⟫ := add_le_add (gain on_v) (loss hx hr)
      _ ≤ _ := inner_add_inner_le ..
  have line : IsOpposite (ζ u W) (ζ v W ∔ o') := 𝔭.isOpposite_of_red reverse
  have cancel : ⟪w, ζ u W⟫ + ⟪w, ζ v W ∔ o'⟫ ≤ 0 := line.inner_add_inner_nonpos w
  exact ⟨line.splits_of_nonneg (by linarith), by linarith⟩

theorem coneAdd_add (hx : DependsOnVar x Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    x ∔ ζ (r + u) W = x ∔ ζ r W ∔ ζ u W := by
  obtain ⟨z', opposite, splits⟩ := h.exists_isOpposite hW
  have first : Splits (ζ u W) z' x := by
    simpa [digitPoint_zero] using (splits hx isSupportedIn_zero).1
  have second : Splits (ζ u W) z' (ζ r W) := by simpa using (splits (.zero _) hr).1
  have both : Splits x (ζ r W) (ζ u W) :=
    first.of_isOpposite (𝔭.isOpposite_of_red opposite) second
  calc x ∔ ζ (r + u) W = x ∔ (ζ r W ∔ ζ u W) := by
        rw [h.isPeriodSum.digitPoint_add hr h.isSupportedIn hW]
    _ = _ := both.coneAdd_assoc.symm

theorem preservesInner_coneAdd (hx : DependsOnVar x Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    𝔭.PreservesInner (x ∔ ζ r W) (ζ u W) :=
  let ⟨_, opposite, splits⟩ := h.exists_isOpposite hW
  preservesInner_of_splits opposite (splits hx hr).1

theorem preservesInner (hr : ∀ k, (r k).IsSupportedIn γ) : 𝔭.PreservesInner (ζ r W) (ζ u W) := by
  simpa using h.preservesInner_coneAdd hW (.zero _) hr

theorem pairing_add {B : X → X → ℝ} (hB : 𝔭.IsLocalPairing B) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) (hr : ∀ k, (r k).IsSupportedIn γ) (hr' : ∀ k, (r' k).IsSupportedIn γ) :
    B (y ∔ ζ r' W) (x ∔ ζ (r + u) W) =
      B (y ∔ ζ r' W) (x ∔ ζ r W) + profileInner r' u := by
  obtain ⟨z', opposite, splits⟩ := h.exists_isOpposite hW
  obtain ⟨split, product⟩ := splits hy hr'
  rw [h.coneAdd_add hW hx hr, hB.apply_coneAdd opposite (splits hx hr).1 split, product]

theorem red_coneAdd_add (hx : DependsOnVar x Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    red (x ∔ ζ (r + u) W) = red (x ∔ ζ r W) ∔ red (ζ u W) := by
  rw [h.coneAdd_add hW hx hr, (h.preservesInner_coneAdd hW hx hr).red_coneAdd]

theorem inner_red_coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z)
    (hr : ∀ k, (r k).IsSupportedIn γ) :
    ⟪red (y ∔ ζ r W), red (x ∔ ζ u W)⟫ = ⟪red (y ∔ ζ r W), red x⟫ + profileInner r u := by
  simpa [digitPoint_zero] using
    h.pairing_add hW 𝔭.isLocalPairing_inner_red hx hy isSupportedIn_zero hr

theorem pairing_add_eq {B : X → X → ℝ} (hB : 𝔭.IsLocalPairing B) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    B y (x ∔ ζ (r + u) W) = B y (x ∔ ζ r W) := by
  simpa [digitPoint_zero] using h.pairing_add hW hB hx hy hr isSupportedIn_zero

theorem inner_red_coneAdd_eq (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    ⟪red y, red (x ∔ ζ u W)⟫ = ⟪red y, red x⟫ := by
  simpa [digitPoint_zero] using h.inner_red_coneAdd hW hx hy isSupportedIn_zero

end IsCentral

theorem _root_.FiltrationCone.IsPeriodSum.preservesInner_of_add {e}
    (fills : IsPeriodSum 𝔭.p n γ) (he : ∀ k, (e k).IsSupportedIn γ)
    (ha : ∀ k, (a k).IsSupportedIn γ) (hb : ∀ k, (b k).IsSupportedIn γ)
    (hV : UniformMod (𝔭.p ^ n) V)
    (kept : 𝔭.PreservesInner (ζ a V) (ζ b V)) (h : 𝔭.PreservesInner (ζ e V) (ζ (a + b) V)) :
    𝔭.PreservesInner (ζ e V) (ζ b V) := by
  refine le_of_add_le_add_left (a := ⟪ζ e V, ζ a V⟫) ?_
  calc ⟪ζ e V, ζ a V⟫ + ⟪red (ζ e V), red (ζ b V)⟫
    _ ≤ ⟪red (ζ e V), red (ζ a V) ∔ red (ζ b V)⟫ := by
        grw [𝔭.inner_le_inner_red (ζ e V), inner_add_inner_le]
    _ = ⟪ζ e V, ζ (a + b) V⟫ := by
        rw [← kept.red_coneAdd, ← fills.digitPoint_add ha hb hV, h.inner_red_eq]
    _ = ⟪ζ e V, ζ a V⟫ + ⟪ζ e V, ζ b V⟫ := by
        rw [fills.inner_digitPoint_add he ha hb hV, fills.inner_digitPoint_eq_profileInner he hb hV]

variable {g g' : κ → Profile}

local notation "𝛄" => fun _ : κ => γ
local notation "Central" g:max => IsCentral X Φ 𝔭 n γ (g • fun _ : κ => γ)

theorem isCentral_iff (fills : IsPeriodSum 𝔭.p n γ) : Central g ↔
    ∀ V r, UniformMod (𝔭.p ^ n) V → (∀ k, (r k).IsSupportedIn γ) →
      𝔭.PreservesInner (ζ r V) (ζ (g • 𝛄) V) := by
  refine ⟨fun h _ _ => h.preservesInner, fun kept => ?_⟩
  obtain ⟨s, le⟩ := Profile.exists_uniform_bound_of_finite g
  let v := (s • 1 - g) • 𝛄
  have sum : g • 𝛄 + v = s • 𝛄 := by
    ext k j μ : 3
    simp [v, ← add_mul, le]
  have under (k) : (v k).IsSupportedIn γ := (fills.isSupportedIn_of_le sum.le k).of_le (by simp)
  exact ⟨fills, v, s, sum, fun hV => (kept _ _ hV under).symm⟩

theorem IsCentral.add_iff (h : Central g') : Central (g + g') ↔ Central g := by
  have fills := h.isPeriodSum
  rw [isCentral_iff fills, isCentral_iff fills, add_smul]
  refine forall₄_congr fun V r hV under => ?_
  have on_g (k) : ((g • 𝛄) k).IsSupportedIn γ :=
    fun _ _ ne => fills.eq_one (right_ne_zero_of_mul ne)
  have before : ⟪ζ r V, ζ (g • 𝛄 + g' • 𝛄) V⟫ =
      ⟪ζ r V, ζ (g • 𝛄) V⟫ + profileInner r (g' • 𝛄) :=
    fills.inner_digitPoint_add under on_g h.isSupportedIn hV
  have after : ⟪red (ζ r V), red (ζ (g • 𝛄 + g' • 𝛄) V)⟫ =
      ⟪red (ζ r V), red (ζ (g • 𝛄) V)⟫ + profileInner r (g' • 𝛄) := by
    simpa using h.pairing_add hV 𝔭.isLocalPairing_inner_red (.zero _) (.zero _) on_g under
  simp only [PreservesInner, before, after, add_le_add_iff_right]

theorem IsCentral.smul (h : Central g) (c : ℝ≥0) : Central (c • g) := by
  refine (isCentral_iff h.isPeriodSum).2 fun V r hV under => ?_
  have kept : 𝔭.PreservesInner (ζ r V) (ζ (g • 𝛄) V) := h.preservesInner hV under
  rw [smul_assoc, digitPoint_smul]
  simp [PreservesInner, 𝔭.red_smul, CatZeroCone.inner_smul_right, kept.inner_red_eq]

theorem IsCentral.of_tendsto {δ : ℕ → κ → Profile} (h : ∀ i, Central (δ i))
    (le : ∀ i, δ i ≤ s • 1) (le' : g ≤ s • 1)
    (lim : ∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (g k μ))) : Central g := by
  have fills := (h 0).isPeriodSum
  refine (isCentral_iff fills).2 fun V r hV under => ?_
  have below {g : κ → Profile} (le : g ≤ s • 1) : g • 𝛄 ≤ s • 𝛄 :=
    fun k j μ => mul_le_mul_left ((le k μ).trans_eq (mul_one s)) _
  have limit : Tendsto (fun i => ζ (δ i • 𝛄) V) atTop (𝓝 (ζ (g • 𝛄) V)) :=
    (fills.hasFullNorm (fills.isSupportedIn_of_le le_rfl) hV).tendsto_digitPoint
      (below <| le ·) (below le') (lim.mono fun μ lim k j => (lim k).mul_const _)
  have closed : IsClosed {x : X | ⟪red (ζ r V), red x⟫ ≤ ⟪ζ r V, x⟫} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact closed.mem_of_tendsto limit (.of_forall fun i => (h i).preservesInner hV under)

end SplittingHoms

end FiltrationCone
