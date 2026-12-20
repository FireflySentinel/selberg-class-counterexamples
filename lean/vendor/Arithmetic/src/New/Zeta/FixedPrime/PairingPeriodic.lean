module

public import New.Zeta.FixedPrime.Orbits

@[expose] public section

open Function Set Discrete CatZeroCone NumberField ModP DigitProfile Module LatticeBox
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone.SplittingHoms

open IsDedekindDomain.HeightOneSpectrum

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ : Type} [CommRing Λ]
  [Fintype κ] {Φ : SplittingHoms L Λ κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {n r : ℕ} {s : ℝ≥0} {t : ℝ}
  {a b : κ → DigitProfile} {V : SampleSpace → Λ} {φ : Equiv.Perm κ} (ht : 0 < t)
include ht

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)

local notation "β(" y ", " x ")" => 𝔭.pairing.pair y x

local infix:50 " ∼ " => 𝔭.pairing.SamePairing

local notation "𝛉" n:max => fun _ : κ => window n t (𝔭.p * t)

namespace IsFrobenius

variable (h : Φ.IsFrobenius 𝔭 φ)
include h

theorem pairing_coneAdd_digitPoint_eq (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t)))
    {B : X → X → ℝ} (hB : 𝔭.IsLocalPairing B) {W α} {Z : SampleSpace → α} {x y} [IsCentered x]
    [IsCentered y] (hW : UniformMod (𝔭.p ^ n) W Z) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) : B y (x ∔ ζ b W) = B y x := by
  induction n generalizing b with
  | zero => simp [eq_zero_of_isSupportedIn inside, digitPoint_zero]
  | succ n ih =>
    obtain ⟨c, γ, lower, rfl⟩ := exists_eq_add_smul_window inside
    have central : Φ.IsCentral X 𝔭 (n + 1) (window (n + 1) t (𝔭.p * t)) (γ • 𝛉 (n + 1)) := by
      convert h.isCentral_smul_periodStack ht (n + 1) (n + 1) γ using 1 <;> ext <;>
        simp +contextual [periodStack_self, orbitExtension_apply, window_apply]
    calc B y (x ∔ ζ (c + γ • 𝛉 (n + 1)) W) = B y (x ∔ ζ c W) :=
          central.pairing_add_eq hW hB hx hy (fun k => (inside k).of_le (by simp))
      _ = B y x := ih lower (hW.pow_mono n.le_succ)

theorem samePairing_of_coneAdd_digitPoint
    (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t)))
    {W W' α} {Z : SampleSpace → α} {x x'} [IsCentered x] [IsCentered x']
    (hW : UniformMod (𝔭.p ^ n) W Z) (hW' : UniformMod (𝔭.p ^ n) W' Z)
    (hx : DependsOnVar x Z) (hx' : DependsOnVar x' Z) (same : x ∔ ζ b W ∼ x' ∔ ζ b W') :
    x ∼ x' := by
  have equal {y} [IsCentered y] (hy : DependsOnVar y Z) : β(y, x) = β(y, x') := by
    rw [← h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_pairing hW hx hy, same y,
      h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_pairing hW' hx' hy]
  have full (y : X) : ‖y‖ ^ 2 ≤ β(y, y) := by grw [← 𝔭.pairing.inner_le_pairing, inner_self]
  exact 𝔭.pairing.samePairing_of_norm_sq_le ((full x).trans_eq (equal hx))
    ((full x').trans_eq (equal hx').symm)

theorem inner_red_digitPoint_eq_zero (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t))) {W}
    (hW : UniformMod (𝔭.p ^ n) W V) : ⟪𝔭.red (ζ a V), 𝔭.red (ζ b W)⟫ = 0 := by
  simpa using h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_inner_red hW (.zero _)
    dependsOnVar_digitPoint_comp

theorem pairing_mono (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t))) {γ}
    (fills : IsPeriodSum 𝔭.p n γ) (under : ∀ k, (a k).IsSupportedIn γ) (le : b ≤ a)
    (hV : UniformMod (𝔭.p ^ n) V) {y : X} [IsCentered y] (hy : IsFinitelySupported y) :
    β(y, ζ b V) ≤ β(y, ζ a V) := by
  obtain ⟨I, hI⟩ := id hy
  obtain ⟨S, hS, fresh⟩ :=
    (hV.dependsOnFinite.prodMk (dependsOnFinite_pattern I)).exists_uniformMod (𝔭.p ^ n) Φ.basis
  obtain ⟨s, a_le⟩ := exists_le_smul_of_isSupportedIn under
  set c := s • fun _ : κ => γ
  have central : Φ.IsCentral X 𝔭 _ γ c := fills.isCentral s
  have b_under (k) : (b k).IsSupportedIn γ := (under k).of_le (le k)
  have c_under := central.isSupportedIn
  have sum_under (k) : ((b + c) k).IsSupportedIn γ := (b_under k).add (c_under k)
  let W := V - S
  have V_given : UniformMod _ V S := hV.of_independent fresh.of_pair_left.symm
  have W_given : UniformMod _ W S := V_given.sub .rfl
  have kept : 𝔭.PreservesInner (ζ a S) (ζ b V) :=
    (h.inner_red_digitPoint_eq_zero ht inside V_given).trans_le
      (fills.inner_digitPoint_nonneg under hS
        (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite))
  have kept' : 𝔭.PreservesInner (ζ a S ∔ ζ b W) (ζ c W) :=
    central.preservesInner_coneAdd W_given dependsOnVar_digitPoint_comp b_under
  have hidden : UniformMod _ W (pair V (pattern I)) :=
    hS.sub_left (factorsThrough_pair_left ..)
  have on_V : DependsOnVar (ζ a V) (pair V (pattern I)) := dependsOnVar_digitPoint_comp.pair_left _
  calc β(y, ζ b V) ≤ β(y, ζ b V ∔ ζ a S) :=
        kept.symm.pairing_le_pairing_coneAdd (fills.inner_digitPoint_nonneg under hS hy)
    _ = β(y, ζ a S ∔ ζ b W) := by
        rw [coneAdd_comm (ζ a S), ← fills.digitPoint_add_coneAdd under le (hS.prodMk W_given .rfl),
          sub_add_cancel]
    _ ≤ β(y, ζ a S ∔ ζ b W ∔ ζ c W) :=
        kept'.pairing_le_pairing_coneAdd (fills.inner_digitPoint_nonneg c_under W_given hy)
    _ = β(y, ζ a V ∔ ζ (b + c) W) := by
        rw [← central.coneAdd_add W_given dependsOnVar_digitPoint_comp b_under,
          ← fills.digitPoint_add_coneAdd sum_under (a_le.trans (by simp))
            (hS.prodMk W_given .rfl).swap, add_sub_cancel]
    _ = β(y, ζ a V) := by
        rw [central.pairing_add_eq hidden 𝔭.isLocalPairing_pairing on_V (hI.pair_right V) b_under,
          h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_pairing hidden on_V
            (hI.pair_right V)]

section Small

variable (small : a ≤ stairs 𝔭.p n t) (hV : UniformMod (𝔭.p ^ n) V)
include small hV

theorem samePairing_add_smul {T} (hT : DependsOnFinite T) : ζ a V ∼ ζ a (V + 𝔭.p ^ n • T) := by
  induction n generalizing a V with
  | zero =>
    simp [eq_zero_of_isSupportedIn (isSupportedIn_of_le_stairs small), digitPoint_zero,
      BusemannPairing.SamePairing]
  | succ n periodic =>
  obtain ⟨b, lower, steps, gaps⟩ := exists_interlaced_le_stairs small
  have inside := isSupportedIn_of_le_stairs small
  have inside' := isSupportedIn_of_le_stairs lower
  set V' := V + 𝔭.p ^ (n + 1) • T
  obtain ⟨Y, hY, fresh⟩ := (hV.dependsOnFinite.prodMk hT).exists_uniformMod (𝔭.p ^ (n + 1)) Φ.basis
  let Y' := Y + 𝔭.p ^ n • T
  let G := V - 𝔭.p • Y
  have G_eq : V' - 𝔭.p • Y' = G := by
    simp only [V', Y', G, pow_succ]
    module
  have on_V := factorsThrough_pair_left V T
  have on_T := factorsThrough_pair_right V T
  have on_V' : V'.FactorsThrough (pair V T) := fun _ _ eq => by simp [V', on_V eq, on_T eq]
  have hY' : UniformMod _ Y' (pair V T) := hY.add (on_T.comp_left _)
  have shear : ζ a G ∔ ζ b Y ∼ ζ a V ∔ ζ b Y :=
    samePairing_shear ht inside steps gaps (hV.prodMk hY on_V)
  have shear' : ζ a G ∔ ζ b Y' ∼ ζ a V' ∔ ζ b Y' :=
    G_eq ▸ samePairing_shear ht inside steps gaps ((hV.add_smul_self hT).prodMk hY' on_V')
  have same : ζ b Y ∼ ζ b Y' := periodic lower (hY.unconditional.pow_mono n.le_succ)
  have hG : UniformMod _ G Y :=
    (hV.of_independent fresh.of_pair_left.symm).sub (.comp_left .rfl _)
  have nonpos : β(ζ a G, ζ b Y) ≤ 0 := by
    grw [𝔭.pairing_le_inner_red, inner_comm, h.inner_red_digitPoint_eq_zero ht inside hG]
  have nonneg {U} (hU : DependsOnFinite U) : 0 ≤ ⟪ζ a G, ζ b U⟫ :=
    (isPeriodSum_period 𝔭.prime_p ht _).inner_digitPoint_nonneg inside hG
      (dependsOnVar_digitPoint_comp.isFinitelySupported hU)
  have added : ζ b Y ∔ ζ a G ∼ ζ b Y' ∔ ζ a G :=
    same.coneAdd (nonpos.trans (nonneg hY.dependsOnFinite))
      (by grw [← same _, nonpos, nonneg hY'.dependsOnFinite])
  refine h.samePairing_of_coneAdd_digitPoint ht inside' (hY.pow_mono n.le_succ)
    (hY'.pow_mono n.le_succ) (dependsOnVar_digitPoint_comp.mono on_V)
    (dependsOnVar_digitPoint_comp.mono on_V') ?_
  calc ζ a V ∔ ζ b Y
    _ ∼ ζ a G ∔ ζ b Y := shear.symm
    _ ∼ ζ a G ∔ ζ b Y' := by simpa only [coneAdd_comm (ζ a G)] using added
    _ ∼ ζ a V' ∔ ζ b Y' := shear'

theorem samePairing_boxRep :
    ζ a V ∼ ζ a (boxRep Φ.basis ∘ coordMod Φ.basis (𝔭.p ^ n) ∘ V) := fun y => by
  rw [h.samePairing_add_smul ht small (uniformMod_boxRep _ hV.uniform hV.independent)
    (hV.dependsOnFinite.comp (boxDiv Φ.basis _)) y, boxRep_add_smul_boxDiv_comp]

end Small

theorem inner_digitPoint_le_pairing_info {R : ℕ} {top : ℝ≥0}
    (hV : UniformMod (𝔭.p ^ (R + r)) V) (hs : R * top ≤ s) {y : X} [IsCentered y]
    (hy : IsFinitelySupported y) : ⟪y, ζ (((R : ℝ≥0) • Profile.ramp top) • 𝛉 r) V⟫ ≤
      β(y, s • info X (coordMod Φ.basis (𝔭.p ^ (R + r)) ∘ V)) := by
  set n := R + r
  set b := ((R : ℝ≥0) • Profile.ramp top) • 𝛉 r
  let A := boxRep Φ.basis ∘ coordMod Φ.basis (𝔭.p ^ n) ∘ V
  have small : b ≤ stairs 𝔭.p n t := fun k => le_def.2 fun j μ => by
    by_cases mem : j < r ∧ μ ∈ Ioc t (𝔭.p * t)
    · simpa [b, window_apply, stairs_apply, mem, -mem_Ioc] using!
        mul_le_mul' (Nat.cast_le.2 (show R ≤ n - j by omega)) (min_le_left μ.toNNReal top)
    · simp [b, window_apply, mem, -mem_Ioc]
  have inside := isSupportedIn_of_le_stairs small
  have above : b ≤ s • 𝛉 n := fun k => (inside k).le_smul fun j μ =>
    mul_le_mul' (hs.trans' (mul_le_mul_right (min_le_right ..) _)) (window_le_one _ _ _ j μ)
  have fills := isPeriodSum_period 𝔭.prime_p ht n
  calc ⟪y, ζ b V⟫ ≤ β(y, ζ b V) := 𝔭.pairing.inner_le_pairing ..
    _ = β(y, ζ b A) := h.samePairing_boxRep ht small hV y
    _ ≤ β(y, ζ (s • 𝛉 n) A) := h.pairing_mono ht inside fills
        (fills.isSupportedIn_of_le le_rfl) above (uniformMod_boxRep _ hV.uniform hV.independent) hy
    _ = _ := by rw [digitPoint_smul, fills.digitPoint_eq_info hV.uniform]

theorem mul_lebesgueWeight_le_pairing_info (hV : UniformMod (𝔭.p ^ n) V) {t' : ℝ≥0}
    (inside : ∀ k, (a k).IsSupportedIn (window r t t'))
    (short : t' ≤ 𝔭.p * t) (hr : r ≤ n) (hs : n * t' ≤ s) :
    (n - r) * ∑ k, lebesgueWeight (a k) ≤
      β(ζ a V, s • info X (coordMod Φ.basis (𝔭.p ^ n) ∘ V)) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let e := Profile.ramp t' • 𝛉 r
  let b := ((R : ℝ≥0) • Profile.ramp t') • 𝛉 r
  have value (k j μ) (ne : a k j μ ≠ 0) : (e k j μ : ℝ) = μ := by
    have one : window r t (𝔭.p * t) j μ = 1 :=
      (inside k).mono le_rfl le_rfl short ne
    simpa [e, one] using (inside k).ramp_eq ht j μ ne
  calc _ = R * profileInner a e := by
        simp [profileInner, fun k => logInner_eq_lebesgueWeight (value k)]
    _ = profileInner a b := by simp [b, e, profileInner_smul_right]
    _ = ⟪ζ a V, ζ b V⟫ := ((isPeriodSum_period 𝔭.prime_p ht _).inner_digitPoint_eq_profileInner
        (fun k => (inside k).mono hr le_rfl short)
        (fun _ => isSupportedIn_smul_window hr _) hV).symm
    _ ≤ _ := h.inner_digitPoint_le_pairing_info ht hV (by grw [← hs, ← R.le_add_right r])
        (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite)

end IsFrobenius

end FiltrationCone.SplittingHoms
