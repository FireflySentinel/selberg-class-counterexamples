module

public import New.Zeta.HeightUpperBound.Tree.Clip
public import New.Zeta.HeightUpperBound.Tree.Step
public import New.Zeta.HeightUpperBound.Tree.FourLines
public import New.Zeta.HeightUpperBound.Tree.Instability

@[expose] public section

open Function Set MeasureTheory Discrete CatZeroCone NumberField ModP ParabolicBundle
  FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι Δ : Type} [Fintype ι]
  [DecidableEq ι] {t : ℕ}

variable {S : HeightBoundParameters L} {r : ℕ → ℝ≥0}

section Pairs

variable {κ : Type} (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L)

abbrev onBoth : (κ ⊕ κ → 𝓞 L) ≃ₗ[𝓞 L] κ ⊕ κ → 𝓞 L :=
  .sumArrowLequivProdArrow .. ≪≫ₗ g.prodCongr g ≪≫ₗ .symm (.sumArrowLequivProdArrow ..)

theorem factorsThrough_linearForm [Finite κ] (Z : Δ → κ ⊕ κ → ℤ) (v) :
    (linearForm v ∘ onBoth g ∘ intCoordinates L _ ∘ Z).FactorsThrough (linearForm v ∘ Z) := by
  let h := g.toAddMonoidHom.comp (intCoordinates L κ).hom.toAddMonoidHom
  have form_eq : ∀ v, linearForm v ∘ onBoth g ∘ intCoordinates L _ ∘ Z = h ∘ linearForm v ∘ Z
    | none | some 0 => rfl
    | some 1 => funext fun d => (h.map_add (linearForm (some 0) (Z d)) (linearForm none (Z d))).symm
    | some 2 => funext fun d => (h.map_sub (linearForm (some 0) (Z d)) (linearForm none (Z d))).symm
  exact form_eq v ▸ .comp_left .rfl h

end Pairs

variable (S r) in

inductive HeightBoundParameters.IsTree : ℕ → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ},
    CenteredFamily X (κ → ZMod (S.Q ^ l)) → Prop
  | zero {κ} [Fintype κ] [DecidableEq κ] {l} : IsTree 0 (κ := κ) (l := l) 0
  | succ {t κ} [Fintype κ] [DecidableEq κ] {l x} : IsTree t (κ := κ) (l := l + 1) x →
      IsTree (t + 1) (clipped (S.step (r t) x) (S.Q ^ l))

variable (X S r t) in

theorem HeightBoundParameters.exists_isTree (l K : ℕ) : ∃ (κ : Type) (_ : Fintype κ)
    (_ : DecidableEq κ) (x : CenteredFamily X (κ → ZMod (S.Q ^ l))),
      card κ = 2 ^ t * K ∧ S.IsTree r t x := by
  induction t generalizing l with
  | zero => exact ⟨Fin K, inferInstance, inferInstance, 0, by simp, .zero⟩
  | succ t ih =>
    obtain ⟨κ, _, _, x, card_eq, tree⟩ := ih (l + 1)
    exact ⟨_, _, _, _, by grind [Fintype.card_sum], tree.succ⟩

variable {q : ℕ} [NeZero q]

variable (S) in

abbrev HeightBoundParameters.stepCoords (g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L) :
    (ι ⊕ ι → 𝓞 L) ≃ₗ[𝓞 L] ι ⊕ ι → 𝓞 L :=
  onBoth g ≪≫ₗ taylorCoordsAt S.I

abbrev partnerComplement (v : Option (Fin 3)) : Option (Fin 3) :=
  v.elim (some 0) ![none, some 1, some 2]

variable {k x e : ℝ≥0}

omit [DecidableEq ι] in

theorem traded_eq {n : Option (Fin 3) → CenteredFamily X (ι ⊕ ι → ZMod q)} {n₁}
    (axes : ∀ v, n (partner v) = onPartner n₁ v) (y v) :
    onAxes (max x e) (min x e) v • n v ∔
        (onAxes (e - x) (x - e) v • n (partnerComplement v) ∔ (2⁻¹ : ℝ≥0) • onPartner y v) =
      x • n v ∔ (2⁻¹ : ℝ≥0) • onPartner y v ∔ onAxes (e - x) 0 v • (n (some 0) ∔ n none) := by
  rw [← add_tsub_eq_max]
  set p := e - x
  have raised : (x + p) • n₁.prod 0 ∔ (p • .prod 0 n₁ ∔ (2⁻¹ : ℝ≥0) • y.prod 0) =
      x • n₁.prod 0 ∔ (2⁻¹ : ℝ≥0) • y.prod 0 ∔ p • (.prod 0 n₁ ∔ n₁.prod 0) := by
    simp [CenteredFamily.smul_prod, CenteredFamily.prod_add_prod, coneAdd_comm (_ • n₁),
      coneAdd_smul_coneAdd_smul]
  have on_axis (v w) (both : Bijective fun Z : ι ⊕ ι → ZMod q =>
      (linearForm (partner v) Z, linearForm (partner w) Z)) :
      (x + p) • n (partner v) ∔ (p • n (partner w) ∔ (2⁻¹ : ℝ≥0) • onPartner y v) =
        x • n (partner v) ∔ (2⁻¹ : ℝ≥0) • onPartner y v ∔ p • (n (partner w) ∔ n (partner v)) := by
    simpa [axes, CenteredFamily.prod, CenteredFamily.comap_comap] using!
      congr(CenteredFamily.comap $raised _ (.of_bijective both))
  fin_cases v
  ·
    exact on_axis none (some 0) (bijective_linearForms 0)
  ·
    rw [coneAdd_comm (n (some 0))]
    exact on_axis (some 0) none (Prod.swap_bijective.comp (bijective_linearForms 0))
  all_goals simp [coneAdd_comm (_ • n _), coneAdd_smul_coneAdd_smul, tsub_add_min]

namespace HeightBoundParameters

variable (g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L) (y : CenteredFamily X (ι → ZMod q))

local notation "ω" => roof S
local notation "U" => onBoth g ∘ cubePoint S (ι ⊕ ι) 8
local notation "V" => onBoth g ∘ intCoordinates L _ ∘ leastResidue (q := q)
local notation "ζ" v:max => digitFamily X (fun _ => ω) (linearForm v ∘ U)
local notation "line" v:max =>
  CenteredFamily.prod (ζ v) (k • infoComp X (linearForm v ∘ leastResidue (κ := ι ⊕ ι) (q := q)))
local notation "old" v:max => CenteredFamily.prod (ζ (partner v)) (onPartner y v)
local notation "traded" => fun v => onAxes (max x e) (min x e) v • line v ∔
  (onAxes (e - x) (x - e) v • line (partnerComplement v) ∔ (2⁻¹ : ℝ≥0) • old v)

omit [DecidableEq ι] in
variable (S X) in

theorem hasIsometricDigits_onBoth : HasIsometricDigits X S.roofBox U :=
  (S.hasIsometricDigits_cubePoint _ 8 X).linearEquiv_comp _

theorem fibre_traded : S.fibre traded =
    .prod ((2 * max x e + 1) • digitFamily X (fun _ => ω) U)
      (S.step (x * k) y ∔ (2 * max x e * k) • 1) := by
  have chart := S.hasIsometricDigits_onBoth X g
  let f (v) := k • infoComp X (linearForm v ∘ leastResidue (κ := ι ⊕ ι) (q := q))
  have on_U (v) :
      ζ (partner v) = onPartner (digitFamily X (fun _ => ω) (g ∘ S.cubePoint ι 8)) v := by
    rw [onPartner, digitFamily_comap]
    fin_cases v <;> rfl
  have on_V (v) : f (partner v) = onPartner (k • 1) v := by
    rw [onPartner, CenteredFamily.comap_smul, one_comap,
      ← infoComp_comp_of_injective (LatticeBox.boxRep_injective (Pi.basisFun ℤ ι) q)]
    fin_cases v <;> rfl
  have sum_U : ζ (some 0) ∔ ζ none = digitFamily X (fun _ => ω) U := by
    rw [chart.digitFamily_linearForm_coneAdd (fun _ => S.isSupportedIn_roof)
      (Option.some_ne_none 0), Sum.elim_lam_const_lam_const]
  have both := bijective_linearForms (κ := ι) (R := ZMod q) 0
  have sum_V := calc f (some 0) ∔ f none
    _ = .comap (.prod (k • 1) (k • 1)) _ (.of_bijective both) := by
        simp only [CenteredFamily.prod, CenteredFamily.comap_add, CenteredFamily.comap_comap]
        exact (coneAdd_comm ..).trans congr($(on_V none) ∔ $(on_V (some 0)))
    _ = k • 1 := by
        rw [CenteredFamily.prod_smul_one, CenteredFamily.comap_smul,
          CenteredFamily.comap_one _ both]
  let p := e - x
  let c := onAxes p 0
  have total : ∑ v, c v = 2 * p := by simp [c, Fin.sum_univ_three, two_mul]
  simp only [CenteredFamily.smul_prod, CenteredFamily.prod_add_prod, S.fibre_prod]
  congr 1
  ·
    calc _ = S.fibre fun v =>
            x • ζ v ∔ (2⁻¹ : ℝ≥0) • ζ (partner v) ∔ c v • (ζ (some 0) ∔ ζ none) := by
          simp only [on_U, traded_eq (n := fun v => ζ v) on_U, c, p]
      _ = (2 * max x e + 1) • digitFamily X (fun _ => ω) U := by
          rw [sum_U, fibre_eq chart, total, add_right_comm, ← mul_add, add_tsub_eq_max]
  ·
    calc _ = S.fibre fun v => x • f v ∔ (2⁻¹ : ℝ≥0) • onPartner y v ∔ (c v * k) • 1 := by
          simp only [mul_smul, ← sum_V, ← traded_eq on_V, c, p, f]
      _ = S.step (x * k) y ∔ (2 * (x * k)) • 1 ∔ (2 * p * k) • 1 := by
          simp only [f, smul_smul]
          rw [S.fibre_coneAdd_smul_one, S.fibre_markedPointFamily, ← Finset.sum_mul, total]
      _ = _ := by
          rw [coneAdd_smul_coneAdd_smul, ← mul_assoc, ← add_mul, ← mul_add, add_tsub_eq_max]

local notation "B" b:max => profileInner b fun _ => ω
local notation "M" b:max => missed S b y g
local notation "W" => U ∘ Prod.fst + V ∘ Prod.snd

theorem inner_old (v b) : ⟪old v, digitFamily X b (linearForm (partner v) ∘ W)⟫ = B b - M b := by
  have balanced {R : Type} [AddCommGroup R] := isBalanced_linearForm (κ := ι) (R := R) (partner v)
  rw [missed, missedMass, sub_sub_cancel,
    ← CenteredFamily.inner_comap _ _ _ (balanced.prodMap balanced)]
  simp only [CenteredFamily.prod, CenteredFamily.comap_add, CenteredFamily.comap_comap,
    digitFamily_comap]
  fin_cases v <;> rfl

variable {a c : ι → DigitProfile} (ha : ∀ i, (a i).IsSupportedIn S.roofBox)
  (low : ∀ i j μ, a i j μ ≠ 0 → S.roof j μ ≤ k)
include ha

local notation "z" s:max => digitFamily X (Sum.elim a c) (taylorCoordsAt s ∘ W)

theorem le_inner_old (c_le : c ≤ a) (v s) : B c - M c ≤ ⟪old v, z s⟫ := by
  have chart := (S.hasIsometricDigits_onBoth X g).add V
  have hc (i) := (ha i).of_le (c_le i)
  obtain ⟨w, ne⟩ := exists_ne (partner v)
  calc _ = ⟪0, digitFamily X c (linearForm w ∘ W)⟫ +
          ⟪old v, digitFamily X c (linearForm (partner v) ∘ W)⟫ := by simp [← inner_old g y v]
    _ ≤ ⟪0 ∔ old v, digitFamily X (Sum.elim c c) (taylorCoordsAt s ∘ W)⟫ :=
        chart.inner_add_inner_le_taylorCoordsAt hc ne ..
    _ ≤ _ := by
        rw [zero_coneAdd]
        exact (chart.linearEquiv_comp _).inner_digitFamily_mono (Sum.rec ha hc)
          (by simpa using c_le) _

omit ha in

theorem absorbsDigits_line (v) : AbsorbsDigits (ω ⊓ k • 1) (linearForm v ∘ W) (line v) := by
  have chart := S.hasIsometricDigits_onBoth X g
  have on_U : AbsorbsDigits (ω ⊓ k • 1) (linearForm v ∘ U) (ζ v) :=
    chart.linearForm_comp.absorbsDigits S.isSupportedIn_roof fun _ _ => min_le_left ..
  simpa only [map_comp_add] using! on_U.prod
    (absorbsDigits_infoComp (fun _ _ => min_le_right ..) (factorsThrough_linearForm g _ v))

include low

theorem le_inner_line_coneAdd_old (c_le : c ≤ a) {w} (v s) (ne : w ≠ partner v) :
    B c + (B a - M a) ≤ ⟪line w ∔ old v, z s⟫ := by
  have chart := S.hasIsometricDigits_onBoth X g
  have hω := S.isSupportedIn_roof
  let T := taylorCoordsAt (κ := ι) s
  let P (b) := ⟪line w ∔ old v, digitFamily X (Sum.elim a b) (T ∘ W)⟫
  let y' := k • infoComp X (linearForm w ∘ leastResidue) ∔ onPartner y v
  let N (b) := missedMass ω (Sum.elim a b) (T ∘ U) (T ∘ V) y'
  have lines : line w ∔ old v = .prod (digitFamily X (fun _ => ω) U) y' := by
    rw [CenteredFamily.prod_add_prod, chart.digitFamily_linearForm_coneAdd (fun _ => hω) ne,
      Sum.elim_lam_const_lam_const]
  have unseen (b) : N b = B a + B b - P b := by
    simp [N, P, lines, missedMass_comp, profileInner]
  have lowered : N c ≤ N a :=
    (chart.linearEquiv_comp T).missedMass_mono (Sum.rec ha ha) hω (by simpa using c_le)
  have on_line := calc B a
    _ = profileInner a fun _ => ω ⊓ k • 1 := (profileInner_roof_inf low le_rfl).symm
    _ ≤ ⟪line w, digitFamily X a (linearForm w ∘ W)⟫ :=
        (chart.add V).linearForm_comp.profileInner_le_inner ha (absorbsDigits_line g w)
  have both := calc B a + (B a - M a)
    _ ≤ ⟪line w, digitFamily X a (linearForm w ∘ W)⟫ +
          ⟪old v, digitFamily X a (linearForm (partner v) ∘ W)⟫ := by grw [inner_old, ← on_line]
    _ ≤ P a := (chart.add V).inner_add_inner_le_taylorCoordsAt ha ne ..
  have equal_weights : N a ≤ M a := by linarith [unseen a]
  calc B c + (B a - M a) ≤ B c + (B a - N c) := by grw [lowered, equal_weights]
    _ = P c := by linarith [unseen c]

variable (interlaced : ∀ i, Interlaced (a i) (c i))
include interlaced

theorem missedMass_traded_le {T : ℝ≥0} (sum_eq : 2 * |(x : ℝ) - e| + T = 1)
    {m : ℕ} (odd : a ≠ c → e = 2 * m + 1) :
    missedMass ((2 * max x e + 1) • ω) (Sum.elim a c) (taylorCoordsAt S.I ∘ U)
      (taylorCoordsAt S.I ∘ V) (S.step (x * k) y ∔ (2 * max x e * k) • 1) ≤
        (1 - T) * M a + (1 + T) * M c := by
  suffices (2 * max x e + 1 : ℝ≥0) * (B a + B c) - ((1 - T) * M a + (1 + T) * M c) ≤
      ⟪z S.I, S.fibre traded⟫ by
    rwa [missedMass_comp, ← Pi.smul_def, digitFamily_smul, ← fibre_traded g y,
      profileInner_smul_right, sub_le_comm, inner_comm,
      show B (Sum.elim a c) = B a + B c from Fintype.sum_sum_type _]
  have c_le (i) := (interlaced i).le
  set p := e - x
  set p' := x - e
  have gap : max x e = min x e + p' + p := by
    rw [add_comm _ p', tsub_add_min, add_tsub_eq_max]
  rify at gap
  replace sum_eq : (2 * (p' + p) + T : ℝ) = 1 := by
    linarith [max_sub_min_eq_abs' (x : ℝ) e]
  let τ := onAxes p p'
  let σ (v) := onAxes p' p v + T / 2
  have half (v) : τ v + σ v = 2⁻¹ := by
    rify
    fin_cases v <;> simp [τ, σ] <;> linarith
  let β (v) : ℝ := τ v * (B c + (B a - M a)) + σ v * (B c - M c)
  have sees (v) (s : 𝓞 L) := calc β v
    _ ≤ ⟪z s, τ v • (line (partnerComplement v) ∔ old v)⟫ + ⟪z s, σ v • old v⟫ := by
        simp only [CatZeroCone.inner_smul_left, inner_comm (z s)]
        grw [← le_inner_line_coneAdd_old g y ha low c_le v s (by decide +revert),
          ← le_inner_old g y ha c_le]
    _ ≤ ⟪z s, τ v • line (partnerComplement v) ∔ (2⁻¹ : ℝ≥0) • old v⟫ := by
        grw [inner_add_inner_le, smul_coneAdd, coneAdd_smul_coneAdd_smul, half]
  let w := onAxes (max x e) (min x e)
  calc _ = ∑ v, (w v * B c + β v) + (2 * min x e + 1) * (B a - B c) := by
        simp [w, β, τ, σ, Fin.sum_univ_three, gap, eq_sub_of_add_eq' sum_eq]
        ring
    _ = ∑ v, (w v * B c + β v) + (∑ v, min (w v) (2 * m + 1) - (4 * m + 1)) * (B a - B c) := by
        obtain rfl | ne := eq_or_ne a c
        · simp
        · simp [w, Fin.sum_univ_three, odd ne, -mul_eq_mul_right_iff]
          ring
    _ ≤ ⟪z S.I, S.fibre traded⟫ := le_inner_fibre ((S.hasIsometricDigits_onBoth X g).add V) ha low
          interlaced m w (absorbsDigits_line g) sees

omit low in

theorem missed_step_le {ε : ℝ≥0}
    (near : ∀ i j μ, a i j μ ≠ 0 → k ∈ Icc (ω j μ) ((1 + ε) * ω j μ))
    (stable : tent x = 0 → a = c) (q' : ℕ) [NeZero q'] :
    S.missed (Sum.elim a c) (clipped (S.step (x * k) y) q') (S.stepCoords g) ≤
      (1 - tent x) * M a + (1 + tent x) * M c + (2 * x + 1) * (ε * B (Sum.elim a c)) := by
  set b := Sum.elim a c
  obtain ⟨m, e, sum_eq, odd⟩ := exists_trade x
  let T := taylorCoordsAt (κ := ι) (.some S.I)
  have chart := (S.hasIsometricDigits_onBoth X g).linearEquiv_comp T
  have hb : ∀ i, (b i).IsSupportedIn _ := Sum.rec ha fun i => (ha i).of_le (interlaced i).le
  let θ := 2 * max x e
  let y' := S.step (x * k) y
  let N (v y) := missedMass (X := X) v b (T ∘ U) (T ∘ V) y
  have tested : N ((θ + 1) • ω) (y' ∔ (θ * k) • 1) ≤ (1 - tent x) * M a + (1 + tent x) * M c :=
    missedMass_traded_le g y ha (near · · · · |>.1) interlaced sum_eq (odd ∘ mt stable)
  have θ_le : (θ : ℝ) ≤ 2 * x + 1 := by
    rify [θ]
    grind [(tent x).coe_nonneg]
  calc _ ≤ N ω y' := missed_clipped_le hb (S.stepCoords g)
    _ ≤ N ((θ + 1) • ω) (y' ∔ (θ * k) • 1) + θ * (ε * B b) :=
        chart.missedMass_le_add_smul_one hb S.isSupportedIn_roof <| Sum.rec near fun i j μ ne =>
          near i j μ (ne_bot_of_le_ne_bot ne ((interlaced i).le j μ))
    _ ≤ _ := by
        grw [tested, θ_le]
        exact mul_nonneg ε.2 (profileInner_nonneg ..)

end HeightBoundParameters

end HeightUpperBound
