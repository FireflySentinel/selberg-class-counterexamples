module

public import New.Lift.Pencil.Conditions
public import New.Lift.DigitPoint.ParabolicDegree
public import New.Lift.Height.Lipschitz

@[expose] public section

open NumberField Discrete CatZeroCone ModP DigitProfile ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace House

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : SpectralMeasure.PolynomialCoords κ} {a : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {ε r t Λ χ R e : ℝ≥0} {N m n : ℕ} {d : ℝ} {T : List (OnePoint (𝓞 F))}

@[simp] theorem nnnorm_natCast (k : ℕ) : ‖(k : 𝓞 F)‖₊ = k := by simp [← NNReal.coe_inj, house]

section CheapestLift

variable {τ : A.LimitFiltrationModP} {x : A}

local notation "H" => @lipschitzHeight _ _ _ _

variable (χ Λ τ) in

noncomputable def cheapestLift : A :=
  gradientOn (EntropyCone.centered A) fun w => ⟪τ, A.reduce w⟫ - χ * H Λ w

local notation "y" => cheapestLift Λ χ τ

theorem inner_reduce_sub_le (w : A) : ⟪τ, A.reduce w⟫ - χ * H Λ w ≤ ‖τ‖ * ‖w‖ := by
  grw [← lipschitzHeight_nonneg, mul_zero, sub_zero, inner_le_norm_mul_norm,
    A.isConeEmbedding_reduce.norm_map]

theorem isGradientOn_cheapestLift :
    IsGradientOn (EntropyCone.centered A) (fun w => ⟪τ, A.reduce w⟫ - χ * H Λ w) y := by
  have embeds := A.isConeEmbedding_reduce
  have := embeds.isometry.continuous
  refine EntropyCone.isSubcone_centered.isGradientOn_gradientOn (by fun_prop) inner_reduce_sub_le
    (fun t w => ?homogeneous) fun w w' => ?superadditive
  case homogeneous =>
    simp only [embeds.map_smul, CatZeroCone.inner_smul_right, lipschitzHeight_smul]
    ring
  case superadditive =>
    grw [lipschitzHeight_coneAdd_le, embeds.map_coneAdd, ← inner_add_inner_le]
    exact le_of_eq (by ring)

instance : IsCentered y := ⟨isGradientOn_cheapestLift.mem⟩

theorem norm_cheapestLift_le : ‖y‖ ≤ ‖τ‖ :=
  isGradientOn_cheapestLift.norm_le (inner_reduce_sub_le y) (CatZeroCone.norm_nonneg τ)

end CheapestLift

theorem cheapestLift_zero : cheapestLift Λ 0 (A.limitDigitFiltration a W) = A.digitPoint a W := by
  simp only [cheapestLift, NNReal.coe_zero, zero_mul, sub_zero]
  exact IsGradientOn.gradientOn_eq
    { mem := IsCentered.mem
      le_inner w mem := have := IsCentered.mk mem
        A.inner_limitDigitFiltration_le_inner_digitPoint w
      norm_sq_le := A.inner_reduce_digitPoint.ge }

variable (P a W ε Λ χ) in

structure IsPricedCondition (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) : Prop where
  condition : IsLocalDegreeCondition P a W s (b + χ * lipschitzHeight Λ z) z ε
  centered : IsCentered z

variable (P a W ε Λ χ R e T) in

structure IsLightCondition (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) : Prop
    extends IsPricedCondition P a W ε Λ χ s z (b - e) where
  mem : s ∈ T
  short : ‖z‖ ≤ R

theorem IsLightCondition.card_le_and_sum_norm_le {C : Type} [Fintype C] {s b : C → _} {z : C → A}
    (tests : ∀ w, IsLightCondition P a W ε Λ χ R e T (s w) (z w) (b w)) (apart : s.Injective)
    (few : T.length ≤ n) : (Fintype.card C : ℝ) ≤ n ∧ ∑ w, ‖z w‖ ≤ n * R := by
  classical
  have card_le : (Fintype.card C : ℝ) ≤ n := mod_cast (card_le_card_of_injOn s
    (fun w _ => by simpa using (tests w).mem) apart.injOn).trans (T.toFinset_card_le.trans few)
  exact ⟨card_le, by grw [(tests _).short, sum_const, card_univ, nsmul_eq_mul, card_le]⟩

local notation "τ" s:max =>
  limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P s ∘ W)
local notation "ρ" => profileNorm a
local notation "y" u:max => cheapestLift Λ χ (τ (OnePoint.some u))

theorem norm_smul_cheapestLift_le {u : 𝓞 F} (compact : IsCompactlySupported a) :
    ‖t • y u‖ ≤ t * ρ := by
  grw [CatZeroCone.norm_smul, norm_cheapestLift_le, A.norm_limitDigitFiltration_le compact]

theorem isPricedCondition_smul_cheapestLift {u : 𝓞 F}
    (loss : A.HasFullNorm a (P.chart u ∘ W) ε) (gaps : P.HasSmallGaps (r • a)) :
    IsPricedCondition P a W ε Λ χ u ((r * t) • y u)
      (r * t * ‖y u‖ ^ 2 - r * ((t * ρ) ^ 2 / 2 + ε * ρ)) := by
  have compact := loss.isCompactlySupported
  have value : ‖y u‖ ^ 2 ≤ ⟪τ u, A.reduce (y u)⟫ - χ * lipschitzHeight Λ (y u) :=
    isGradientOn_cheapestLift.norm_sq_le
  have short : ‖t • y u‖ ^ 2 ≤ (t * ρ) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (norm_smul_cheapestLift_le compact) 2
  refine ⟨?_, inferInstance⟩
  rw [lipschitzHeight_smul, mul_smul, NNReal.coe_mul]
  refine isLocalDegreeCondition_smul compact loss.dependsOnFinite gaps ?_
  rw [A.isConeEmbedding_reduce.map_smul, CatZeroCone.inner_smul_right]
  linear_combination (r * t : ℝ) * value + (r / 2 : ℝ) * short

variable (interlaced : P.IsChain Interlaced a)
include interlaced

theorem sum_sub_le_norm_mul_norm {ι : Type} [Fintype ι] {s b : ι → _} {x : ι → A} {u : 𝓞 F}
    {M : ℝ≥0} {k L : ℝ} (loss : A.HasFullNorm a (P.chart u ∘ W) ε)
    (tests : ∀ v, IsPricedCondition P a W ε Λ χ (s v) (x v) (b v))
    (apart : s.Injective) (off : ∀ v, s v ≠ u) (one_le : 1 ≤ M)
    (small : ∀ v : Option ι, ‖(v.elim (.some u) s).elim 0 id‖₊ ≤ M)
    (few : Fintype.card ι ≤ k) (total : ∑ v, ‖x v‖ ≤ L) :
    ∑ v, b v - P.orbitDegreeBound a - χ * (4 * (k + 1) ^ 2 * Real.log (2 * M) * L ^ 2) ≤
      ‖y u‖ * ‖hnFiltration (markedPointEmbedding apart) x‖ := by
  replace off := notMem_range_markedPointEmbedding apart off
  set h := hnFiltration (markedPointEmbedding apart) x
  let f := h.fibre (u : F)
  have degree : ∑ v, b v + χ * ∑ v, lipschitzHeight Λ (x v) - P.orbitDegreeBound a ≤
      ⟪τ u, A.reduce f⟫ := by
    rw [mul_sum, ← sum_add_distrib]
    exact le_inner_reduce_fibre_hnFiltration (fun _ => rfl) off interlaced loss
      (tests · |>.condition)
  have height : lipschitzHeight Λ f ≤
      ∑ v, lipschitzHeight Λ (x v) + 4 * (k + 1) ^ 2 * Real.log (2 * M) * L ^ 2 :=
    lipschitzHeight_fibre_hnFiltration_le (fun _ => rfl) off one_le small few total
  have centered (v) : IsCentered (x v) := (tests v).centered
  calc _ ≤ ⟪τ u, A.reduce f⟫ - χ * lipschitzHeight Λ f := by
        linear_combination degree + (χ : ℝ) * height
    _ ≤ ⟪y u, f⟫ := isGradientOn_cheapestLift.le_inner f (isCentered_fibre_hnFiltration off).mem
    _ ≤ ‖y u‖ * ‖h‖ := by
        grw [inner_le_norm_mul_norm, LimitBundleFiltration.norm_fibre_le]
        exact CatZeroCone.norm_nonneg _

theorem exists_meetsConditions (loss : ∀ u : 𝓞 F, A.HasFullNorm a (P.chart u ∘ W) ε)
    (gaps : P.HasSmallGaps (r • a)) (ne : r * t ≠ 0) [NeZero m] (lt : m < N)
    (few : T.length ≤ n) (near : ∀ s ∈ T, ‖s.elim 0 id‖₊ ≤ N)
    (le : P.orbitDegreeBound a + (m * (r * ((t * ρ) ^ 2 / 2 + ε * ρ)) + n * e +
      (n * R) ^ 2 / (m * (r * t)) +
      χ * (4 * (m + n + 1) ^ 2 * Real.log (4 * N) * (m * (r * t * ρ) + n * R) ^ 2)) ≤ d) :
    ∃ ξ : LimitBundleFiltration A, ξ.MeetsConditions (IsLightCondition P a W ε Λ χ R e T) d ∧
      (∀ o, ∃ u : 𝓞 F, dist ξ (.const o) ≤ dist (y u) o) ∧
      ∀ o b, (∀ u : 𝓞 F, b ≤ ⟪y u, o⟫) → b ≤ ⟪ξ, .const o⟫ := by
  let u (k : Fin (m + 1)) : 𝓞 F := (N + 1 + k : ℕ)
  have distinct : Function.Injective fun k => (u k : OnePoint (𝓞 F)) :=
    natCast_injective.comp ((add_right_injective _).comp Fin.val_injective)
  obtain ⟨j, least⟩ := Finite.exists_min fun k => ‖y (u k)‖
  let node (i : Fin m) := u (j.succAbove i)
  have nodes := distinct.comp (Fin.succAbove_right_injective (p := j))
  let ξ := meanHNFiltration (fun i => y (node i)) (markedPointEmbedding nodes) (r * t)
  have finite : ξ.HasFiniteDegree := ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  refine ⟨ξ, ⟨finite, fun C _ s z b tests apart => ?meets⟩, fun o => ?dist,
    fun o b lower => le_inner_meanHNFiltration ne fun _ => lower _⟩
  case dist =>
    obtain ⟨i, farthest⟩ := Finite.exists_max fun i => dist (y (node i)) o
    exact ⟨node i, dist_meanHNFiltration_const_le ne farthest⟩
  let σ := Sum.elim (fun i => (node i : OnePoint (𝓞 F))) s
  have far (k w) : ↑(u k) ≠ s w := fun eq => by
    have absurd : N + 1 + k ≤ N := by simpa [← eq, u, -Nat.cast_add] using near _ (tests w).mem
    omega
  have all : σ.Injective := .sumElim nodes apart fun _ => far _
  have off : ∀ v, σ v ≠ u j :=
    Sum.forall.2 ⟨fun i => distinct.ne (j.succAbove_ne i), fun w => (far j w).symm⟩
  have small (k) : ‖u k‖₊ ≤ 2 * N := (nnnorm_natCast _).trans_le (mod_cast by omega)
  have small_σ : ∀ v, ‖(σ v).elim 0 id‖₊ ≤ 2 * N :=
    Sum.forall.2 ⟨fun _ => small _, fun w => (near _ (tests w).mem).trans (by simp [two_mul])⟩
  let x := Sum.elim (fun i => (r * t) • y (node i)) z
  set e' := r * ((t * ρ) ^ 2 / 2 + ε * ρ)
  let β := Sum.elim (fun i => r * t * ‖y (node i)‖ ^ 2 - e') (b · - e)
  have conditions : ∀ v, IsPricedCondition P a W ε Λ χ (σ v) (x v) (β v) :=
    Sum.forall.2 ⟨fun _ => isPricedCondition_smul_cheapestLift (loss _) gaps, (tests · |>.1)⟩
  obtain ⟨card_le : (Fintype.card C : ℝ) ≤ n, light : ∑ w, ‖z w‖ ≤ n * R⟩ :=
    IsLightCondition.card_le_and_sum_norm_le tests apart few
  have values : ∑ i, r * t * ‖y (node i)‖ ^ 2 - m * e' + (∑ w, b w - n * e) ≤ ∑ v, β v := by
    grw [← card_le]
    simp [β]
  set L := m * (r * t * ρ) + n * R
  have total : ∑ v, ‖x v‖ ≤ L := by
    unfold L
    grw [Fintype.sum_sum_type, ← light, ← nsmul_eq_mul, ← Fin.sum_const]
    exact add_le_add_left
      (sum_le_sum fun _ _ => norm_smul_cheapestLift_le (loss 0).isCompactlySupported) _
  set δ : ℝ := (n * R) ^ 2 / (m * (r * t))
  have long := calc ∑ i, r * t * ‖y (node i)‖ ^ 2 + (∑ w, b w - d + δ)
    _ ≤ ∑ v, β v - P.orbitDegreeBound a -
        χ * (4 * (m + n + 1) ^ 2 * Real.log (2 * (2 * N : ℝ≥0)) * L ^ 2) := by
        push_cast [show (2 * (2 * N) : ℝ) = 4 * N by ring]
        linarith only [le, values]
    _ ≤ ‖y (u j)‖ * ‖hnFiltration (markedPointEmbedding all) x‖ :=
        sum_sub_le_norm_mul_norm interlaced (loss _) conditions all off (mod_cast by omega)
          (Option.forall.2 ⟨small j, small_σ⟩) (by simpa using card_le) total
  calc ∑ w, b w - d
    _ ≤ ∑ w, b w - d + δ - (∑ w, ‖z w‖) ^ 2 / (Fintype.card (Fin m) * (r * t)) := by
        grw [Fintype.card_fin, light, add_sub_cancel_right]
        exact sum_nonneg fun _ _ => dist_nonneg
    _ ≤ parabolicDegree (markedPointEmbedding apart) z ξ :=
        le_parabolicDegree_meanHNFiltration (ν := markedPointEmbedding all) ne
          (fun _ => least _) long

end FiltrationCone
