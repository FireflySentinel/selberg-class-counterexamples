module

public import Lib.AsymptoticSpectrum.Tensor.Mass

@[expose] public section

open Finset Filter Real NumberField
open Fintype (card)
open scoped NNReal

namespace Tensor

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {δ δ' e e' x : ℝ} {a : TensorClass K V} {p q u : TensorClass K V × ℝ}
      {B C : Set (TensorClass K V × ℝ)}
  {B' : Set (TensorClass K W × ℝ)} {κ : Partitions V Ω} [κ.HasFiniteSupport] {μ : Ω → K}

def ImagesInHull (δ e : ℝ) (p : TensorClass K V × ℝ) (B : Set (TensorClass K V × ℝ)) : Prop :=
  ∀ ⦃W A : Type⦄ [Fintype A] (g : V → W) (τ : Partitions W A),
  ∀ S ∈ (TensorClass.push g p.1).images τ,
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass K V × ℝ) (R : J → A → K),
      card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (TensorClass.push g (q j).1).images τ) ∧
      ∀ (φ : A → K) (c : ℝ≥0), mass φ ≤ exp c → ∀ t : ℝ,
        (∀ j, abv K (φ ⬝ᵥ R j) < exp ((q j).2 + t)) →
          abv K (φ ⬝ᵥ S) < exp (p.2 + e + δ * c + t)

theorem card_sigma_le_exp {J : Type} [Fintype J] {J' : J → Type} [∀ j, Fintype (J' j)]
    (few : card J ≤ exp e) (few' : ∀ j, card (J' j) ≤ exp e') :
    card (Σ j, J' j) ≤ exp (e + e') := by
  grw [Fintype.card_sigma, Nat.cast_sum, few', sum_const, card_univ, nsmul_eq_mul, few, exp_add]

namespace ImagesInHull

theorem of_le (le : p.1 ≤ u.1) (cheap : u.2 ≤ p.2) (mem : u ∈ B) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ImagesInHull δ e p B := by
  intro _ _ _ g τ S hS
  refine ⟨Unit, inferInstance, fun _ => u, fun _ => S, by simpa, fun _ => mem,
    fun _ => le g τ hS, fun φ c _ t small => ?_⟩
  calc abv K (φ ⬝ᵥ S) < exp (u.2 + t) := small ()
    _ ≤ exp (p.2 + e + δ * c + t) := by
      grw [cheap, ← hδ, ← he]
      simp

theorem trans (h : ImagesInHull δ e p B) (h' : ∀ q ∈ B, ImagesInHull δ' e' q C) :
    ImagesInHull (δ + δ') (e + e') p C := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  choose J' _ q' R' few' mem' image' bound' using fun j => h' _ (mem j) g τ _ (image j)
  refine ⟨Σ j, J' j, inferInstance, (q' _ ·.2), (R' _ ·.2), card_sigma_le_exp few few',
    (mem' _ ·.2), (image' _ ·.2), fun φ c hφ t small => ?_⟩
  have middle (j) : abv K (φ ⬝ᵥ R j) < exp ((q j).2 + (e' + δ' * c + t)) := by
    simpa only [add_assoc] using bound' j φ c hφ t (small ⟨j, ·⟩)
  exact (bound φ c hφ _ middle).trans_eq (by ring_nf)

theorem mono (h : ImagesInHull δ e p B) (hδ : δ ≤ δ') (he : e ≤ e') (subset : B ⊆ C) :
    ImagesInHull δ' e' p C := by
  simpa using h.trans fun q hq =>
    of_le le_rfl le_rfl (subset hq) (sub_nonneg.2 hδ) (sub_nonneg.2 he)

theorem mono_left (h : ImagesInHull δ e p B) (le : a ≤ p.1) : ImagesInHull δ e (a, p.2) B :=
  fun _ _ _ g τ S hS => h g τ S (le g τ hS)

theorem add_right (h : ImagesInHull δ e p B) (hδ : 0 ≤ δ) {m : ℕ}
    (hu : u.1.mass ≤ exp m) : ImagesInHull δ (e + δ * m) (p + u) ((· + u) '' B) := by
  obtain ⟨b, z⟩ := u
  obtain ⟨U, rfl⟩ := b.exists_classOf_eq
  intro W A _ g τ S hS
  let Φ (R : A × U.Ω → K) (x) := ∑ s, U.weight s * R (x, s)
  have pull (φ R) : φ ⬝ᵥ Φ R = (φ ⊠ U.weight) ⬝ᵥ R := by
    simp [Φ, dotProduct, Fintype.sum_prod_type, mul_sum, mul_assoc]
  have curry (b) : (TensorClass.push g (b + classOf U.partitions U.weight)).images τ =
      Φ '' (TensorClass.push g b).images (τ.prod (U.partitions.push g)) := by
    rw [map_add, push_classOf_eq, images_add]
  obtain ⟨S', hS', rfl⟩ := (curry _).le hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g _ S' hS'
  refine ⟨J, inferInstance, fun j => q j + (classOf U.partitions U.weight, z), fun j => Φ (R j),
    by grw [few, ← hδ, zero_mul, add_zero], fun j => ⟨q j, mem j, rfl⟩,
    fun j => (curry _).ge ⟨R j, image j, rfl⟩, fun φ c hφ t small => ?_⟩
  have mass_le : mass (φ ⊠ U.weight) ≤ exp (c + m) := mass_kron_le_exp hφ hu
  have small' (j) : abv K ((φ ⊠ U.weight) ⬝ᵥ R j) < exp ((q j).2 + (z + t)) := by
    simpa only [pull, Prod.snd_add, add_assoc] using small j
  calc (abv K (φ ⬝ᵥ Φ S') : ℝ)
    _ = abv K ((φ ⊠ U.weight) ⬝ᵥ S') := by rw [pull]
    _ < exp (p.2 + e + δ * (c + m) + (z + t)) := bound _ (c + m) mass_le _ small'
    _ = exp (p.2 + z + (e + δ * m) + δ * c + t) := by ring_nf

theorem reposition {W' : Type} {f : V → W} {g : V → W'} {C : Set (TensorClass K W' × ℝ)}
    (h : ImagesInHull δ e (.push f a, x) B')
    (placed : ∀ q ∈ B', ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ C) :
    ImagesInHull δ e (.push g a, x) C := by
  intro U A _ k τ S hS
  let Maps := {r // r ∘ f = g}
  let all (w : W) (r : Maps) : U := k (r.1 w)
  let τ' : Partitions (Maps → U) A := τ.push (Function.const Maps)
  have embed :
      (TensorClass.push k (.push g a)).images τ ⊆ (TensorClass.push all (.push f a)).images τ' := by
    have constant : Function.const Maps ∘ k ∘ g = all ∘ f :=
      funext₂ fun v r => congrArg k (congrFun r.2 v).symm
    simpa only [TensorClass.push_push, ← constant] using
      images_subset (a := .push (k ∘ g) a) (Function.const Maps)
  have evaluate (b : TensorClass K W) (r : Maps) :
      (TensorClass.push all b).images τ' ⊆ (TensorClass.push k (.push r.1 b)).images τ := by
    have back : τ'.push (Function.eval r) = τ := (Partitions.push_push ..).trans Partitions.push_id
    simpa only [TensorClass.push_push, ← back] using!
      images_subset (a := .push all b) (τ := τ') (Function.eval r)
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h all τ' S (embed hS)
  choose r eq y cheap moved using fun j => placed (q j) (mem j)
  exact ⟨J, inferInstance, _, R, few, moved, fun j => evaluate _ ⟨r j, eq j⟩ (image j),
    fun φ c hφ t small => bound φ c hφ t fun j => by grw [small j, ← cheap j]⟩

theorem sum_smul {J : Type} {s : Finset J} {c : J → K} {ν : J → Ω → K} (few : #s ≤ exp e)
    (below : ∀ j ∈ s, ∃ q ∈ B, classOf κ (ν j) ≤ q.1 ∧ abv K (c j) ≤ exp (x + e - q.2)) :
    ImagesInHull 0 e (classOf κ (∑ j ∈ s, c j • ν j), x) B := by
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  choose q mem le small using fun j : s => below j j.2
  let R (j) : A → K := fibreSum E (ν j)
  have image (j : s) : R j ∈ (TensorClass.push g (q j).1).images τ := le j g τ ⟨E, box, rfl⟩
  refine ⟨s, inferInstance, q, (R ·), by simpa, mem, image, fun φ _ _ t lt => ?_⟩
  have term (j : s) : abv K (c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    grw [map_mul, NNReal.coe_mul, small, lt, ← exp_add, ← add_assoc, sub_add_cancel]
  have sum : abv K (∑ j ∈ s, c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    simp only [← lt_toNNReal_iff_coe_lt] at term ⊢
    exact (abv K).map_sum_lt (by simp [exp_pos]) (term ⟨·, ·⟩)
  have linear : φ ⬝ᵥ fibreSum E (∑ j ∈ s, c j • ν j) = ∑ j ∈ s, c j * φ ⬝ᵥ R j := by
    simp only [R, map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simpa only [linear, zero_mul, add_zero] using sum

theorem singleton_zero_of_card_le (few : card Ω ≤ exp e) (small : ∀ s, abv K (μ s) ≤ exp (x + e)) :
    ImagesInHull 0 e (classOf κ μ, x) {0} := by
  classical
  rw [pi_eq_sum_univ' μ]
  exact sum_smul few fun s _ => ⟨0, rfl, IsSimulatedBy.single .., by simpa using small s⟩

theorem eventually_singleton_zero (p : TensorClass K V × ℝ) :
    ∀ᶠ e in atTop, ImagesInHull 0 e p {0} := by
  obtain ⟨_, x⟩ := p
  obtain ⟨T, rfl⟩ := TensorClass.exists_classOf_eq ‹_›
  have small (s) : ∀ᶠ e in atTop, abv K (T.weight s) ≤ exp (x + e) :=
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id)).eventually_ge_atTop _
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (card T.Ω), eventually_all.2 small]
    with e few small using singleton_zero_of_card_le few small

variable (K V) in

noncomputable abbrev _root_.Tensor.scaleLogBound (t : ℝ) :
    TensorClass K V × ℝ →+ TensorClass K V × ℝ :=
  (AddMonoidHom.id _).prodMap (.mulLeft t)

variable {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ}
  {B : Set (TensorClass (𝓞 K) V × ℝ)}

theorem scale {t} (h : ImagesInHull δ e p B) (ht : 0 ≤ t) (he : e ≤ e') (he' : t * e ≤ e') :
    ImagesInHull (t * δ) e' (scaleLogBound (𝓞 K) V t p) (scaleLogBound (𝓞 K) V t '' B) := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  refine ⟨J, inferInstance, _, R, by grw [few, he], fun j => ⟨q j, mem j, rfl⟩, image,
    fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  refine forall_abv_lt_exp_iff.1 (bound φ c hφ) fun j (cheap : (q j).2 ≤ p.2 + e + δ * c) =>
    vanishes j (?_ : t * (q j).2 ≤ t * p.2 + e' + t * δ * c)
  linarith [mul_le_mul_of_nonneg_left cheap ht]

end ImagesInHull

end Tensor
