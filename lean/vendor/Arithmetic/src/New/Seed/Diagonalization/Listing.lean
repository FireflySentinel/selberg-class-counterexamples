module

public import New.Seed.Diagonalization.Defs
public import Lib.Circuit.FirstOrder
public import Lib.Circuit.Sort
public import Lib.Circuit.NextFit

@[expose] public section

open Finset Circuit Classical

namespace PlaneNet

variable {k ρ n c a ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ} {α S E D : Type}

variable (k c α S E D) in

structure OrderedVertexModel where
  Precedes : S → S → Prop
  [isStrictOrder : IsStrictOrder S Precedes]
  letters : S → Multiset (Dart E × D)
  boundary : Node k × α → Multiset (Dart E × D)
  exponent : S → TermCode k c

attribute [instance] OrderedVertexModel.isStrictOrder

variable (k n a σ cap) in

structure HasEvaluatorSizes [HasCode (Fin (σ 40))] : Prop where
  short : k ≤ σ 0 ∧ n ≤ σ 0 ∧ c ≤ σ 0
  leg : size (Fin (σ 40)) ≤ σ 0
  items : a ∈ Set.Ioc (σ 40) (σ 60)
  halves : cap 0 ≤ 2 ^ k * σ 70
  nodes : σ 70 ≤ 2 ^ k

theorem portLetters_prod {N Λ : Type} [Fintype N] [Fintype Λ] (port : N × Λ → Dart E)
    (δ : N × Λ → D) : portLetters port δ = ∑ j, portLetters (port ⟨j, ·⟩) (δ ⟨j, ·⟩) := by
  simpa only [portLetters, ← Multiset.bind_singleton] using! Fintype.sum_prod_type _

namespace OrderedVertexModel
variable (𝓘 : OrderedVertexModel k c α S E D)

abbrev degree (u : S) : ℕ := (𝓘.letters u).card

abbrev IsSite (u : S) : Prop := 0 < 𝓘.degree u

abbrev IsPaired (x : Node k → α) (m : Multiset S) : Prop :=
  PairsUp (m.bind 𝓘.letters) (∑ j, 𝓘.boundary (j, x j))

@[mk_iff] structure IsConfiguration (x : Node k → α) (M : Finset S) : Prop where
  chain : IsChain 𝓘.Precedes (SetLike.coe M)
  valid : ∀ u ∈ M, 𝓘.IsSite u
  paired : 𝓘.IsPaired x M.1

variable [HasCode α]

variable (a cap) in

def Imitates (𝒬 : PeriodicVertexModel k ρ n c) (x : Node k → α) : Prop :=
  ∃ lift, Set.BijOn lift {K | 𝒬.IsConfiguration x K} {M | 𝓘.IsConfiguration x M} ∧
    ∀ K, 𝒬.IsConfiguration x K → ∑ u ∈ lift K, 𝓘.exponent u = ∑ s ∈ K, (𝒬 s.2).2 ∧
      (𝒬.weight cap K ≠ 0 → ∑ u ∈ lift K, 𝓘.degree u ≤ 2 ^ k * a)

variable {𝓘} [HasCode S]

theorem Imitates.valueModOne_eq {𝒬 : PeriodicVertexModel k ρ n c} {x} (h : 𝓘.Imitates a cap 𝒬 x)
    (light : ∀ u, 𝓘.degree u ≤ a) :
    𝒬.valueModOne cap x = ∑ ω : Node k → ShortList S (2 * a) with
      IsCut 𝓘.Precedes 𝓘.degree (2 * a) (.ofFn (ω ·)) ∧ 𝓘.IsPaired x (∑ j, (ω j).1),
      TermCode.read cap (∑ j, ((Multiset.ofList (ω j).1).map 𝓘.exponent).sum) := by
  obtain ⟨lift, bij, lifts⟩ := h
  let f (m : Multiset S) := if 𝓘.IsPaired x m then TermCode.read cap (m.map 𝓘.exponent).sum else 0
  have small (M : Finset S) (chain : IsChain 𝓘.Precedes (SetLike.coe M))
      (valid : ∀ u ∈ M, 𝓘.IsSite u) (counts : f M.1 ≠ 0) :
      ∑ u ∈ M, 𝓘.degree u ≤ 2 ^ k * a := by
    obtain ⟨paired, ne⟩ := ite_ne_right_iff.1 counts
    obtain ⟨K, hK, rfl⟩ := bij.surjOn ⟨chain, valid, paired⟩
    obtain ⟨exponents, few⟩ := lifts K hK
    exact few (by rwa [PeriodicVertexModel.weight, ← exponents])
  calc 𝒬.valueModOne cap x
    _ = ∑ M with 𝓘.IsConfiguration x M, TermCode.read cap (∑ u ∈ M, 𝓘.exponent u) :=
        bij.sum_filter_eq fun K hK => by rw [(lifts K hK).1]
    _ = ∑ M : Finset S with IsChain 𝓘.Precedes (SetLike.coe M) ∧ ∀ u ∈ M, 𝓘.IsSite u, f M.1 := by
        simp only [f, ← sum_filter, filter_filter, isConfiguration_iff, and_assoc]
        rfl
    _ = _ := by
        rw [← sum_isCut light f small]
        simp only [f, ← sum_filter, filter_filter, Multiset.map_finsetSum, Multiset.sum_sum]

variable [HasCode E] [HasCode D]

variable (a ℓ σ 𝓘) in

structure IsEasy : Prop where
  precedes : HasCircuitOfLevel ℓ σ 300 fun z : S × S => 𝓘.Precedes z.1 z.2
  letters : IsListed ℓ σ 600 a 𝓘.letters
  boundary : IsListed ℓ σ 300 a 𝓘.boundary
  exponent : HasCircuitOfLevel ℓ σ 170 𝓘.exponent
  size_letter_le : size (Dart E × D) ≤ σ 36
  size_site_le : size S ≤ a * σ 39

@[fun_prop] theorem _root_.PlaneNet.hasCircuitOfLevel_flip {t} :
    HasCircuitOfLevel ℓ σ (t + 2) (Dart.flip : Dart E → _) :=
  .prodMk (.fst .id) (.comp (.table (!·)) (.snd .id))

theorem IsEasy.hasCircuitOfLevel_isBlock (easy : 𝓘.IsEasy a ℓ σ) (few : a ≤ σ 60) :
    HasCircuitOfLevel ℓ σ 950 fun ((l, next) : ShortList S (2 * a) × Option S) =>
      IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l next := by
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  have count (l : List S) : (l.map 𝓘.degree).sum = (Multiset.bind l 𝓘.letters).card :=
    (Multiset.card_bind (.ofList l) _).symm
  simp only [isBlock_iff, ShortList.pairwise_iff, count, degree, ← Multiset.card_add,
    ← not_le (α := ℕ), ← Multiset.mem_coe]
  obtain ⟨_, _, _, places, table, eq⟩ := easy.letters
  grw [few] at places
  simp only [eq]
  first_order [table, easy.precedes]

variable [HasCode (Fin (σ 40))] (easy : 𝓘.IsEasy a ℓ σ) (sizes : HasEvaluatorSizes k n a σ cap)
include easy sizes

theorem IsEasy.exists_isLocal_isPaired :
    ∃ T : (Node k → α × ShortList S (2 * a)) → Node k → Prop,
      IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1) T ∧
      ∀ x ω, (∀ j, ((ω j).1.map 𝓘.degree).sum ≤ 2 * a) →
        ((∀ j, T (Function.prod x ω) j) ↔ 𝓘.IsPaired x (∑ j, (ω j).1)) := by
  obtain ⟨hk : k ≤ σ 0, -⟩ := sizes.short
  have a_le : a ≤ σ 60 := sizes.items.2
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  let Ω := ShortList S (2 * a)
  let own := fun ((_, _, l) : Node k × α × Ω) => (Multiset.ofList l.1).bind 𝓘.letters
  let given := fun ((j, x, _) : Node k × α × Ω) => 𝓘.boundary (j, x)
  let side : Bool → _
    | true => fun z => own z + (given z).map flipLetter
    | false => fun z => given z + (own z).map flipLetter
  have listed (c) : IsListed ℓ σ 700 (σ 700) (side c) := by
    obtain ⟨_, _, _, places, letters, letters_eq⟩ := easy.letters
    obtain ⟨_, _, _, places', boundary, boundary_eq⟩ := easy.boundary
    grw [a_le] at places places'
    simp only [side, own, given, letters_eq, boundary_eq]
    cases c <;> first_order [letters, boundary]
  have tables :=
    calc 2 * (3 * a * (1 + size (Dart E × D))) = a * (6 * (1 + size (Dart E × D))) := by ring
      _ ≤ a * σ 40 := Nat.mul_le_mul_left _ (by level)
  obtain ⟨T, sorts, sides⟩ := exists_isLocal_sum_eq listed (by level) (by level) (by level)
    (sizes.nodes.trans' (by level)) tables
  refine ⟨T, sorts, fun x ω fits => (sides _ fun c j => ?small).trans ?paired⟩
  case small =>
    have boundary := easy.boundary.card_le (j, x j)
    have block : (own (j, x j, ω j)).card ≤ 2 * a := by simpa [own] using! fits j
    cases c <;> grind [Multiset.card_add, Multiset.card_map, Function.prod]
  have blockwise : (∑ j, Multiset.ofList (ω j).1).bind 𝓘.letters = ∑ j, own (j, x j, ω j) :=
    Multiset.bind_assoc
  simp only [IsPaired, PairsUp, blockwise, excess_eq_iff, Multiset.map_finsetSum, ← sum_add_distrib]
  rfl

theorem IsEasy.exists_isLocalValue :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ (𝒬 : PeriodicVertexModel k (σ 40) n c) x,
      𝓘.Imitates a cap 𝒬 x → Φ x = 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  obtain ⟨le_a : σ 40 < a, a_le : a ≤ σ 60⟩ := sizes.items
  have short : size S ≤ σ 61 := easy.size_site_le.trans (by level)
  let Ω := ShortList S (2 * a)
  have room : σ 40 ≤ a * σ 40 := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨T, pairs, paired⟩ := easy.exists_isLocal_isPaired sizes
  have shows : HasCircuitOfLevel ℓ σ 1000
      fun (((_, _, l), same) : (Node k × α × Ω) × (Fin 1 → Prop)) => (same 0, l.1.head?) := by
    first_order
  let W := Prop × Option S
  have fits : size W ≤ a * σ 40 :=
    calc _ ≤ a * (2 + σ 39) := by grind [size_prod, size_option, size_prop, easy.size_site_le]
      _ ≤ _ := Nat.mul_le_mul_left _ (by level)
  let total (l : Ω) := ((Multiset.ofList l.1).map 𝓘.exponent).sum
  let Passes (l : Ω) := IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l
  have block : HasCircuitOfLevel ℓ σ 950 fun (l, next) => Passes l next :=
    easy.hasCircuitOfLevel_isBlock a_le
  have tests : HasCircuitOfLevel ℓ σ 1000
      fun (((j, _, l), y) : (Node k × α × Ω) × (Fin 2 → W)) =>
        (Passes l (if j + 1 = 0 then none else (y 1).2) ∧ (y 0).1, total l) := by
    clear_value Passes
    first_order [block, easy.exponent]
  have test : IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1 + 1 + 2) fun z j =>
      (Passes (z j).2 (if j + 1 = 0 then none else (z (j + 1)).2.1.head?) ∧ T z j,
        total (z j).2) := by
    simpa using! (pairs.round (room.trans' (by level)) 0 shows).round fits ![0, 1] tests
  have empty : total ⟨[], by simp⟩ = 0 := rfl
  have words : 12 * k ^ 2 + 1 + 1 + 2 + 2 * k + 1 ≤ σ 40 := by level
  refine ⟨_, isLocalValue_read_add_quarter hk
    (by level) test words (room.trans' (by level)) empty hc
    sizes.halves sizes.nodes, fun 𝒬 x imitates => ?_⟩
  rw [imitates.valueModOne_eq easy.letters.card_le]
  congr! 4 with ω
  rw [isCut_iff fun u => (easy.letters.card_le u).trans (by omega)]
  exact forall_and.trans (and_congr_right fun passes => paired x ω fun j => (passes j).fits)

end OrderedVertexModel

end PlaneNet
