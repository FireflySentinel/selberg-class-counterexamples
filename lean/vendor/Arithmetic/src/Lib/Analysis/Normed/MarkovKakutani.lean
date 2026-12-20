module

public import Mathlib

@[expose] public section

open Set Filter Topology Finset

variable {E : Type*} [AddCommMonoid E] [DistribMulAction ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

theorem IsCompact.exists_forall_apply_eq_of_finset {X A : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (compact : IsCompact C) {T : A → X → X} (continuous : ∀ a, Continuous (T a))
    (finite : ∀ s : Finset A, ∃ x ∈ C, ∀ a ∈ s, T a x = x) : ∃ x ∈ C, ∀ a, T a x = x := by
  simpa [Set.Nonempty] using compact.inter_iInter_nonempty (fun a => {x | T a x = x})
    (fun a => isClosed_eq (continuous a) continuous_id) (by simpa [Set.Nonempty])

namespace IsCompact

variable {M : Type*} [FunLike M E E] [DistribMulActionHomClass M ℝ E E] {C : Set E}
  (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
include compact convex nonempty

theorem exists_apply_eq (T : M) (maps : MapsTo T C C) (continuous : Continuous T)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0) : ∃ x ∈ C, T x = x := by
  obtain ⟨x, hx⟩ := nonempty
  let K := Icc (0 : ℝ) 1 ×ˢ C ×ˢ C ∩ {(ε, y, w) | T y + ε • x = y + ε • w}
  have hK : IsCompact K := (isCompact_Icc.prod (compact.prod compact)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨⟨ε, y, w⟩, ⟨⟨⟨nonneg, -⟩, hy, hw⟩, eq : T y + ε • x = y + ε • w⟩, least⟩ :=
    hK.exists_isMinOn ⟨(1, x, T x), by simp [K, hx, maps hx, add_comm]⟩ continuousOn_fst
  let a := (1 + ε)⁻¹
  have sum : a + a * ε = 1 := by simp [a, field]
  have pos : 0 < a := by positivity
  have next : (a * ε, a • T y + (a * ε) • x, T w) ∈ K :=
    ⟨⟨⟨by positivity, by linarith⟩, convex (maps hy) hx pos.le (by positivity) sum, maps hw⟩, by
      simpa [smul_smul, add_right_comm] using congr(a • T $eq + (a * ε) • x)⟩
  obtain rfl : ε = 0 := by
    have le : ε ≤ a * ε := least next
    nlinarith [mul_nonneg pos.le nonneg]
  exact ⟨y, hy, by simpa [zero_smul] using eq⟩

theorem exists_forall_apply_eq_of_commute {A : Type*} (T : A → M)
    (maps : ∀ a, MapsTo (T a) C C) (comm : ∀ a b, ∀ x ∈ C, T a (T b x) = T b (T a x))
    (continuous : ∀ a, Continuous (T a) := by fun_prop)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ x ∈ C, ∀ a, T a x = x := by
  classical
  refine compact.exists_forall_apply_eq_of_finset continuous fun s => ?_
  induction s using Finset.induction generalizing C with
  | empty => simpa
  | insert b s _ ih =>
    let D := C ∩ {x | T b x = x}
    have fixed : D.Nonempty :=
      compact.exists_apply_eq convex nonempty (T b) (maps b) (continuous b) zero_smul
    have fixes : Convex ℝ {x | T b x = x} :=
      fun x (hx : _ = _) y (hy : _ = _) _ _ _ _ _ => by simp [hx, hy]
    have keeps (a) : MapsTo (T a) D D := fun x hx =>
      ⟨maps a hx.1, (comm b a x hx.1).trans (congrArg _ hx.2)⟩
    simpa [D, and_assoc] using ih (compact.inter_right (isClosed_eq (continuous b) continuous_id))
      (convex.inter fixes) fixed keeps fun a a' x hx => comm a a' x hx.1

end IsCompact

theorem IsCompact.exists_forall_comp_eq {X A : Type*} {C : Set (X → E)}
    (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty) {σ : A → X → X}
    (comm : ∀ a b, (σ a).Commute (σ b)) (invariant : ∀ a, ∀ k ∈ C, k ∘ σ a ∈ C)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ k ∈ C, ∀ a, k ∘ σ a = k :=
  let T (a) : (X → E) →+[ℝ] X → E :=
    { toFun k := k ∘ σ a, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  compact.exists_forall_apply_eq_of_commute convex nonempty T invariant
    (comm := fun a b k _ => congrArg (k ∘ ·) (comm b a).comp_eq)
    (continuous := fun a => continuous_pi fun q => continuous_apply (σ a q))
    (zero_smul := fun k => funext fun q => zero_smul (k q))

theorem IsCompact.exists_forall_comp_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {C : Set (X → ℝ)} (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
    (invariant : ∀ g : G, ∀ k ∈ C, k ∘ (g • ·) ∈ C)
    (locallyFinite : ∀ s : Finset G, ∃ H : Subgroup G, Finite H ∧ ∀ g ∈ s, g ∈ H) :
    ∃ k ∈ C, ∀ g : G, k ∘ (g • ·) = k := by
  obtain ⟨φ, hφ⟩ := nonempty
  refine compact.exists_forall_apply_eq_of_finset (by fun_prop) fun s => ?_
  obtain ⟨H, _, subset⟩ := locallyFinite s
  have := Fintype.ofFinite H
  let mean := ∑ h : H, (Fintype.card H : ℝ)⁻¹ • φ ∘ (h.1 • ·)
  have mem : mean ∈ C :=
    convex.sum_mem (fun _ _ => by positivity) (by simp) fun h _ => invariant h φ hφ
  refine ⟨mean, mem, fun g hg => funext fun x => ?_⟩
  simp only [mean, Function.comp_apply, Finset.sum_apply]
  exact Fintype.sum_equiv (.mulRight ⟨g, subset g hg⟩) _ _ (by simp [mul_smul])

variable {X : Type*} [Add X] [Zero X] {R : X → X → ℝ → Prop}

variable (R) in

structure IsPriceList : Prop where
  trans {a b c x y} : R a b x → R b c y → R a c (y + x)
  add_right {a b x} : R a b x → ∀ e, R (a + e) (b + e) x
  add_right_comm a d e : R (a + d + e) (a + e + d) 0
  zero_add a : R a (0 + a) 0 ∧ R (0 + a) a 0
  exists_price a b : ∃ x, R a b x
  bddBelow : BddBelow {x | R 0 0 x}

variable (R) in

def respectingPrices : Set (X → ℝ) := {η | η 0 = 0 ∧ ∀ a b x, R a b x → η b ≤ η a + x}

variable (R) in

def additiveValues : Set (X → ℝ) := respectingPrices R ∩ {η | ∀ a b, η (a + b) = η a + η b}

omit [Add X] in
theorem convex_respectingPrices : Convex ℝ (respectingPrices R) := by
  intro η hη η' hη' s t hs ht sum
  refine ⟨by simp [hη.1, hη'.1], fun a b x price => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination s * hη.2 a b x price + t * hη'.2 a b x price + x * sum

theorem convex_additiveValues : Convex ℝ (additiveValues R) :=
  convex_respectingPrices.inter fun η hη η' hη' _ _ _ _ _ a b => by
    simp [hη a b, hη' a b, mul_add, add_add_add_comm]

theorem comp_mem_additiveValues {η} (hη : η ∈ additiveValues R) {σ : X → X} (zero : σ 0 = 0)
    (add : ∀ a b, σ (a + b) = σ a + σ b) (keeps : ∀ a b x, R a b x → R (σ a) (σ b) x) :
    η ∘ σ ∈ additiveValues R := by
  obtain ⟨⟨at_zero, respects⟩, additive⟩ := hη
  exact ⟨⟨by simpa [zero], fun a b x price => respects _ _ x (keeps a b x price)⟩,
    fun a b => by simpa [add] using additive ..⟩

namespace IsPriceList

variable (h : IsPriceList R)
include h

theorem isCompact_respectingPrices : IsCompact (respectingPrices R) := by
  choose x price using h.exists_price
  have bounded : respectingPrices R ⊆ Icc (-x · 0) (x 0) := fun η hη =>
    ⟨fun a => by simpa [hη.1, neg_le_iff_add_nonneg] using hη.2 a 0 _ (price a 0),
      fun a => by simpa [hη.1] using hη.2 0 a _ (price 0 a)⟩
  refine isCompact_Icc.of_isClosed_subset ?_ bounded
  simp only [respectingPrices, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter <| isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)

theorem isCompact_additiveValues : IsCompact (additiveValues R) :=
  h.isCompact_respectingPrices.inter_right (isClosed_setOfPred_map_add X ℝ)

theorem respectingPrices_nonempty : (respectingPrices R).Nonempty := by
  let γ (a) := sInf {x | R 0 a x}
  refine ⟨(γ · - γ 0), sub_self _, fun a b x price => ?_⟩
  obtain ⟨m, hm⟩ := h.bddBelow
  obtain ⟨z, back⟩ := h.exists_price b 0
  have bounded : m - z ∈ lowerBounds {y | R 0 b y} :=
    fun y hy => sub_le_iff_le_add'.2 (hm (h.trans hy back))
  have least : γ b - x ≤ γ a := le_csInf (h.exists_price 0 a) fun y hy =>
    sub_le_iff_le_add'.2 (csInf_le ⟨_, bounded⟩ (h.trans hy price))
  linarith

theorem additiveValues_nonempty : (additiveValues R).Nonempty := by
  let T (e : X) : (X → ℝ) →L[ℝ] X → ℝ := .pi fun a => .proj (a + e) - .proj (0 + e)
  have maps (e) : MapsTo (T e) (respectingPrices R) (respectingPrices R) := fun η hη =>
    ⟨sub_self _, fun a b x price => by
      simpa [T, sub_add_eq_add_sub] using hη.2 _ _ x (h.add_right price e)⟩
  have comm (d e) : ∀ η ∈ respectingPrices R, T d (T e η) = T e (T d η) := fun η hη => by
    have le (a d e) : η (a + e + d) ≤ η (a + d + e) := by
      simpa using hη.2 _ _ 0 (h.add_right_comm a d e)
    simp [T, (le _ d e).antisymm (le _ e d)]
  obtain ⟨η, hη, fixed⟩ := h.isCompact_respectingPrices.exists_forall_apply_eq_of_commute
    convex_respectingPrices h.respectingPrices_nonempty T maps comm
  refine ⟨η, hη, fun a b => ?_⟩
  have increment : η (a + b) - η (0 + b) = η a := congrFun (fixed b) a
  linarith [hη.2 _ _ _ (h.zero_add b).1, hη.2 _ _ _ (h.zero_add b).2]

end IsPriceList
