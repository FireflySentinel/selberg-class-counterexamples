module

public import Lib.CatZero.Associativity
public import Lib.CatZero.Projection

@[expose] public section

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {K : Set X} {f f' : X → ℝ} {b b' : X}

structure IsSubcone (K : Set X) : Prop where
  isClosed : IsClosed K
  zero_mem : (0 : X) ∈ K
  smul_mem : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  coneAdd_mem : ∀ x ∈ K, ∀ y ∈ K, x ∔ y ∈ K

@[reducible] def IsSubcone.catZeroCone (h : IsSubcone K) : CatZeroCone K where
  toCompleteSpace := h.isClosed.completeSpace_coe
  zero := ⟨0, h.zero_mem⟩
  smul c x := ⟨c • x.1, h.smul_mem c _ x.2⟩
  inner x y := ⟪x.1, y.1⟫
  coneAdd x y := ⟨x.1 ∔ y.1, h.coneAdd_mem _ x.2 _ y.2⟩
  inner_eq x y := inner_def x.1 y.1
  inner_smul_left a x y := inner_smul_left a x.1 y.1
  inner_add_inner_le z x y := inner_add_inner_le z.1 x.1 y.1
  inner_coneAdd_self_le x y := inner_coneAdd_self_le x.1 y.1

theorem IsSubcone.isConvex (h : IsSubcone K) : IsConvex K := fun x hx y hy a b _ =>
  h.coneAdd_mem _ (h.smul_mem a x hx) _ (h.smul_mem b y hy)

theorem isSubcone_univ : IsSubcone (univ : Set X) := by constructor <;> simp

theorem IsSubcone.inter {L : Set X} (h : IsSubcone K) (h' : IsSubcone L) : IsSubcone (K ∩ L) where
  isClosed := h.isClosed.inter h'.isClosed
  zero_mem := ⟨h.zero_mem, h'.zero_mem⟩
  smul_mem a x hx := ⟨h.smul_mem a x hx.1, h'.smul_mem a x hx.2⟩
  coneAdd_mem x hx y hy := ⟨h.coneAdd_mem x hx.1 y hy.1, h'.coneAdd_mem x hx.2 y hy.2⟩

structure IsGradientOn (K : Set X) (f : X → ℝ) (b : X) : Prop where
  mem : b ∈ K
  le_inner : ∀ z ∈ K, f z ≤ ⟪b, z⟫
  norm_sq_le : ‖b‖ ^ 2 ≤ f b

namespace IsGradientOn

variable (hb : IsGradientOn K f b)
include hb

theorem apply_self_eq_norm_sq : f b = ‖b‖ ^ 2 :=
  ((hb.le_inner b hb.mem).trans_eq (inner_self b)).antisymm hb.norm_sq_le

theorem dist_le_of_lipschitz_sub (hb' : IsGradientOn K f' b') {δ : ℝ}
    (lipschitz : f b - f' b - (f b' - f' b') ≤ δ * dist b b') (hδ : 0 ≤ δ) : dist b b' ≤ δ := by
  have sq_le : dist b b' ^ 2 ≤ δ * dist b b' := by
    linarith [dist_sq_eq b b', hb.norm_sq_le, hb'.norm_sq_le, hb.le_inner b' hb'.mem,
      hb'.le_inner b hb.mem, inner_comm b b']
  nlinarith only [sq_le, hδ]

theorem norm_le {C : ℝ} (le : f b ≤ C * ‖b‖) (nonneg : 0 ≤ C) : ‖b‖ ≤ C := by
  nlinarith only [hb.norm_sq_le.trans le, nonneg]

theorem eq_of_norm_le {z : X} (mem : z ∈ K) (short : ‖b‖ ≤ ‖z‖) (full : ‖z‖ ^ 2 ≤ f z) :
    b = z :=
  eq_of_norm_le_of_sq_le_inner short le_rfl (full.trans (hb.le_inner z mem))

theorem unique (hb' : IsGradientOn K f b') : b' = b :=
  dist_le_zero.1 (hb'.dist_le_of_lipschitz_sub hb (by simp) le_rfl)

end IsGradientOn

variable (K f) in

noncomputable def gradientOn : X := Classical.epsilon (IsGradientOn K f)

theorem IsGradientOn.gradientOn_eq (hb : IsGradientOn K f b) : gradientOn K f = b :=
  hb.unique (Classical.epsilon_spec ⟨b, hb⟩)

theorem IsSubcone.isGradientOn_gradientOn (hK : IsSubcone K) (continuous : Continuous f) {C : ℝ}
    (bound : ∀ x, f x ≤ C * ‖x‖) (smul : ∀ (t : ℝ≥0) x, f (t • x) = t * f x)
    (add : ∀ x y, f x + f y ≤ f (x ∔ y)) : IsGradientOn K f (gradientOn K f) := by
  let φ (x : X) := ‖x‖ ^ 2 - 2 * f x
  have bounded : -C ^ 2 ∈ lowerBounds (φ '' K) := forall_mem_image.2 fun x _ => by
    linarith [bound x, two_mul_le_add_sq C ‖x‖]
  have strong (x y) (s t : ℝ≥0) (sum : s + t = 1) :
      φ (s • x ∔ t • y) ≤ s * φ x + t * φ y - s * t * dist x y ^ 2 := by
    simp only [φ, norm_def, dist_comm _ (0 : X)]
    grw [dist_combination_sq_le sum, ← add, smul, smul]
    exact le_of_eq (by ring)
  obtain ⟨b, mem, least⟩ : ∃ b ∈ K, ∀ y ∈ K, φ b + dist b y ^ 2 ≤ φ y :=
    hK.isConvex.exists_add_dist_sq_le hK.isClosed ⟨0, hK.zero_mem⟩ (by fun_prop) ⟨_, bounded⟩ strong
  refine Classical.epsilon_spec ⟨b, mem, fun z hz => ?_, ?_⟩
  · have grows : φ b + ‖z‖ ^ 2 ≤ φ (b ∔ z) :=
      dist_self_coneAdd b z ▸ least _ (hK.coneAdd_mem b mem z hz)
    linarith [norm_coneAdd_sq b z, add b z]
  · have grows : φ b + ‖b‖ ^ 2 ≤ φ 0 := least 0 hK.zero_mem
    have zero : φ 0 = 0 := by simpa [φ] using smul 0 0
    linarith

end CatZeroCone
