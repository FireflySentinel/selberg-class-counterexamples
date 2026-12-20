module

public import New.Model.Geodesic.ValuedPoints.BaseChange

@[expose] public section

open Finset Filter Real NumberField
open scoped Pointwise

namespace Tensor

open TensorClass ValuedPoint

variable {K P W : Type} [Field K] [NumberField K]

variable (K) in

structure WeightedValuedPoints where
  {ι : Type}
  [fintype : Fintype ι]
  {O' : Type}
  [commRing : CommRing O']
  [algebra : Algebra (𝓞 K) O']
  valuedPoint : ι → ValuedPoint O'
  weight : ι → ℝ
  sum_weight : ∑ i, weight i = 1
  massCoeff : ℝ
  product_formula {z : 𝓞 K} {y : ι → ℝ} {h : ℝ} :
      z ≠ 0 → (∀ i, (valuedPoint i).val (algebraMap (𝓞 K) O' z) ≤ exp (y i)) →
    ‖z‖ ≤ exp h →
    0 ≤ ∑ i, weight i * y i + massCoeff * h

attribute [instance] WeightedValuedPoints.fintype WeightedValuedPoints.commRing
  WeightedValuedPoints.algebra
attribute [simp] WeightedValuedPoints.sum_weight

namespace WeightedValuedPoints

variable {𝒱 : WeightedValuedPoints K} {B : Set (TensorClass (𝓞 K) P × ℝ)} {a : TensorClass (𝓞 K) P}
    {h p : ℝ} {q : TensorClass (𝓞 K) P × ℝ}

variable (𝒱 B) in

def adelicLogBounds : Set (TensorClass (𝓞 K) P × ℝ) := {q | ∃ h, q.1.mass ≤ exp h ∧ ∃ u : _ → ℝ,
  (∀ i, (q.1, u i) ∈ (𝒱.valuedPoint i).localLogBounds B) ∧
    ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h = q.2}

theorem add_massCoeff_mul_mem_adelicLogBounds (ha : (a, p) ∈ B)
    (mass_le : a.mass ≤ exp h) : (a, p + 𝒱.massCoeff * h) ∈ 𝒱.adelicLogBounds B :=
  ⟨h, mass_le, fun _ => p, fun _ => subset_localLogBounds ha, by simp [← sum_mul]⟩

theorem zero_mem_adelicLogBounds (zero : 0 ∈ B) : 0 ∈ 𝒱.adelicLogBounds B := by
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds (h := 0) zero mass_zero_le

theorem add_mem_adelicLogBounds {q' B' C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (hq' : q' ∈ 𝒱.adelicLogBounds B') (subset : B + B' ⊆ C) : q + q' ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨⟨h, mass_le, u, rel, eq⟩, h', mass_le', u', rel', eq'⟩ := And.intro hq hq'
  exact ⟨_, mass_add_le_exp mass_le mass_le', u + u',
    fun i => add_mem_localLogBounds (rel i) (rel' i) subset,
    by simp [← eq, ← eq', mul_add, sum_add_distrib, add_add_add_comm]⟩

theorem push_mem_adelicLogBounds {ρ : P → W} {C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ q.1, q.2) ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨h, mass_le, u, rel, eq⟩ := hq
  refine ⟨h, by rwa [mass_push], u, fun i => ?_, eq⟩
  let v := 𝒱.valuedPoint i
  have lifted (q) (hq : q ∈ B) :
      (.push ρ (q.1.map (algebraMap (𝓞 K) v.Ω)), q.2) ∈ v.boundBaseChange '' C :=
    ⟨_, maps q hq, by simp⟩
  simpa [localLogBounds] using isAsympRestriction_push (rel i) (Set.forall_mem_image.2 lifted)

theorem exists_finite_of_isAsympRestriction (hq : q ≼ 𝒱.adelicLogBounds B) :
    ∃ Z ⊆ B, Z.Finite ∧ q ≼ 𝒱.adelicLogBounds Z := by
  obtain ⟨Y, adelic, hY, below⟩ := hq.exists_finite
  have := hY.to_subtype
  choose h mass_le u rel eq using fun y : Y => adelic y.2
  choose Z subset finite enough using
    fun y i => Set.exists_subset_image_finite_and.1 (rel y i).exists_finite
  have part (y : Y) : y.1 ∈ 𝒱.adelicLogBounds (⋃ y, ⋃ i, Z y i) := ⟨h y, mass_le y, u y,
    fun i => (enough y i).mono (Set.image_mono (Set.subset_iUnion₂ (s := Z) y i)), eq y⟩
  exact ⟨_, Set.iUnion₂_subset subset, Set.finite_iUnion fun y => Set.finite_iUnion (finite y),
    below.mono fun y hy => part ⟨y, hy⟩⟩

theorem imagesInHull_of_forall_valuedPoint {u : 𝒱.ι → ℝ} {δ e e' : ℝ}
    (mass_le : a.mass ≤ exp h)
    (local_hull : ∀ i, ImagesInHull δ e ((𝒱.valuedPoint i).boundBaseChange (a, u i))
      ((𝒱.valuedPoint i).boundBaseChange '' B)) (lt : log (Fintype.card 𝒱.ι) + e < e') :
    ImagesInHull 𝒱.massCoeff e' (a, ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h) B := by
  intro W A _ g τ S hS
  choose J _ q R few mem image bound using
    fun i => exists_images_val_le (local_hull i) hS
  have total : Fintype.card (Σ i, J i) ≤ exp e' := by
    grw [card_sigma_le_exp (le_exp_log _) few, lt]
  refine ⟨Σ i, J i, _, Sigma.uncurry q, Sigma.uncurry R, total, Sigma.forall.2 mem,
    Sigma.forall.2 image, fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  set t := ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h + e' + 𝒱.massCoeff * c
  have local_le (i) : (𝒱.valuedPoint i).val (algebraMap (𝓞 K) _ (φ ⬝ᵥ S)) ≤ exp (u i + e - t) :=
    bound i φ t fun j => vanishes ⟨i, j⟩
  have norm_le : ‖φ ⬝ᵥ S‖ ≤ exp (c + h) := norm_dotProduct_le_exp hφ (by rwa [mass_push]) hS
  by_contra ne
  have nonneg := calc 0
    _ ≤ ∑ i, 𝒱.weight i * (u i + e - t) + 𝒱.massCoeff * (c + h) :=
      𝒱.product_formula ne local_le norm_le
    _ = e - e' := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_weight]
      ring
  linarith [log_natCast_nonneg (Fintype.card 𝒱.ι)]

theorem isAsympRestriction_massCoeff_of_adelicLogBounds (hq : q ≼ 𝒱.adelicLogBounds B) :
    IsAsympRestriction 𝒱.massCoeff {q} B := by
  obtain ⟨Z, subset, hZ, enough⟩ := exists_finite_of_isAsympRestriction hq
  obtain ⟨Y, adelic, hY, below : q ≼ Y⟩ := enough.exists_finite
  suffices IsAsympRestriction 𝒱.massCoeff Y Z by simpa using (below.trans_add this).mono subset
  choose! h mass_le u rel eq using fun y (hy : y ∈ Y) => adelic hy
  let lift (i) (y : TensorClass (𝓞 K) P × ℝ) := (𝒱.valuedPoint i).boundBaseChange (y.1, u y i)
  have approx (i) : IsAsympRestriction 0 (lift i '' Y) ((𝒱.valuedPoint i).boundBaseChange '' Z) :=
    .of_forall (hY.image _) (Set.forall_mem_image.2 (rel · · i))
  refine ⟨Z, le_rfl, hZ, fun ε hε => ?_⟩
  choose D hull using fun i => (approx i).exists_forall_imagesInHull hε
  obtain ⟨D', le : ∀ i, D i ≤ D'⟩ := Finite.exists_le D
  refine ⟨log (Fintype.card 𝒱.ι) + D' + 1, fun k _ product => ?_⟩
  obtain ⟨y, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 product
  have local_hull (i) : ImagesInHull (0 + ε) (ε * k + D') ((𝒱.valuedPoint i).boundBaseChange
      (∑ l, (y l).1, ∑ l, u (y l) i)) ((𝒱.valuedPoint i).boundBaseChange '' (k • Z)) := by
    rw [prod_mk_sum, map_sum, Set.image_nsmul]
    refine (hull i k _ ?_).mono le_rfl (by grw [le i]) le_rfl
    exact Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨y l, mem l, rfl⟩, rfl⟩
  have total : (∑ l, (y l).1).mass ≤ exp (∑ l, h (y l)) :=
    mass_sum_le_exp fun l => mass_le _ (mem l)
  have sum_eq : ∑ l, y l =
      (∑ l, (y l).1, ∑ i, 𝒱.weight i * ∑ l, u (y l) i + 𝒱.massCoeff * ∑ l, h (y l)) := by
    simp [mul_sum, sum_comm (γ := 𝒱.ι), ← sum_add_distrib, eq, mem, prod_mk_sum]
  rw [sum_eq]
  exact (imagesInHull_of_forall_valuedPoint total local_hull (by linarith)).mono
    (le_add_of_nonneg_right hε.le) le_rfl le_rfl

end WeightedValuedPoints

noncomputable def Functional.adelicLogBounds (F : Functional (𝓞 K) P) (𝒱 : WeightedValuedPoints K) :
    AddSubmonoid (TensorClass (𝓞 K) P × ℝ) where
  carrier := 𝒱.adelicLogBounds F.logBounds
  zero_mem' := 𝒱.zero_mem_adelicLogBounds (zero_mem _)
  add_mem' hy hy' := 𝒱.add_mem_adelicLogBounds hy hy' (by simp)

end Tensor
