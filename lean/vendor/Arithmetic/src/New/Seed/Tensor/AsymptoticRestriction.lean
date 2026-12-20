module

public import Lib.Analysis.TensorPowerTrick
public import Lib.Growth.Logarithm
public import New.Seed.Tensor.Hull

@[expose] public section

open Finset Filter Real NumberField
open scoped Pointwise

section Sumsets

variable {M : Type*} [AddCommMonoid M] {B U : Set M} {n : ℕ} {p : M}

theorem Set.Finite.nsmul (hB : B.Finite) (n : ℕ) : (n • B).Finite := by
  induction n <;> simp [succ_nsmul, Set.Finite.add, *]

theorem Set.exists_mem_add_of_mem_nsmul_union (hp : p ∈ n • (B ∪ U)) :
    ∃ k j, k + j = n ∧ p ∈ k • B + j • U := by
  classical
  obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 hp
  refine ⟨_, _, (card_filter_add_card_filter_not (f · ∈ B)).trans (card_fin n), ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (f · ∈ B), ← sum_const, ← sum_const]
  exact Set.add_mem_add (Set.finsetSum_mem_finsetSum _ _ _ (by simp))
    (Set.finsetSum_mem_finsetSum _ _ _ fun l hl => (mem l).resolve_left (mem_filter.1 hl).2)

theorem Set.nsmul_add_nsmul_subset {k j : ℕ} : k • B + j • U ⊆ (k + j) • (B ∪ U) := by
  grw [add_nsmul]
  gcongr <;> simp

end Sumsets

namespace Tensor

open TensorClass

variable {K : Type} [ValuedSeminormedRing K] {V W : Type} {δ δ' ε x : ℝ} {m : ℕ}
  {a : TensorClass K V} {p q : TensorClass K V × ℝ} {B C C' U U' : Set (TensorClass K V × ℝ)}

variable (δ B C) in

def IsAsympRestriction : Prop := ∃ C' ⊆ C, C'.Finite ∧
  ∀ ε > 0, ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C')

scoped notation:50 p:51 " ≼ " B:51 => IsAsympRestriction 0 {p} B

namespace IsAsympRestriction

theorem exists_forall_imagesInHull (h : IsAsympRestriction δ B C) (hε : 0 < ε) :
    ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C) :=
  h.elim fun _ ⟨subset, _, hull⟩ => (hull ε hε).imp fun _ hull k p hp =>
    (hull k p hp).mono le_rfl le_rfl (Set.nsmul_subset_nsmul_left subset)

theorem mono (h : IsAsympRestriction δ B C) (subset : C ⊆ C') : IsAsympRestriction δ B C' :=
  h.imp fun _ => .imp_left (·.trans subset)

theorem exists_finite (h : IsAsympRestriction δ B C) :
    ∃ C' ⊆ C, C'.Finite ∧ IsAsympRestriction δ B C' :=
  h.imp fun C' ⟨subset, finite, hull⟩ => ⟨subset, finite, C', le_rfl, finite, hull⟩

theorem of_forall_pos (finite : C.Finite) (h : ∀ δ > 0, IsAsympRestriction δ B C) :
    IsAsympRestriction 0 B C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := (h _ (half_pos hε)).exists_forall_imagesInHull (half_pos hε)
  exact ⟨D, fun k p hp => (hull k p hp).mono (by simp) (by grw [half_le_self hε.le]) le_rfl⟩

theorem trans_add (h : IsAsympRestriction δ B C) (h' : IsAsympRestriction δ' C C') :
    IsAsympRestriction (δ + δ') B C' := by
  obtain ⟨C₀, subset, finite, second⟩ := h'
  refine ⟨C₀, subset, finite, fun ε hε => ?_⟩
  obtain ⟨D, first⟩ := h.exists_forall_imagesInHull (half_pos hε)
  obtain ⟨D', second⟩ := second _ (half_pos hε)
  exact ⟨D + D', fun k p hp =>
    ((first k p hp).trans (second k)).mono (by linarith) (by linarith) le_rfl⟩

theorem reposition {W' : Type} {f : V → W} {g : V → W'} {B C}
    (h : IsAsympRestriction δ {(.push f a, x)} B) (finite : C.Finite)
    (placed : ∀ k : ℕ, ∀ q ∈ k • B, ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • C) :
    IsAsympRestriction δ {(.push g a, x)} C := by
  refine ⟨C, le_rfl, finite, fun ε hε => (h.exists_forall_imagesInHull hε).imp fun D => ?_⟩
  simp only [Set.nsmul_singleton, Set.mem_singleton_iff, forall_eq, Prod.smul_mk, ← map_nsmul]
  exact fun hull k => (hull k).reposition (placed k)

theorem of_nsmul_of_finite (h : IsAsympRestriction δ {m • p} (m • C)) (hm : 0 < m)
    (finite : C.Finite) : IsAsympRestriction δ {p} (insert 0 C) := by
  obtain ⟨d, dropped⟩ : ∃ d, ∀ r < m, ImagesInHull 0 d (r • p) {0} :=
    ((Set.finite_lt_nat m).eventually_all.2
      fun r _ => ImagesInHull.eventually_singleton_zero (r • p)).exists
  refine ⟨_, le_rfl, finite.insert 0, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := h.exists_forall_imagesInHull hε
  refine ⟨d + D, fun k => ?_⟩
  suffices ImagesInHull (0 + (δ + ε)) (d + (ε * k + D)) (k • p) (k • insert 0 C) by
    simpa [add_left_comm]
  let j := k / m
  obtain ⟨n, mass_le⟩ : ∃ n : ℕ, (j • m • p).1.mass ≤ exp n :=
    (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
  have rounded : ImagesInHull 0 d (k • p) {j • m • p} := by
    simpa [j, ← mul_nsmul, ← add_nsmul, Nat.mod_add_div] using
      (dropped (k % m) (k.mod_lt hm)).add_right le_rfl mass_le
  have filled : j • m • C ⊆ k • insert 0 C :=
    mul_nsmul C .. ▸ Set.nsmul_subset_nsmul (C.subset_insert 0) (.inl rfl) (k.mul_div_le m)
  have power : ImagesInHull (δ + ε) (ε * k + D) (j • m • p) (k • insert 0 C) :=
    (hull j _ (by simp)).mono le_rfl (by grw [← k.div_le_self m]) filled
  exact rounded.trans (by simpa)

theorem add_union (h : IsAsympRestriction 0 B C) (hU : U.Finite) (hU' : U'.Finite) :
    IsAsympRestriction 0 (B + U ∪ U') (C + U ∪ U') := by
  obtain ⟨C, subset, finite, h⟩ := h
  refine ⟨C + U ∪ U', by gcongr, (finite.add hU).union hU', fun ε hε => ?_⟩
  obtain ⟨m, mass_le⟩ := ((hU.union hU').eventually_all.2
    fun u _ => tendsto_exp_atTop.eventually_ge_atTop u.1.mass).natCast_atTop.exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (m + 1)
  refine (h η hη).imp fun D hull n _ mem => ?_
  obtain ⟨k, j, rfl, split⟩ := Set.exists_mem_add_of_mem_nsmul_union mem
  rw [nsmul_add, add_assoc] at split
  obtain ⟨p, hp, u, hu : u ∈ k • U + j • U', rfl⟩ := split
  have light : u.1.mass ≤ exp ↑((k + j) * m) := by
    obtain ⟨f, hf, rfl⟩ := Set.mem_nsmul_iff_sum.1 (Set.nsmul_add_nsmul_subset hu)
    simpa [Prod.fst_sum] using mass_sum_le_exp fun l => mass_le _ (hf l)
  have loss : η * k + D + η * ((k + j) * m) ≤ ε * (k + j) + D := by
    grw [← small]
    linarith [mul_nonneg hη.le j.cast_nonneg]
  have exponent : 0 + η ≤ 0 + ε := by nlinarith
  refine ((hull k p hp).add_right (by positivity) light).mono exponent (by simpa using loss) ?_
  calc (· + u) '' (k • C) ⊆ k • C + (k • U + j • U') := Set.image_subset_image2_left hu
    _ = k • (C + U) + j • U' := by rw [nsmul_add, add_assoc]
    _ ⊆ _ := Set.nsmul_add_nsmul_subset

theorem add_right (h : p ≼ B) (u) : p + u ≼ (· + u) '' B := by
  simpa using h.add_union (Set.finite_singleton u) Set.finite_empty

theorem union_right (h : IsAsympRestriction 0 B C) (hU : U.Finite) :
    IsAsympRestriction 0 (B ∪ U) (C ∪ U) := by simpa using h.add_union Set.finite_zero hU

theorem of_subset (hB : B.Finite) (subset : B ⊆ C) : IsAsympRestriction 0 B C :=
  ⟨B, subset, hB, fun ε hε =>
    ⟨0, fun k p mem => .of_le le_rfl le_rfl mem (by positivity) (by positivity)⟩⟩

theorem of_forall (hB : B.Finite) (h : ∀ q ∈ B, q ≼ C) : IsAsympRestriction 0 B C := by
  induction B, hB using Set.Finite.induction_on with
  | empty => exact of_subset Set.finite_empty C.empty_subset
  | @insert q B _ hB ih =>
    obtain ⟨new, others⟩ := Set.forall_mem_insert.1 h
    obtain ⟨C₀, subset, finite, new⟩ := new.exists_finite
    have first : IsAsympRestriction 0 ({q} ∪ B) (B ∪ C₀) :=
      (new.union_right hB).mono (Set.union_comm ..).le
    have second : IsAsympRestriction 0 (B ∪ C₀) C :=
      ((ih others).union_right finite).mono (Set.union_subset le_rfl subset)
    simpa using first.trans_add second

theorem trans (h : IsAsympRestriction δ B C) (h' : ∀ q ∈ C, q ≼ C') :
    IsAsympRestriction δ B C' := by
  obtain ⟨C₀, subset, finite, first⟩ := h.exists_finite
  simpa using first.trans_add (of_forall finite fun q hq => h' q (subset hq))

theorem of_polynomial (finite : C.Finite) (d : ℕ)
    (h : ∀ k : ℕ, ImagesInHull 0 (log ((k + 1) ^ d : ℕ)) (k • p) (k • C)) : p ≼ C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ⟨ε + ε⁻¹ * d ^ 2, fun k => ?_⟩⟩
  have loss : log ((k + 1) ^ d : ℕ) ≤ ε * k + (ε + ε⁻¹ * d ^ 2) := by
    simpa [add_mul, add_assoc, mul_comm ε] using
      mul_log_le_div_add k.cast_add_one_pos.le d.cast_nonneg (inv_pos.2 hε)
  simpa using (h k).mono hε.le loss le_rfl

theorem scale {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ} {B t}
    (h : IsAsympRestriction δ {p} B) (ht : 0 ≤ t) (le : t * δ ≤ δ') :
    IsAsympRestriction δ' {scaleLogBound (𝓞 K) V t p} (scaleLogBound (𝓞 K) V t '' B) := by
  obtain ⟨C, subset, finite, hull⟩ := h
  refine ⟨_, Set.image_mono subset, finite.image _, fun ε hε => ?_⟩
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + t)
  have ⟨η_le, mul_le⟩ : η ≤ ε ∧ t * η ≤ ε := by constructor <;> nlinarith
  obtain ⟨D, hull⟩ := hull η hη
  refine ⟨max D (t * D), fun k => ?_⟩
  have loss : η * k + D ≤ ε * k + max D (t * D) := by grw [η_le, ← le_max_left]
  have scaled : t * (η * k + D) ≤ ε * k + max D (t * D) := by
    grw [← mul_le, ← le_max_right, mul_add, mul_assoc]
  simp only [← Set.image_singleton, ← Set.image_nsmul, Set.forall_mem_image]
  exact fun q hq => ((hull k q hq).scale ht loss scaled).mono (by linarith) le_rfl le_rfl

end IsAsympRestriction

theorem isAsympRestriction_of_le (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ {q} := by
  refine .of_polynomial (Set.finite_singleton q) 0 fun k => ?_
  exact .of_le (nsmul_le_nsmul_right le k) (nsmul_le_nsmul_right le' k) (u := k • q) (by simp)
    le_rfl (by simp)

theorem isAsympRestriction_of_mem (hp : p ∈ B) : p ≼ B :=
  .of_subset (Set.finite_singleton p) (by simpa)

theorem isAsympRestriction_zero_nsmul (hm : 0 < m) : p ≼ {0, m • p} :=
  have power : m • p ∈ m • ({0, m • p} : Set _) := Set.subset_nsmul (by simp) hm.ne' (by simp)
  ((isAsympRestriction_of_mem power).of_nsmul_of_finite hm (by simp)).mono (by simp)

theorem isAsympRestriction_mono (h : q ≼ B) (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ B :=
  (isAsympRestriction_of_le le le').trans (by simpa)

theorem IsAsympRestriction.add (hp : p ≼ B) (hq : q ≼ C) : p + q ≼ B + C := by
  refine (hp.add_right q).trans (Set.forall_mem_image.2 fun u hu => ?_)
  rw [add_comm, add_comm B]
  exact (hq.add_right u).mono (Set.image_subset_image2_left hu)

theorem isAsympRestriction_push {ρ : V → W} {C} (h : p ≼ B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ p.1, p.2) ≼ C := by
  obtain ⟨B₀, subset, finite, h⟩ := h.exists_finite
  let move := (TensorClass.push ρ (K := K)).prodMap (.id ℝ)
  have unmoved : (.push id p.1, p.2) ≼ B₀ := by simpa
  have placed (k : ℕ) (q) (hq : q ∈ k • B₀) :
      ∃ r, r ∘ id = ρ ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • move '' B₀ :=
    ⟨ρ, rfl, q.2, le_rfl, (Set.image_nsmul ..).le ⟨q, hq, rfl⟩⟩
  have moved : (.push ρ p.1, p.2) ≼ move '' B₀ := unmoved.reposition (finite.image _) placed
  exact moved.mono (Set.image_subset_iff.2 (subset.trans maps))

end Tensor
