module

public import Lib.CatZero.Basic

@[expose] public section

open Set Filter Topology NNReal

namespace CatZeroCone.IsConvex

variable {X : Type*} [CatZeroCone X] {K : Set X} {φ : X → ℝ}
  (convex : IsConvex K) (closed : IsClosed K) (nonempty : K.Nonempty)
include convex closed nonempty

theorem exists_add_dist_sq_le (continuous : Continuous φ) (bounded : BddBelow (φ '' K))
    (strong : ∀ x y, ∀ a b : ℝ≥0, a + b = 1 →
      φ (a • x ∔ b • y) ≤ a * φ x + b * φ y - a * b * dist x y ^ 2) :
    ∃ p ∈ K, ∀ y ∈ K, φ p + dist p y ^ 2 ≤ φ y := by
  let r := sInf (φ '' K)
  let e (x) := √(φ x - r)
  have least {x} (hx : x ∈ K) : r ≤ φ x := csInf_le bounded (mem_image_of_mem φ hx)
  have e_sq {x} (hx : x ∈ K) : e x ^ 2 = φ x - r := Real.sq_sqrt (sub_nonneg.2 (least hx))
  have near {x y} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ e x + e y := by
    have cross : (dist x y ^ 2 - e x ^ 2 - e y ^ 2) / 2 ≤ e y * e x := by
      refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
      have sum : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field
      have between := (least (convex x hx y hy _ _ sum)).trans (strong x y _ _ sum)
      push_cast at between
      field_simp at between
      rw [mul_pow, e_sq hx, e_sq hy]
      linarith
    exact le_of_sq_le_sq (by linarith) (by positivity)
  obtain ⟨s, -, s_lim, values⟩ := exists_seq_tendsto_sInf (nonempty.image φ) bounded
  choose u u_mem u_eq using values
  have small : Tendsto (e ∘ u) atTop (𝓝 0) := by
    simpa [e, r, Function.comp_def, u_eq] using (s_lim.sub_const r).sqrt
  have cauchy : CauchySeq u := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => near (u_mem _) (u_mem _))
      (by simpa [← prod_atTop_atTop_eq] using (small.comp tendsto_fst).add (small.comp tendsto_snd))
  obtain ⟨p, mem, lim⟩ := cauchySeq_tendsto_of_isComplete closed.isComplete u_mem cauchy
  have value : φ p = r := tendsto_nhds_unique (((continuous.tendsto p).comp lim).congr u_eq) s_lim
  refine ⟨p, mem, fun y hy => ?_⟩
  grw [near mem hy]
  simp [e_sq hy, e, value]

theorem exists_nearest (x : X) : ∃ p ∈ K, ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  convex.exists_add_dist_sq_le closed nonempty (by fun_prop)
    ⟨0, forall_mem_image.2 fun _ _ => sq_nonneg _⟩ fun y z _ _ sum =>
      dist_combination_sq_le sum x y z

end CatZeroCone.IsConvex
