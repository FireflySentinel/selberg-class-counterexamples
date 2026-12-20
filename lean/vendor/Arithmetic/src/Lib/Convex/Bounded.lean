module

public import Mathlib

@[expose] public section

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}

theorem ConvexOn.le_of_eventually_le_on_ray {S : Set E} (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S)
    {M : ℝ} (far : ∀ᶠ t : ℝ in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) :
    f y ≤ f x := by
  have limit : Tendsto (fun s : ℝ ↦ (1 - s) * f x + s * M) (𝓝[>] 0) (𝓝 (f x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto limit ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually far, Ioo_mem_nhdsGT one_pos]
    with s ⟨mem, le⟩ hs
  calc f y = f ((1 - s) • x + s • (x + s⁻¹ • (y - x))) := by
        simp [hs.1.ne', sub_smul, ← add_assoc]
    _ ≤ (1 - s) * f x + s * f (x + s⁻¹ • (y - x)) :=
        hf.2 hx mem (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel ..)
    _ ≤ _ := by bound [hs.1]

theorem ConvexOn.eq_of_forall_le (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (le : ∀ x, f x ≤ M)
    (x y : E) : f x = f y :=
  have all (x y) : f y ≤ f x := hf.le_of_eventually_le_on_ray trivial (M := M) (by simp [le])
  (all y x).antisymm (all x y)

theorem ConvexOn.apply_add_eq_of_le_on_line (hf : ConvexOn ℝ Set.univ f) {v : E} {c : ℝ}
    (line : ∀ t : ℝ, f (t • v) ≤ t * c) (x : E) : f (x + v) = f x + c := by
  have convex : ConvexOn ℝ .univ fun t : ℝ => f (x + t • v) - t * c :=
    ((hf.translate_right x).comp_linearMap (.toSpanSingleton ℝ E v)).sub
      ((LinearMap.toSpanSingleton ℝ ℝ c).concaveOn convex_univ)
  have bounded (t : ℝ) : f (x + t • v) - t * c ≤ f ((2 : ℝ) • x) / 2 := by
    have midpoint : f (x + t • v) ≤ 2⁻¹ * f ((2 : ℝ) • x) + 2⁻¹ * f ((2 * t) • v) := by
      simpa [smul_smul] using hf.2 (Set.mem_univ ((2 : ℝ) • x)) (Set.mem_univ ((2 * t) • v))
        one_half_pos.le one_half_pos.le (add_halves 1)
    linarith [line (2 * t)]
  simpa [sub_eq_iff_eq_add] using convex.eq_of_forall_le bounded 1 0
