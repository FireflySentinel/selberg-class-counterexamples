module

public import New.Model.Geodesic.Convexity
public import New.Model.Geodesic.Compactness
public import Lib.Convex.Bounded

@[expose] public section

open Finset Filter Topology

abbrev Plane : Type := ℝ × ℝ

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {V : Type}

namespace Functional

variable {f : Functional K Plane} {v : Plane} {σ : ℝ}

variable (f v σ) in

def HasSpeedAlong : Prop := ∀ p (s : ℝ), f.dist p (p + s • v) = |s| * σ

theorem HasSpeedAlong.isBetween (h : f.HasSpeedAlong v σ) (p) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    f.IsBetween r (p + a • v) (p + ((1 - r) * a + r * b) • v) (p + b • v) := by
  have line (a b : ℝ) : f.dist (p + a • v) (p + b • v) = |b - a| * σ := by
    simpa [add_assoc, ← add_smul] using h (p + a • v) (b - a)
  have first : (1 - r) * a + r * b - a = r * (b - a) := by ring
  have last : b - ((1 - r) * a + r * b) = (1 - r) * (b - a) := by ring
  simp [isBetween_iff, line, first, last, abs_of_nonneg, hr.1, hr.2, mul_assoc]

theorem HasSpeedAlong.comap_add_smul (h : f.HasSpeedAlong v σ) {b : Plane → ℝ}
    (bounded : ∀ p w, f.dist p (p + w) ≤ b w) (s : ℝ) : f.comap (· + s • v) = f :=
  DFunLike.ext _ _ fun a => by
    have convex : ConvexOn ℝ .univ fun s : ℝ => f.comap (· + s • v) a := by
      refine ⟨convex_univ, fun x _ y _ r' r hr' hr sum => ?_⟩
      obtain rfl : r' = 1 - r := eq_sub_of_add_eq sum
      have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hr'⟩
      exact (f.comap_le_of_isBetween a mem fun p => h.isBetween p x y mem).trans
        (Real.geom_mean_le_arith_mean2_weighted hr' hr (nonneg ..) (nonneg ..) sum)
    obtain ⟨M, le⟩ := exists_apply_le_of_dist_le a 0 b
    have upper (s : ℝ) : f.comap (· + s • v) a ≤ M :=
      le _ fun p => by simpa [add_comm] using bounded (s • v) p
    simpa using convex.eq_of_forall_le upper s 0

end Functional

variable (K) in

structure GeodesicFunctional extends Functional K Plane where
  norm : Seminorm ℝ Plane
  norm_pos : ∀ p ≠ 0, 0 < norm p
  dist_eq_norm_sub (p q) : toFunctional.dist p q = norm (q - p)

namespace GeodesicFunctional

open Functional

noncomputable instance : CoeFun (GeodesicFunctional K) fun _ => TensorClass K Plane → ℝ :=
  ⟨(·.toFunctional)⟩

variable (F : GeodesicFunctional K)

theorem hasSpeedAlong (v : Plane) : F.HasSpeedAlong v (F.norm v) := fun p s => by
  simp [F.dist_eq_norm_sub, map_smul_eq_mul]

theorem isBetween (p q : Plane) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    F.IsBetween r p ((1 - r) • p + r • q) q := by
  convert (F.hasSpeedAlong (q - p)).isBetween p 0 1 hr using 1 <;> module

theorem comap_le_rpow_mul_rpow (a : TensorClass K V) (y y' : V → Plane) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hsr : s + r = 1) :
    F.comap (s • y + r • y') a ≤ F.comap y a ^ s * F.comap y' a ^ r := by
  obtain rfl : s = 1 - r := eq_sub_of_add_eq hsr
  have r_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.mp hs⟩
  exact F.comap_le_of_isBetween a r_mem fun v => F.isBetween _ _ r r_mem

theorem comap_add_const (y : V → Plane) (c : Plane) : F.comap (y · + c) = F.comap y := by
  have slide : F.comap (· + (1 : ℝ) • c) = F.toFunctional :=
    (F.hasSpeedAlong c).comap_add_smul (b := F.norm) (by simp [F.dist_eq_norm_sub]) 1
  simpa using! congrArg (comap · y) slide

theorem exists_mul_norm_le : ∃ c > 0, ∀ p, c * ‖p‖ ≤ F.norm p := by
  obtain ⟨q, hq, least⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn (by simp)
    F.norm.convexOn.locallyLipschitz.continuous.continuousOn
  refine ⟨F.norm q, F.norm_pos q (ne_zero_of_mem_unit_sphere ⟨q, hq⟩), fun p => ?_⟩
  obtain rfl | ne := eq_or_ne p 0
  · simp
  · simpa [map_smul_eq_mul, le_inv_mul_iff₀', ne] using
      least (a := ‖p‖⁻¹ • p) (by simp [norm_smul, ne])

class IsHomogeneous : Prop where
  comap_smul {V : Type} (y : V → Plane) (a : TensorClass K V) {t : ℝ} (ht : 0 < t) :
    F.comap (t • y) a = F.comap y a ^ t

theorem curvature_pos {e u : Plane} {κ : ℝ} (ne : e ≠ 0) (unit : F.norm u = 1)
    (expansion : ∀ x, Tendsto (fun y => y * (F.norm (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2))) :
    0 < κ := by
  let k (y : ℝ) := max (y * (F.norm (e + y • u) - y)) (y * (F.norm (y • u - e) - y))
  have limit : Tendsto k atTop (𝓝 κ) := by
    simpa [neg_add_eq_sub] using (expansion 1).max (expansion (-1))
  have close : ∀ᶠ y in atTop, F.dist (-e) e ^ 2 ≤ 64 ^ 2 * (k y + (k y / y) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    set d := y + k y / y
    have near : F.norm (e + y • u) ≤ d ∧ F.norm (y • u - e) ≤ d := by
      simp [d, k, ← sub_le_iff_le_add', le_div_iff₀' hy]
    have height : F.dist (-(y • u)) (y • u) = 2 * y := by
      simp [F.dist_eq_norm_sub, ← two_smul ℝ, map_smul_eq_mul, abs_of_pos hy, unit]
    calc _ ≤ 32 ^ 2 * (2 * d) * (2 * d - F.dist (-(y • u)) (y • u)) := by
          apply F.uniform_convexity (r := 1 / 2) <;>
            norm_num [F.dist_eq_norm_sub, neg_add_eq_sub, add_comm _ e, near, ← mul_assoc]
      _ = _ := by
          simp only [height, d]
          field
  have apart : 0 < F.dist (-e) e :=
    F.dist_eq_norm_sub .. ▸ F.norm_pos _ (by simpa [← two_smul ℝ])
  have square : Tendsto (fun y => (k y / y) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (limit.div_atTop tendsto_id).pow 2
  linarith [ge_of_tendsto ((limit.add square).const_mul _) close, pow_pos apart 2]

class IsCurved : Prop where
  norm_zero_one : F.norm (0, 1) = 1
  tendsto_mul_norm_sub (x) : Tendsto (fun y => y * (F.norm (x, y) - y)) atTop (𝓝 (x ^ 2))

@[simp] theorem norm_zero_mk [F.IsCurved] (y : ℝ) : F.norm (0, y) = |y| := by
  simpa [IsCurved.norm_zero_one] using map_smul_eq_mul F.norm y (0, 1)

end GeodesicFunctional

end Tensor
