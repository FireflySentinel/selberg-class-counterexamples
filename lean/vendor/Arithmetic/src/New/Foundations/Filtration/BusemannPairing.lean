module

public import Lib.CatZero.Basic
public import Lib.CatZero.Ultralimit

@[expose] public section

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ν : ℝ}

variable (X ν) in

structure BusemannPairing where
  pair : X → X → ℝ
  weight_nonneg : 0 ≤ ν
  inner_le : ∀ y x, ν * ⟪y, x⟫ ≤ pair y x
  smul_left : ∀ (t : ℝ≥0) y x, pair (t • y) x = t * pair y x
  four_points : ∀ y y' x x', pair y x - pair y' x - (pair y x' - pair y' x') ≤
    ν * (dist y y' ^ 2 / 2) + (ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - pair x x')

namespace BusemannPairing

variable (P : BusemannPairing X ν) (y y' x w x' : X)

@[simp] theorem zero_left : P.pair 0 x = 0 := by simpa using P.smul_left 0 0 x

theorem pair_le_mul_sq_add_sq : P.pair y x ≤ ν * ((‖y‖ ^ 2 + ‖x‖ ^ 2) / 2) := by
  simpa using P.four_points 0 0 y x

theorem pair_self : P.pair x x = ν * ‖x‖ ^ 2 :=
  le_antisymm (by simpa using P.pair_le_mul_sq_add_sq x x) (inner_self x ▸ P.inner_le x x)

theorem zero_right : P.pair y 0 = 0 := by
  refine le_antisymm (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
    (by simpa using P.inner_le y 0)
  have young := P.pair_le_mul_sq_add_sq (t • y) 0
  rw [smul_left, norm_smul, norm_zero] at young
  linarith

noncomputable def defect : ℝ := ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - P.pair x x'

theorem defect_nonneg : 0 ≤ P.defect x x' := sub_nonneg.2 (P.pair_le_mul_sq_add_sq x x')

theorem defect_le_dist_sq : 2 * P.defect x x' ≤ ν * dist x x' ^ 2 := by
  grw [defect, ← P.inner_le, dist_sq_eq]
  linarith

theorem sub_sub_le_sqrt :
    P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
      dist y y' * √(ν * (2 * P.defect x x')) := by
  rw [Real.sqrt_mul P.weight_nonneg, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
  have scaled : t * (P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x')) ≤
      ν * ((t * dist y y') ^ 2 / 2) + P.defect x x' := by
    simpa only [mul_sub, ← smul_left, ← dist_smul_smul] using! P.four_points ..
  simp only [mul_pow, Real.sq_sqrt, P.weight_nonneg, mul_nonneg zero_le_two (defect_nonneg ..)]
  linarith

theorem sub_sub_le : P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
    dist y y' * (ν * dist x x') := by
  have weight_nonneg := P.weight_nonneg
  grw [sub_sub_le_sqrt, defect_le_dist_sq, ← mul_assoc ν, ← sq, ← mul_pow,
    Real.sqrt_sq (by positivity)]

theorem pair_sub_pair_le_mul_dist_left : P.pair y x - P.pair y' x ≤ ν * ‖x‖ * dist y y' := by
  simpa [zero_right, norm_def, mul_comm] using P.sub_sub_le y y' x 0

theorem pair_sub_pair_le_mul_dist_right : P.pair y x - P.pair y x' ≤ ‖y‖ * (ν * dist x x') := by
  simpa [norm_def] using P.sub_sub_le y 0 x x'

theorem abs_pair_sub_le : |P.pair y x - P.pair y' x'| ≤
    ν * ‖x‖ * dist y y' + ‖y'‖ * (ν * dist x x') := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.pair_sub_pair_le_mul_dist_left y y' x, P.pair_sub_pair_le_mul_dist_right y' x x']
  · rw [dist_comm, dist_comm x]
    linarith [P.pair_sub_pair_le_mul_dist_left y' y x, P.pair_sub_pair_le_mul_dist_right y' x' x]

@[fun_prop] theorem continuous_pair : Continuous (P.pair · x) :=
  (LipschitzWith.of_le_add_mul' (ν * ‖x‖) fun y y' => by
    linarith [P.pair_sub_pair_le_mul_dist_left y y' x]).continuous

theorem abs_pair_le : |P.pair y x| ≤ ν * ‖x‖ * ‖y‖ := by
  simpa [norm_def y] using P.abs_pair_sub_le y 0 x x

theorem pair_coneAdd_le : P.pair (y ∔ x) x ≤ P.pair x x + ν * (⟪y, x⟫ + ‖y‖ ^ 2 / 2) := by
  grw [pair_self, pair_le_mul_sq_add_sq, norm_coneAdd_sq]
  exact le_of_eq (by ring)

variable {w x x'}

theorem pair_eq_of_defect_nonpos (h : P.defect x x' ≤ 0) : P.pair y x = P.pair y x' := by
  simpa [h.antisymm (P.defect_nonneg ..), ← le_antisymm_iff] using
    And.intro (P.sub_sub_le_sqrt y 0 x x') (P.sub_sub_le_sqrt 0 y x x')

theorem _root_.CatZeroCone.mul_inner_le_of_lipschitz (nonneg : 0 ≤ ν) {A B : ℝ}
    (lipschitz : ∀ t : ℝ≥0, A - t * B ≤ dist w (t • y) * (ν * ‖w‖)) (gain : ν * ‖w‖ ^ 2 ≤ A) :
    ν * ⟪w, y⟫ ≤ B := by
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
  have mixed := calc 2 * (A - t * B)
    _ ≤ ν * (2 * dist w (t • y) * ‖w‖) := by linarith [lipschitz t]
    _ ≤ ν * (dist w (t • y) ^ 2 + ‖w‖ ^ 2) := by grw [two_mul_le_add_sq]
  rw [dist_sq_eq, norm_smul, inner_smul_right] at mixed
  linarith

theorem pair_add_inner_le_pair_coneAdd_of_pair_le (exact : P.pair w x ≤ ν * ⟪w, x⟫) :
    P.pair y x + ν * ⟪w, y⟫ ≤ P.pair y (x ∔ w) := by
  let increase (y) := P.pair y (x ∔ w) - P.pair y x
  have lipschitz (t : ℝ≥0) := calc increase w - t * increase y
    _ = increase w - increase (t • y) := by simp only [increase, smul_left, mul_sub]
    _ ≤ dist w (t • y) * (ν * ‖w‖) := by
        grw [sub_sub_sub_comm, P.sub_sub_le, dist_comm _ x, dist_self_coneAdd]
  have gain := calc ν * ‖w‖ ^ 2
    _ = ν * ⟪w, x ∔ w⟫ - ν * ⟪w, x⟫ := by simp [coneAdd_comm x, inner_self_coneAdd, mul_add]
    _ ≤ increase w := sub_le_sub (P.inner_le ..) exact
  exact le_sub_iff_add_le'.1 (mul_inner_le_of_lipschitz y P.weight_nonneg lipschitz gain)

noncomputable def ofPoint (Ξ : X) : BusemannPairing X 1 where
  pair y x := ⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫
  weight_nonneg := zero_le_one
  inner_le y x := by linarith [inner_add_inner_le y Ξ x]
  smul_left t y x := by simp only [inner_smul_left, mul_sub]
  four_points y y' x x' := by
    have cosines : dist (Ξ ∔ x) (Ξ ∔ x') ^ 2 ≤ ‖x'‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, Ξ ∔ x'⟫ - ⟪x, Ξ⟫) := by
      grw [dist_comm, dist_coneAdd_sq_le, dist_comm, dist_self_coneAdd]
    linarith [inner_sub_sub_add_le_dist_mul_dist y y' (Ξ ∔ x) (Ξ ∔ x'),
      two_mul_le_add_sq (dist y y') (dist (Ξ ∔ x) (Ξ ∔ x'))]

def comap {f : Y → X} (hf : IsNormPreservingContraction f) : BusemannPairing Y ν :=
  have weight_nonneg := P.weight_nonneg
  { pair y x := P.pair (f y) (f x)
    weight_nonneg
    inner_le y x := by grw [hf.inner_le_inner_map, P.inner_le]
    smul_left t y x := by rw [hf.map_smul, P.smul_left]
    four_points y y' x x' := by grw [P.four_points, hf.dist_le, hf.map_norm, hf.map_norm] }

open Ultralimit

variable {I : Type*} {𝒰 : Ultrafilter I} {Z : I → Type*} [∀ i, CatZeroCone (Z i)]
  (Q : ∀ i, BusemannPairing (Z i) ν) {u v : ∀ i, Z i} {ξ η : Ultralimit 𝒰 Z}

theorem tendsto_limUnder_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰
      (𝓝 (limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i))) := by
  have hξ := ξ.represents_out
  have hη := η.represents_out
  have bound : Tendsto (fun i => ν * ‖ξ.out i‖ * ‖η.out i‖) 𝒰 (𝓝 (ν * ‖ξ‖ * ‖η‖)) :=
    (hξ.tendsto_norm.const_mul ν).mul hη.tendsto_norm
  have limit : Tendsto (fun i => (Q i).pair (η.out i) (ξ.out i)) 𝒰 _ :=
    𝒰.tendsto_limUnder_of_norm_le
    ((bound.eventually_le_const (lt_add_one _)).mono fun i => (abs_pair_le ..).trans)
  have error : Tendsto (fun i => ν * ‖ξ.out i‖ * dist (η.out i) (v i) +
      ‖v i‖ * (ν * dist (ξ.out i) (u i))) 𝒰 (𝓝 0) := by
    simpa using ((hξ.tendsto_norm.const_mul ν).mul (hη.tendsto_dist hv)).add
      (hv.tendsto_norm.mul ((hξ.tendsto_dist hu).const_mul ν))
  exact limit.congr_dist (squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_pair_sub_le ..) error)

variable (𝒰) in

noncomputable def ultralimit : BusemannPairing (Ultralimit 𝒰 Z) ν :=
  have pair (η ξ : Ultralimit 𝒰 Z) := tendsto_limUnder_pair Q η.represents_out ξ.represents_out
  have inner (η ξ : Ultralimit 𝒰 Z) := η.represents_out.tendsto_inner ξ.represents_out
  have norm_sq (ξ : Ultralimit 𝒰 Z) := ξ.represents_out.tendsto_norm.pow 2
  have dist_sq (ξ η : Ultralimit 𝒰 Z) := (ξ.represents_out.tendsto_dist η.represents_out).pow 2
  { pair η ξ := limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i)
    weight_nonneg := (nonempty_of_neBot (𝒰 : Filter I)).elim (Q · |>.weight_nonneg)
    inner_le η ξ := by
      exact le_of_tendsto_of_tendsto' ((inner η ξ).const_mul ν) (pair η ξ)
        fun i => (Q i).inner_le ..
    smul_left t η ξ := by
      refine tendsto_nhds_unique
        (tendsto_limUnder_pair Q (η.represents_out.smul t) ξ.represents_out) ?_
      simpa only [smul_left] using (pair η ξ).const_mul (t : ℝ)
    four_points η η' ξ ξ' := by
      refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
        (Q i).four_points (η.out i) (η'.out i) (ξ.out i) (ξ'.out i)
      all_goals apply_rules (transparency := .reducible)
        [Tendsto.add, Tendsto.sub, Tendsto.const_mul, Tendsto.div_const] }

theorem tendsto_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰 (𝓝 ((ultralimit 𝒰 Q).pair η ξ)) :=
  tendsto_limUnder_pair Q hv hu

end BusemannPairing

end CatZeroCone
