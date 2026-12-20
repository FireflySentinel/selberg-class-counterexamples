module

public import New.Foundations.Filtration.BusemannPairing
public import Lib.ValuedLattice.RealFiltration.LimitMap

@[expose] public section

open Filter Topology RealFiltration CatZeroCone.Ultralimit CatZeroCone
open scoped NNReal RealInnerProductSpace

structure FiltrationPairing (L : Type*) [CompleteMetricLattice L] (ν : ℝ) extends
    BusemannPairing (RealFiltration L) ν where
  eq_lovasz : ∀ {y}, y.IsFinite → ∀ x, pair y x = y.lovasz fun T => pair (indicator T) x
  monotone_sub : ∀ {x x'}, x ≤ x' → Monotone fun y => pair y x' - pair y x

namespace FiltrationPairing

variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
    (x y : RealFiltration L)
  (c : ℝ)

@[simp] theorem pair_indicator_bot : P.pair (indicator ⊥) x = 0 := P.zero_left x

theorem shift_left : P.pair (y.shift c) x = P.pair y x + c * P.pair (indicator ⊤) x := by
  have continuous : Continuous (shift (L := L) · c) := by
    simp only [← coneAdd_const]
    fun_prop
  refine dense_isFinite.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
  rw [P.eq_lovasz (hy.shift c), P.eq_lovasz hy, lovasz_shift _ (hy.integrable_sub _),
    pair_indicator_bot, sub_zero]

@[simp] theorem pair_indicator_top : P.pair (indicator ⊤) x = ν * x.mean := by
  have le (c : ℝ) : ν * (c * x.mean) ≤ c * P.pair (indicator ⊤) x := by
    simpa [inner_comm (const c), inner_const_right] using
      (P.inner_le (const c) x).trans_eq (P.shift_left x 0 c)
  linarith [le 1, le (-1)]

theorem shift_right : P.pair y (x.shift c) = P.pair y x + c * (ν * y.mean) := by
  have constant (x c) : P.pair (const c) x = ν * ⟪const c, x⟫ := by
    rw [inner_comm, inner_const_right, const, shift_left, P.zero_left, pair_indicator_top]
    ring
  have le (x c) : P.pair y x + ν * (c * y.mean) ≤ P.pair y (x.shift c) := by
    simpa only [coneAdd_const, inner_comm (const c), inner_const_right] using
      P.pair_add_inner_le_pair_coneAdd_of_pair_le y (constant x c).le
  have back := le (x.shift c) (-c)
  rw [x.shift_shift, add_neg_cancel, x.shift_zero] at back
  linarith [le x c]

noncomputable def scale (e : ℝ≥0) {c ν' : ℝ} (hc : 0 ≤ c) (weight : ν' = c * e * ν) :
    FiltrationPairing L ν' where
  pair y x := c * P.pair y (e • x)
  weight_nonneg := weight ▸ by positivity [P.weight_nonneg]
  inner_le y x := by
    grw [← P.inner_le, CatZeroCone.inner_smul_right, weight, mul_left_comm ν, mul_assoc,
      mul_assoc]
  smul_left t y x := by rw [P.smul_left, mul_left_comm]
  four_points y y' x x' := by
    obtain rfl | pos := eq_zero_or_pos e
    · simp [BusemannPairing.zero_right, weight]
    have law := P.four_points (e • y) (e • y') (e • x) (e • x')
    simp only [P.smul_left, dist_smul_smul, CatZeroCone.norm_smul] at law
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
    rw [weight]
    linear_combination c * law
  eq_lovasz hy x := by simp only [lovasz_const_mul, ← P.eq_lovasz hy]
  monotone_sub le := by
    simpa only [mul_sub] using! (P.monotone_sub (smul_le_smul_of_le e le)).const_mul hc

section

variable {q : ℕ → ℝ≥0} (pos : ∀ i, 0 < q i)

noncomputable def atScales : BusemannPairing (Ultrapower (RealFiltration L)) ν :=
  .ultralimit _ fun i =>
    (P.scale (q i) (inv_nonneg.2 (q i).2) (by simp [(pos i).ne'])).toBusemannPairing

theorem tendsto_atScales {x y : ℕ → RealFiltration L} {ξ η} (hy : Represents y η)
    (hx : Represents x ξ) :
    Tendsto (fun i => P.pair (y i) (q i • x i) / q i) (hyperfilter ℕ)
      (𝓝 ((P.atScales pos).pair η ξ)) := by
  simpa only [div_eq_inv_mul] using! BusemannPairing.tendsto_pair _ hy hx

variable {P} in

theorem atScales_mapUltralimit {L' : Type*} [CompleteMetricLattice L'] {P' : FiltrationPairing L' ν}
    {f : MetricLatticeHom L L'} (eq : ∀ y x, P'.pair (y.map f) (x.map f) = P.pair y x) (η ξ) :
    (P'.atScales pos).pair (f.mapUltralimit η) (f.mapUltralimit ξ) = (P.atScales pos).pair η ξ := by
  have out (ξ : Ultrapower (RealFiltration L)) := ξ.represents_out
  refine tendsto_nhds_unique (P'.tendsto_atScales pos (f.represents_mapUltralimit (out η))
    (f.represents_mapUltralimit (out ξ))) ?_
  simpa only [← RealFiltration.map_smul, eq] using P.tendsto_atScales pos (out η) (out ξ)

end

variable {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
  (f : ∀ n, MetricLatticeHom L (L' n)) (Ξ : ∀ n, RealFiltration (L' n))

noncomputable def ofTower : FiltrationPairing L 1 :=
  let Q (n) := (BusemannPairing.ofPoint (Ξ n)).comap (isNormPreservingContraction_map (f n))
  let P := (BusemannPairing.ultralimit (hyperfilter ℕ+) Q).comap
    isConeEmbedding_ofConst.isNormPreservingContraction
  have pair (y x) : Tendsto (Q · |>.pair y x) (hyperfilter ℕ+) (𝓝 (P.pair y x)) :=
    BusemannPairing.tendsto_pair _ (.const y) (.const x)
  { toBusemannPairing := P
    eq_lovasz {y} hy x := by
      have level (n) : (Q n).pair y x = lovasz (fun S => (Q n).pair (indicator S) x) y := by
        simpa only [lovasz_map, ← RealFiltration.map_indicator] using!
          inner_sub_inner_eq_lovasz (y.map (f n)) (Ξ n ∔ x.map (f n)) (Ξ n)
      have limit := (hy.continuous_lovasz.tendsto _).comp
        (tendsto_pi_nhds.2 fun S => pair (indicator S) x)
      exact tendsto_nhds_unique ((pair y x).congr level) limit
    monotone_sub {x x'} le := by
      have level (n) : Monotone fun y => (Q n).pair y x' - (Q n).pair y x := by
        simpa only [Q, BusemannPairing.comap, BusemannPairing.ofPoint, sub_sub_sub_cancel_right]
          using! (monotone_inner_sub (coneAdd_mono le_rfl (map_mono _ le))).comp (map_mono _)
      exact monotone_of_frequently_monotone_of_tendsto (.of_forall level)
        fun _ => (pair ..).sub (pair ..) }

theorem tendsto_ofTower :
    Tendsto (fun n => ⟪y.map (f n), Ξ n ∔ x.map (f n)⟫ - ⟪y.map (f n), Ξ n⟫) (hyperfilter ℕ+)
      (𝓝 ((ofTower f Ξ).pair y x)) :=
  BusemannPairing.tendsto_pair _ (.const y) (.const x)

theorem _root_.PNat.tendsto_hyperfilter_atTop : Tendsto PNat.val (hyperfilter ℕ+) atTop := by
  simpa only [Nat.cofinite_eq_atTop] using
    PNat.coe_injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite

variable {f} in

theorem tendsto_ofTower_indicator {S} {A : ∀ n, L' n} {C : ℝ}
    (near : ∀ n : ℕ+, n * dist (f n S) (A n) ≤ C) :
    Tendsto (fun n => ⟪indicator (A n), Ξ n ∔ x.map (f n)⟫ - ⟪indicator (A n), Ξ n⟫)
      (hyperfilter ℕ+) (𝓝 ((ofTower f Ξ).pair (indicator S) x)) := by
  let b (n y) := (BusemannPairing.ofPoint (Ξ n)).pair y (x.map (f n))
  have error (n : ℕ+) := calc |b n ((indicator S).map (f n)) - b n (indicator (A n))|
    _ ≤ ‖x‖ * √(dist (f n S) (A n)) := by
        grw [BusemannPairing.abs_pair_sub_le]
        simp [RealFiltration.norm_map, RealFiltration.map_indicator, dist_indicator_indicator]
    _ ≤ ‖x‖ * √(C / n) := by
        grw [(le_div_iff₀' (by simp)).2 (near n)]
        exact CatZeroCone.norm_nonneg x
  have small : Tendsto (fun n : ℕ => ‖x‖ * √(C / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt.const_mul ‖x‖
  exact (tendsto_ofTower ..).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) error (small.comp PNat.tendsto_hyperfilter_atTop))

end FiltrationPairing
