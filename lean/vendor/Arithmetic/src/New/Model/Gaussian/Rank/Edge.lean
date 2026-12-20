module

public import New.Model.Gaussian.Layout.Sums
public import Lib.Probability.SampleSpace

@[expose] public section

open Tensor Filter Topology Finset Discrete TopologicalSpace NumberField

noncomputable section

namespace Gaussian

variable {d d' : ℝ} {a b p : Plane}

variable (d a) in

def edge : NonemptyCompacts Plane :=
  .map (fun r : unitInterval => (1 - max d 0 * r) • a) (by fun_prop) ⊤

theorem mem_edge : p ∈ edge d a ↔ ∃ r ∈ Set.Icc 0 (max d 0), (1 - r) • a = p := by
  have scaled : Set.Icc 0 (max d 0) = (max d 0 * ·) '' Set.Icc 0 1 := by
    simp [Set.image_mul_left_Icc]
  simp [scaled, edge, ← SetLike.mem_coe]

theorem coe_edge (hd : 0 ≤ d) : ↑(edge d a) = segment ℝ a ((1 - d) • a) := by
  have path (r : ℝ) : (1 - d * r) • a = a + r • ((1 - d) • a - a) := by module
  simp [edge, hd, path, segment_eq_image', Set.ext_iff]

@[simp] theorem start_mem_edge : a ∈ edge d a := ⟨0, by simp⟩

@[simp] theorem edge_zero : edge 0 a = {a} := SetLike.ext (by simp [mem_edge, eq_comm])

@[fun_prop] theorem continuous_edge : Continuous fun x : ℝ × Plane => edge x.1 x.2 :=
  continuous_const.nonemptyCompacts_map' (by fun_prop)

@[gcongr] theorem edge_mono (le : d ≤ d') : edge d a ≤ edge d' a := fun _ mem =>
  have ⟨r, _, eq⟩ := mem_edge.1 mem
  mem_edge.2 ⟨r, by grind, eq⟩

theorem exists_smul_add_smul_eq {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (hp : p ∈ edge (θ * d + θ' * d') a) :
    ∃ q ∈ edge d a, ∃ q' ∈ edge d' a, θ • q + θ' • q' = p := by
  obtain ⟨r, -, rfl⟩ : p ∈ edge (θ * max d 0 + θ' * max d' 0) a :=
    edge_mono (by grw [← le_max_left, ← le_max_left]) hp
  refine ⟨_, ⟨r, trivial, rfl⟩, _, ⟨r, trivial, rfl⟩, ?_⟩
  simp (disch := positivity) only [max_eq_left]
  linear_combination (norm := module) add_eq • a

end Gaussian

namespace Tensor.GeodesicFunctional

open Gaussian Functional

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] {s t : ℝ} {a b : Plane}

theorem ghzRateOn_insert_le {S} (ha : a ∈ S) (hb : b ∈ S) (c : Plane) :
    F.ghzRateOn (insert c S) ≤ F.ghzRateOn S + F.gromovProduct c a b := by
  have glued : F.ghzRateOn (insert c S) + F.ghzRateOn {a, b} ≤
      F.ghzRateOn S + F.ghzRateOn {c, a, b} := by
    grw [F.ghzRateOn_mono (T := S ⊔ {c, a, b}), F.ghzRateOn_submodular] <;>
      simp +contextual [IsConcreteLE.le_iff, ha, hb]
  rw [gromovProduct]
  linarith [F.two_mul_ghzRateOn_triangle_le c a b, F.ghzRateOn_pair a b, F.dist_comm b c]

theorem ghzRateOn_edge_sup_edge (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge t b ⊔ edge s a) =
      F.dist a b + F.gromovProduct 0 a b - F.gromovProduct 0 ((1 - s) • a) ((1 - t) • b) := by
  have length {s : ℝ} (hs : s ∈ Set.Icc 0 1) (a) :
      F.norm (a - (1 - s) • a) + F.norm ((1 - s) • a) = F.norm a := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    simp [sub_smul, sub_mul, map_smul_eq_mul, abs_of_nonneg hs.1]
  set Q := edge t b ⊔ edge s a
  set a' := (1 - s) • a
  set b' := (1 - t) • b
  have sides : ↑Q = segment ℝ b b' ∪ segment ℝ a a' := by simp [Q, a', b', coe_edge, hs.1, ht.1]
  have upper := calc F.ghzRateOn Q
    _ ≤ F.ghzRateOn {b', a', a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {a', a, b} + F.gromovProduct b' a' b := by
        apply F.ghzRateOn_insert_le <;> simp
    _ ≤ F.dist a b + F.gromovProduct a' a b + _ := by
        grw [F.ghzRateOn_insert_le, F.ghzRateOn_pair] <;> simp
  have lower := calc F.norm a + F.norm b
    _ = F.ghzRateOn ({0, a} + {0, b}) := by
        simp [F.ghzRateOn_add, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn (insert (a + b) (insert 0 Q)) := F.ghzRateOn_mono <| by
        rintro _ ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩ <;> simp [Q]
    _ ≤ F.ghzRateOn (insert 0 Q) + F.gromovProduct (a + b) a b := by
        apply F.ghzRateOn_insert_le <;> simp [Q]
    _ ≤ F.ghzRateOn Q + F.gromovProduct 0 a' b' + _ := by
        grw [F.ghzRateOn_insert_le] <;> simp [← SetLike.mem_coe, sides, right_mem_segment]
  simp [gromovProduct, F.dist_eq_norm_sub] at upper lower ⊢
  linarith [length hs a, length ht b, map_sub_rev F.norm a' b']

theorem ghzRateOn_edge_sup_edge_self (hs : s ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge s b ⊔ edge s a) = F.dist a b + s * F.gromovProduct 0 a b := by
  simp only [F.ghzRateOn_edge_sup_edge hs hs, gromovProduct, F.dist_eq_norm_sub, sub_zero,
    ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  ring

end Tensor.GeodesicFunctional

namespace Gaussian

open Real GeodesicFunctional

structure Stage where
  sites : Finset Site
  ε : ℝ
  count : ℕ

abbrev width (ε : ℝ) (M : ℕ) : ℝ := 2 / ε ^ 2 / √M

def rowStart : Plane := (0, 2⁻¹)

namespace Stage

variable (S : Stage)

def columnStart : Plane := -(width S.ε S.count, 2⁻¹)

abbrev fullEdge : Plane → NonemptyCompacts Plane := edge (2 * S.ε)

abbrev fullEdges : NonemptyCompacts Plane := S.fullEdge rowStart ⊔ S.fullEdge S.columnStart

abbrev edgeUntil (t : ℝ) : Plane → NonemptyCompacts Plane := edge (S.ε + S.ε ^ 2 * t)

abbrev edgesUntil (s t : ℝ) : NonemptyCompacts Plane :=
  S.edgeUntil s rowStart ⊔ S.edgeUntil t S.columnStart

end Stage

instance {α β} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
  ⟨by simp [← empty_mem_iff_bot, mem_curry_iff]⟩

abbrev lateStages : Filter Stage :=
  (Ultrafilter.of ((atTop.curry ((𝓝[>] 0).curry atTop)).map ↿Stage.mk)).toFilter

theorem eventually_lateStages {P : Stage → Prop}
    (h : ∀ᶠ I in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ M in atTop, P ⟨I, ε, M⟩) : ∀ᶠ S in lateStages, P S :=
  Ultrafilter.of_le _ (eventually_map.2 h)

theorem tendsto_sites : Tendsto Stage.sites lateStages atTop :=
  fun _ large => eventually_lateStages (by simpa only [eventually_const] using! large)

theorem tendsto_ε : Tendsto Stage.ε lateStages (𝓝[>] 0) :=
  fun _ small => eventually_lateStages (by simpa only [eventually_const] using! small)

theorem tendsto_lateStages {X : Type} [TopologicalSpace X] {f : Stage → X} {g : ℝ → X}
    (inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0, Tendsto (f ⟨I, ε, ·⟩) atTop (𝓝 (g ε)))
    (outer : ContinuousAt g 0) : Tendsto f lateStages (𝓝 (g 0)) :=
  tendsto_nhds.2 fun _ hU mem => eventually_lateStages <| .of_forall fun I => by
    filter_upwards [inner I, outer.continuousWithinAt (hU.mem_nhds mem)]
      with ε inner mem using inner (hU.mem_nhds mem)

theorem eventually_mem_Ioo (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ε + ε ^ 2 * t ∈ Set.Ioo 0 (2 * ε) ∧ 2 * ε < 1 := by
  have small (s : ℝ) : ∀ᶠ ε in 𝓝[>] 0, s * ε < 1 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [self_mem_nhdsWithin, small t, small (-t), small 2]
    with ε (pos : 0 < ε) late early short using ⟨⟨by nlinarith, by nlinarith⟩, short⟩

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))

def Stage.netRate (S : Stage) (s t : ℝ) : ℝ :=
  let V (s t) := F.ghzRateOn (S.edgesUntil s t)
  S.count * (V s t - (V s s + V t t) / 2)

theorem tendsto_width (ε : ℝ) : Tendsto (width ε) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

theorem tendsto_fullEdges :
    Tendsto (fun S => (S.fullEdge rowStart, S.fullEdge S.columnStart)) lateStages
      (𝓝 ({rowStart}, {-rowStart})) := by
  let f (ε φ : ℝ) := (edge (2 * ε) rowStart, edge (2 * ε) (-(φ, 2⁻¹)))
  have thin (ε) : Tendsto (fun M => f ε (width ε M)) atTop (𝓝 (f ε 0)) :=
    (Continuous.tendsto (by fun_prop) 0).comp (tendsto_width ε)
  have late : Tendsto (fun S => f S.ε (width S.ε S.count)) lateStages (𝓝 (f 0 0)) :=
    tendsto_lateStages (g := (f · 0)) (fun _ => .of_forall thin) (by fun_prop)
  rwa [show f 0 0 = ({rowStart}, {-rowStart}) by simp [f, rowStart]] at late

variable [F.IsCurved]

theorem tendsto_mul_gromovProduct (ε : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun M : ℕ => M * F.gromovProduct 0 (s • -(width ε M, 2⁻¹)) (t • rowStart))
      atTop (𝓝 (4 * s * t / (s + t) / ε ^ 4)) := by
  let x := s * (2 / ε ^ 2)
  have excess {h} (hh : 0 < h) : Tendsto (fun M : ℕ => M * (F.norm (s * width ε M, h) - h))
      atTop (𝓝 (x ^ 2 / h)) := by
    have tall : Tendsto (fun M : ℕ => √M * h) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hh
    refine (((IsCurved.tendsto_mul_norm_sub (F := F) x).comp tall).div_const h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M pos
    have magnified : F.norm (x, √M * h) = √M * F.norm (s * width ε M, h) := by
      rw [show x = √M * (s * width ε M) by simp [x, field]]
      simpa [abs_of_nonneg] using map_smul_eq_mul F.norm √M (s * width ε M, h)
    calc √M * h * (F.norm (x, √M * h) - √M * h) / h
      _ = √M * √M * (F.norm (s * width ε M, h) - h) := by rw [magnified]; field
      _ = _ := by rw [mul_self_sqrt M.cast_nonneg]
  have sides (φ) : F.gromovProduct 0 (s • -(φ, 2⁻¹)) (t • (0, 2⁻¹)) =
      (F.norm (s * φ, s / 2) + t / 2 - F.norm (s * φ, (t + s) / 2)) / 2 := by
    simp [Functional.gromovProduct, F.dist_eq_norm_sub, abs_of_pos ht, div_eq_mul_inv _ (2 : ℝ),
      add_mul, -Prod.neg_mk]
  convert ((excess (half_pos hs)).sub (excess (half_pos (add_pos ht hs)))).div_const 2 using 2
  · rw [rowStart, sides]
    ring
  · field

theorem tendsto_netRate [F.IsHomogeneous] (s t : ℝ) :
    Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2)) := by
  let tip (ε t : ℝ) := 1 - (ε + ε ^ 2 * t)
  let g (ε) := (s - t) ^ 2 / (tip ε t + tip ε s)
  suffices inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0,
      Tendsto (fun M => Stage.netRate F ⟨I, ε, M⟩ s t) atTop (𝓝 (g ε)) by
    rw [show (s - t) ^ 2 / 2 = g 0 by norm_num [g, tip]]
    exact tendsto_lateStages inner (by fun_prop (disch := simp [tip]))
  intro I
  filter_upwards [eventually_mem_Ioo s, eventually_mem_Ioo t] with ε row column
  let x := tip ε s
  let y := tip ε t
  have ⟨hε, hx, hy⟩ : 0 < ε ∧ 0 < x ∧ 0 < y := by grind
  let corner (x y : ℝ) (M : ℕ) := M * F.gromovProduct 0 (x • -(width ε M, 2⁻¹)) (y • rowStart)
  let limit (x y : ℝ) := 4 * x * y / (x + y) / ε ^ 4
  have converges {x y} (hx : 0 < x) (hy : 0 < y) : Tendsto (corner x y) atTop (𝓝 (limit x y)) :=
    tendsto_mul_gromovProduct F ε hx hy
  have rate (M) :
      Stage.netRate F ⟨I, ε, M⟩ s t = (corner x x M + corner y y M) / 2 - corner y x M := by
    simp (disch := grind) only [Stage.netRate, F.ghzRateOn_edge_sup_edge, Stage.columnStart]
    ring
  have square : g ε = (limit x x + limit y y) / 2 - limit y x :=
    calc (s - t) ^ 2 / (y + x) = (y - x) ^ 2 / (y + x) / ε ^ 4 := by
          rw [show y - x = ε ^ 2 * (s - t) by ring]
          field
      _ = _ := by
          simp only [limit, add_comm y x]
          field
  simpa only [rate, square] using
    (((converges hx hx).add (converges hy hy)).div_const 2).sub (converges hy hx)

end Gaussian
