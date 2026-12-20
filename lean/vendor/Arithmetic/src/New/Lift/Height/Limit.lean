module

public import Lib.ValuedLattice.RealFiltration.LimitMap
public import New.Model.Adelic.LocalPairing
public import New.Model.Gaussian.Model.ConditionalProjection
public import New.Lift.FiltrationCone.LocalPairing

@[expose] public section

open NumberField IsDedekindDomain Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  Filter RankModule ValuedModule Topology ParabolicBundle
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

namespace FiltrationCone

variable {ξ η : A} {R R' : ℕ} {c : ℝ} {w w' : ℕ → A.M.Filtration}

structure IsDefinableApproximation (R : ℕ) (ξ : A) (w : ℕ → A.M.Filtration) : Prop
    extends RealFiltration.IsIntegralApproximation (·.factorial) ξ w (·.factorial * R) where
  stepsIn k : (w k).StepsIn {U | IsDefinableFrom A.steps U}

namespace IsDefinableApproximation

protected theorem fibre_hnFiltration {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s}
    (off : s ∉ Set.range ν) {z : ι → A} {R : ι → ℕ} {w : ι → ℕ → A.M.Filtration}
    (h : ∀ v, IsDefinableApproximation (R v) (z v) (w v)) :
    IsDefinableApproximation (∑ v, R v) ((hnFiltration ν z).fibre s)
      fun k => (harderNarasimhanFiltration ν (w · k)).fibre s where
  toIsIntegralApproximation := by
    simpa only [Finset.mul_sum] using
      isIntegralApproximation_fibre_hnFiltration ν s (h · |>.toIsIntegralApproximation)
  stepsIn k :=
    stepsIn_fibre_harderNarasimhanFiltration_of_notMem (h · |>.hasIntegerJumps k)
      (h · |>.stepsIn k) off

variable (h : IsDefinableApproximation R ξ w)
include h

theorem eventually_height_truncate_le (R' : ℕ) {c'} (lt : c < c')
    (low : ∀ᶠ k in hyperfilter ℕ, A.height (w k) / k.factorial ^ 2 ≤ c) : ∀ᶠ k in hyperfilter ℕ,
      A.height ((w k).truncate (k.factorial * R' : ℕ)) / k.factorial ^ 2 ≤ c' := by
  obtain ⟨C, le⟩ := A.exists_height_truncate_le
  have small : ∀ᶠ k : ℕ in hyperfilter ℕ, C * (R + R') / k.factorial ≤ c' - c :=
    (tendsto_factorial_hyperfilter.const_div_atTop _).eventually_le_const (sub_pos.2 lt)
  filter_upwards [low, small] with k low small
  grw [le (h.hasIntegerJumps k), add_div, low, ← le_sub_iff_add_le', ← small]
  simp [field]

theorem tendsto_pair {ν} (P : FiltrationPairing _ ν) {x : ℕ → A.M.Filtration}
    (hx : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • x k) η) :
    Tendsto (fun k => P.pair (w k) (x k) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 ((P.atScales NNReal.factorial_pos).pair ξ η)) := by
  simpa [BusemannPairing.smul_left, inv_mul_eq_div, div_div, sq, NeZero.ne] using!
    P.tendsto_atScales NNReal.factorial_pos h.represents hx

theorem tendsto_norm_sq :
    Tendsto (fun k => ‖w k‖ ^ 2 / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 (‖ξ‖ ^ 2)) := by
  simpa [CatZeroCone.norm_smul, inv_mul_eq_div, div_pow] using h.represents.tendsto_norm.pow 2

end IsDefinableApproximation

variable (A) in

def heightWitnesses : Set (A × ℝ) :=
  {q | ∃ R w, IsDefinableApproximation R q.1 w ∧
    ∀ᶠ k in hyperfilter ℕ, A.height (w k) / k.factorial ^ 2 ≤ q.2}

open RealFiltration in

theorem nonneg_of_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) : 0 ≤ c := by
  obtain ⟨R, w, h, low⟩ := mem
  exact le_of_forall_gt_imp_ge_of_dense fun c' lt => by
    simpa [truncate_zero] using h.eventually_height_truncate_le 0 lt low

theorem mem_heightWitnesses_of_represents {y : ℕ → A.M.Filtration} {R : ℝ}
    (hy : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • y k) ξ) (finite : ∀ k, (y k).IsFinite)
    (bounded : ∀ k, (y k).IsBounded (k.factorial * R))
    (steps : ∀ k, (y k).StepsIn {U | IsDefinableFrom A.steps U})
    (low : ∀ᶠ k in hyperfilter ℕ, A.height (y k) / k.factorial ^ 2 ≤ c) :
    (ξ, c) ∈ heightWitnesses A := by
  have range (k : ℕ) : (y k).IsBounded (k.factorial * ⌈R⌉₊ : ℕ) :=
    (bounded k).mono (by simp [Nat.le_ceil, Nat.factorial_pos])
  have round (k : ℕ) : ∃ z : A.M.Filtration, z.HasIntegerJumps (k.factorial * ⌈R⌉₊) ∧
      z.StepsIn {U | IsDefinableFrom A.steps U} ∧ A.height z ≤ A.height (y k) ∧
      dist (y k) z ≤ 1 := by
    simpa [AdelicModel.height] using
      (finite k).exists_hasIntegerJumps_lovasz_le (range k) (steps k) (A.boxDeg 0)
  choose w jumps definable lower near using round
  have limit : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • w k) ξ :=
    hy.inv_smul_of_dist_smul_le tendsto_factorial_hyperfilter
      (.of_forall fun k => by simpa [NeZero.ne] using near k)
  exact ⟨⌈R⌉₊, w, ⟨⟨jumps, limit⟩, definable⟩, low.mono fun k low => by grw [lower, low]⟩

theorem zero_mem_heightWitnesses : (0, 0) ∈ heightWitnesses A :=
  have approx : IsDefinableApproximation 0 (0 : A) 0 :=
    { hasIntegerJumps _ := .zero
      represents := by simpa using .zero
      stepsIn _ := RealFiltration.stepsIn_zero .top .bot }
  ⟨0, 0, approx, by simp⟩

theorem smul_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) (t : ℝ≥0) :
    (t • ξ, t * c) ∈ heightWitnesses A := by
  obtain ⟨R, w, ⟨⟨jumps, hw⟩, steps⟩, low⟩ := mem
  have limit : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • t • w k) (t • ξ) := by
    simpa only [smul_comm t] using hw.smul t
  have bounded (k : ℕ) : (t • w k).IsBounded (k.factorial * (t * R)) :=
    ((jumps k).isBounded.smul t).mono (by simp [field])
  refine mem_heightWitnesses_of_represents limit (fun k => (jumps k).isFinite.smul t) bounded
    (fun k => ?_) (low.mono fun k low => ?_)
  ·
    exact (steps k).smul .top .bot t
  · grw [A.height_smul, mul_div_assoc, low]

theorem localPerm_smul_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) (g : LocalPerm) :
    (g • ξ, c) ∈ heightWitnesses A := by
  obtain ⟨R, w, h, low⟩ := mem
  have approx : IsDefinableApproximation R (g • ξ) fun k => g • w k :=
    ⟨h.toIsIntegralApproximation.map _, fun k a => A.isDefinableFrom_smul g (h.stepsIn k a)⟩
  exact ⟨R, _, approx, by simpa only [A.height_localPerm_smul] using low⟩

class IsLocalSum (G : ℝ≥0) (T : A → ℝ) : Prop where
  exists_eq_sum : ∃ (s : Finset (HeightOneSpectrum (𝓞 F))) (x : _ → A),
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ G ∧
      T = (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair · (x 𝔭))

instance (G) : IsLocalSum (A := A) G 0 := ⟨∅, 0, G.coe_nonneg, rfl⟩

instance {Λ G : ℝ≥0} {T : A → ℝ} [hT : IsLocalSum G T] : IsLocalSum (Λ + G) T :=
  let ⟨s, x, le, eq⟩ := hT
  ⟨s, x, le.trans (by simp), eq⟩

namespace IsLocalSum

variable {G : ℝ≥0} {T : A → ℝ} (hT : IsLocalSum G T)
include hT

theorem lipschitzWith : LipschitzWith G T := .of_le_add_mul G fun ξ η => by
  obtain ⟨s, x, le, rfl⟩ := hT
  grw [← sub_le_iff_le_add', ← le, Finset.sum_mul, ← Finset.sum_sub_distrib]
  gcongr with 𝔭
  have pos := 𝔭.normalizedLogNorm_pos
  grw [← mul_sub, BusemannPairing.pair_sub_pair_le_mul_dist_left, one_mul, mul_assoc]

theorem map_smul (t : ℝ≥0) (ξ) : T (t • ξ) = t * T ξ := by
  obtain ⟨s, x, -, rfl⟩ := hT
  simp [BusemannPairing.smul_left, Finset.mul_sum, mul_left_comm]

theorem exists_tendsto : ∃ (s : Finset _) (x : ℕ → _), ∀ {R ξ w}, IsDefinableApproximation R ξ w →
    Tendsto (fun k => A.lattices.pair s (w k) (x k) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (T ξ)) := by
  obtain ⟨s, x, -, rfl⟩ := hT
  let y (k : ℕ) (𝔭) := (k.factorial : ℝ≥0) • (x 𝔭).out k
  have hy (𝔭) : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • y k 𝔭) (x 𝔭) := by
    simpa [y, NeZero.ne] using (x 𝔭).represents_out
  refine ⟨s, y, fun hw => ?_⟩
  simp only [GlobalLattices.pair, RankModule.Filtration.pow_unit, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum s fun 𝔭 _ => (hw.tendsto_pair _ (hy 𝔭)).const_mul _

end IsLocalSum

end FiltrationCone
