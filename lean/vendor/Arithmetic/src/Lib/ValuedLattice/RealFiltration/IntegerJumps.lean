module

public import Lib.CatZero.FiniteSum
public import Lib.ValuedLattice.RealFiltration.Inner

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

theorem Finset.sum_range_two_mul_sub_sub_one (c : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (2 * (c - j) - 1) = c ^ 2 - (c - n) ^ 2 := by
  induction n <;> grind [sum_range_succ, sum_range_zero]

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R S : ℕ}

structure HasIntegerJumps (x : RealFiltration L) (R : ℕ) : Prop where
  step_ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a
  isBounded : x.IsBounded R

theorem HasIntegerJumps.isFinite (hx : x.HasIntegerJumps R) : x.IsFinite := by
  refine StepsIn.isFinite (fun a => ?_)
    ((toFinite {⊤, ⊥}).union ((finite_Ioc (-R : ℤ) R).image fun k : ℤ => x.step k))
  by_cases mem : a ∈ Ioc (-R : ℝ) R
  · exact .inr ⟨⌈a⌉, by simpa [Int.lt_ceil, Int.ceil_le] using mem, hx.step_ceil a⟩
  · grind [hx.isBounded.top a, hx.isBounded.bot a]

theorem ofInt_mem_Icc {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤) (bot : s (S + 1) = ⊥) :
    ofInt anti top bot ∈ Icc (const (-R)) (const S) :=
  ⟨const_le_iff.2 (by simpa [ofInt, Int.ceil_neg]),
    le_const_iff.2 fun a ha => eq_bot_mono (anti (Int.lt_ceil.2 (by simpa using ha))) bot⟩

theorem hasIntegerJumps_ofInt {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤)
    (bot : s (R + 1) = ⊥) : (ofInt anti top bot).HasIntegerJumps R :=
  ⟨by simp [ofInt], ofInt_mem_Icc ..⟩

theorem IsBounded.exists_rounding (h : x.IsBounded R) (b : ℤ → ℝ)
    (hb : ∀ k : ℤ, b k ∈ Ioc (k - 1 : ℝ) k) : ∃ z : RealFiltration L,
    z.HasIntegerJumps R ∧ (∀ a, z.step a = x.step (b ⌈a⌉)) ∧ dist x z ≤ √(val (⊤ : L)) := by
  let z := ofInt (s := fun k => x.step (b k)) (m := -R) (n := R + 1)
    (antitone_int_of_succ_le fun k => x.antitone_step (by grind [hb k, hb (k + 1)]))
    (h.top _ (by simpa using (hb (-R)).2)) (h.bot _ (by simpa using (hb (R + 1)).1))
  have above : x ≤ z.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a - 1⌉).2, Int.ceil_lt_add_one (a - 1)])
  have below : z ≤ x.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a⌉).1, Int.le_ceil a])
  exact ⟨z, hasIntegerJumps_ofInt .., fun _ => rfl,
    by simpa using dist_le_of_le_shift zero_le_one above below⟩

theorem IsFinite.exists_hasIntegerJumps_lovasz_le (fin : x.IsFinite) (bounded : x.IsBounded R)
    {𝒟 : Set L} (steps : x.StepsIn 𝒟) (χ : L → ℝ) :
    ∃ z : RealFiltration L, z.HasIntegerJumps R ∧ z.StepsIn 𝒟 ∧
      lovasz χ x ≤ lovasz χ z ∧ dist x z ≤ √(val (⊤ : L)) := by
  have best (k : ℤ) : ∃ b ∈ Ioc (k - 1 : ℝ) k, ∀ a ∈ Ioc (k - 1 : ℝ) k, χ (x.step a) ≤
      χ (x.step b) := by
    simpa only [exists_mem_image, forall_mem_image] using! exists_max_image
      (x.step '' Ioc (k - 1 : ℝ) k) χ (fin.subset (image_subset_range ..)) (by simp)
  choose b mem max using best
  obtain ⟨z, integer, step_eq, near⟩ := bounded.exists_rounding b mem
  have le (a) : χ (x.step a) ≤ χ (z.step a) := step_eq a ▸ max ⌈a⌉ a (Int.ceil_eq_iff.1 rfl)
  refine ⟨z, integer, fun a => step_eq a ▸ steps _, ?_, near⟩
  exact integral_mono (fin.integrable_sub χ) (integer.isFinite.integrable_sub χ) fun a =>
    sub_le_sub_right (le a) _

theorem relVal_smul (c : ℝ≥0) (x y : RealFiltration L) :
    relVal (c • x) (c • y) = c * relVal x y := by
  simp [relVal, val_eq_mean, ← RealFiltration.smul_inf, mean_smul, mul_sub]

section Sum

variable (ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a) (bounds : x ∈ Icc (const (-R)) (const S))
  {χ : L → ℝ} (bot : χ ⊥ = 0)
include ceil bot

theorem integral_mul_sub_eq_sum (low : const (-R) ≤ x)
    (high : ∀ a > (S : ℝ), χ (x.step a) = 0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ a, w a * (χ (x.step a) - χ (step 0 a)) =
      ∑ j ∈ Finset.range (S + R), (∫ a in (S - j - 1)..(S - j), w a) * χ (x.step (S - j)) -
        (∫ a in -R..0, w a) * χ ⊤ := by
  let box (p q : ℝ) := (Ioc p q).indicator w
  have steps (a) : box (-R) S a * χ (x.step a) =
      ∑ j ∈ Finset.range (S + R), box (S - j - 1) (S - j) a * χ (x.step (S - j)) := by
    have unit (j : ℕ) : a ∈ Ioc (S - j - 1 : ℝ) (S - j) ↔ ⌈a⌉ = S - j := by simp [Int.ceil_eq_iff]
    have range : a ∈ Ioc (-R : ℝ) S ↔ ⌈a⌉ ∈ Ioc (-R : ℤ) S := by simp [Int.lt_ceil, Int.ceil_le]
    simp only [box, indicator_apply, unit, range]
    split_ifs with inside
    ·
      obtain ⟨j, lt, top⟩ : ∃ j < S + R, ⌈a⌉ = S - j := ⟨(S - ⌈a⌉).toNat, by grind⟩
      simp [top, lt, ← ceil a]
    ·
      rw [zero_mul, Finset.sum_eq_zero (by grind)]
  have boxes (a) : w a * (χ (x.step a) - χ (step 0 a)) =
      box (-R) S a * χ (x.step a) - box (-R) 0 a * χ ⊤ := by
    have top (le : a ≤ -R) : x.step a = ⊤ := const_le_iff.1 ((const_mono le).trans low)
    simp only [box, indicator_apply, step_zero, apply_ite χ, bot]
    grind [R.cast_nonneg (α := ℝ), S.cast_nonneg (α := ℝ)]
  have integrable (p q c) : Integrable (box p q · * c) :=
    (hw.integrableOn_Ioc.integrable_indicator measurableSet_Ioc).mul_const c
  have value {p q} (le : p ≤ q) (c) : ∫ a, box p q a * c = (∫ a in p..q, w a) * c := by
    simp [box, integral_mul_const, integral_indicator, intervalIntegral.integral_of_le le]
  simp only [boxes]
  simp only [steps]
  simp [integral_sub, integral_finsetSum, integrable_finsetSum, integrable, value]

include bounds

theorem lovasz_eq_sum_of_mem_Icc :
    lovasz χ x = ∑ j ∈ Finset.range (S + R), χ (x.step (S - j)) - R * χ ⊤ := by
  simpa [lovasz] using integral_mul_sub_eq_sum ceil bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ bot) continuous_one

omit bot in

theorem inner_indicator_eq_sum (T : L) :
    ⟪indicator T, x⟫ = ∑ j ∈ Finset.range (S + R), val (T ⊓ x.step (S - j)) - R * val T := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_eq_sum_of_mem_Icc ceil bounds, val_bot]

omit bot in

theorem norm_sq_eq_sum : ‖x‖ ^ 2 =
    ∑ j ∈ Finset.range (S + R), (2 * (S - j) - 1) * val (x.step (S - j)) + R ^ 2 * val (⊤ : L) := by
  have unit (c : ℝ) : 2 * ∫ a in (c - 1)..c, a = 2 * c - 1 := by grind [integral_id]
  have negative : 2 * ∫ a in (-R : ℝ)..0, a = -R ^ 2 := by grind [integral_id]
  have signs (a : ℝ) : |a| * tail x.step a = a * (val (x.step a) - val (step (L := L) 0 a)) := by
    grind [tail_eq, step_zero, val_bot]
  simp only [norm_def, dist_zero_sq_eq_integral, signs]
  rw [integral_mul_sub_eq_sum ceil val_bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ val_bot) continuous_id', mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, unit, negative, neg_mul, sub_neg_eq_add]

end Sum

namespace HasIntegerJumps

theorem zero : (0 : RealFiltration L).HasIntegerJumps 0 where
  step_ceil a := by simp [step_zero, Int.ceil_le]
  isBounded := by simp [IsBounded, const_zero]

theorem mono (hx : x.HasIntegerJumps R) (le : R ≤ S) : x.HasIntegerJumps S :=
  ⟨hx.step_ceil, hx.isBounded.mono (mod_cast le)⟩

theorem inf (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊓ y).HasIntegerJumps R where
  step_ceil := by simp [step_inf, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_inf hx.isBounded.1 hy.isBounded.1, inf_le_of_left_le hx.isBounded.2⟩

theorem truncate (hx : x.HasIntegerJumps S) (R : ℕ) : (x.truncate R).HasIntegerJumps R := by
  refine ⟨fun a => ?_, x.isBounded_truncate R⟩
  have low : (⌈a⌉ : ℝ) ≤ -R ↔ a ≤ -R := mod_cast Int.ceil_le (z := -R)
  have high : (⌈a⌉ : ℝ) ≤ R ↔ a ≤ R := mod_cast Int.ceil_le (z := R)
  simp [step_truncate, low, high, hx.step_ceil]

theorem natCast_smul (hx : x.HasIntegerJumps R) (n : ℕ) :
    ((n : ℝ≥0) • x).HasIntegerJumps (n * R) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa using zero
  refine ⟨fun a => ?_, by simpa using hx.isBounded.smul n⟩
  have ceil : ⌈(⌈a⌉ / n : ℝ)⌉ = ⌈a / n⌉ := eq_of_forall_ge_iff fun k => by
    simp only [Int.ceil_le, div_le_iff₀ (Nat.cast_pos.2 pos : (0 : ℝ) < n)]
    exact_mod_cast Int.ceil_le
  simp [step_smul, pos.ne', ← hx.step_ceil (_ / _), ceil]

theorem eq_smul (hx : x.HasIntegerJumps R) {c : ℝ≥0} (ne : c ≠ 0) (means : y.mean = c * x.mean)
    (le : ∀ j : ℕ, x.step (R - j) ≤ y.step (c * (R - j))) : y = c • x := by
  refine (eq_of_le_of_mean_le (fun a => ?_) (by rw [mean_smul, means])).symm
  rw [step_smul ne]
  obtain high | low := lt_or_ge (R : ℝ) (a / c)
  · simp [hx.isBounded.bot _ high]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈a / c⌉ + j = R := Int.le.dest (Int.ceil_le.2 (mod_cast low))
  have ceil_eq : (⌈a / c⌉ : ℝ) = R - j := eq_sub_of_add_eq (mod_cast hj)
  have level : a ≤ c * (R - j) :=
    (div_le_iff₀' (by positivity)).1 ((Int.le_ceil _).trans_eq ceil_eq)
  grw [← hx.step_ceil, ceil_eq, le, y.antitone_step level]

theorem lovasz_eq_sum (hx : x.HasIntegerJumps R) {χ : L → ℝ} (bot : χ ⊥ = 0) :
    lovasz χ x = ∑ j ∈ Finset.range (2 * R), χ (x.step (R - j)) - R * χ ⊤ :=
  two_mul R ▸ lovasz_eq_sum_of_mem_Icc hx.step_ceil hx.isBounded bot

theorem relVal_eq_sum (hx : x.HasIntegerJumps R) (meet : (x ⊓ y).HasIntegerJumps R) :
    relVal x y = ∑ j ∈ Finset.range (2 * R), relVal (x.step (R - j)) (y.step (R - j)) := by
  simp [relVal, val_eq_mean, mean, hx.lovasz_eq_sum val_bot, meet.lovasz_eq_sum val_bot, step_inf]

end HasIntegerJumps

section StepsIn

variable {𝒟 : Set L} (steps : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
include steps top bot

theorem StepsIn.exists_hasIntegerJumps :
    ∃ y R, HasIntegerJumps y R ∧ y.StepsIn 𝒟 ∧ dist x y ≤ 1 + √(val (⊤ : L)) := by
  obtain ⟨R, cut : dist (x.truncate R) x < 1⟩ :=
    (Metric.tendsto_nhds.1 x.tendsto_truncate 1 one_pos).exists
  obtain ⟨y, integer, step_eq, rounded⟩ := (x.isBounded_truncate R).exists_rounding (↑) (by simp)
  refine ⟨y, R, integer, fun a => step_eq a ▸ steps.truncate top bot R _, ?_⟩
  grw [dist_triangle_left x y (x.truncate R), cut, rounded]

theorem StepsIn.mem_closure :
    x ∈ closure {y : RealFiltration L | y.IsFinite ∧ y.StepsIn 𝒟 ∧ ∃ R, y.IsBounded R} := by
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨t, t_pos, small⟩ := exists_pos_mul_lt pos (1 + √(val (⊤ : L)))
  lift t to ℝ≥0 using t_pos.le
  obtain ⟨y, R, integer, mem, near⟩ := (steps.smul top bot t⁻¹).exists_hasIntegerJumps top bot
  refine ⟨t • y, ⟨integer.isFinite.smul t, mem.smul top bot t, _, integer.isBounded.smul t⟩, ?_⟩
  grw [← smul_inv_smul₀ (mod_cast t_pos.ne' : t ≠ 0) x, dist_smul_smul, near, mul_comm, small]

end StepsIn

theorem dense_isFinite : Dense {x : RealFiltration L | x.IsFinite} := fun _ =>
  closure_mono (fun _ => And.left) (StepsIn.mem_closure (𝒟 := univ) mem_univ trivial trivial)

end RealFiltration
