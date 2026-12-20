module

public import Lib.Analysis.Mellin.Window
public import New.ModP.DigitProfile.Integral

@[expose] public section

open Set Filter Topology MeasureTheory Mellin ModP
open scoped Finset

noncomputable def windowCount (q : ℝ) (n : ℕ) (μ : ℝ) : ℕ :=
  #{k ∈ Finset.Ioc n (2 * n) | μ ∈ Ioc (2 * n / (k : ℕ) : ℝ) (q * (2 * n / k))}

@[fun_prop]
theorem measurable_windowCount (q : ℝ) (n : ℕ) : Measurable (windowCount q n) := by
  unfold windowCount
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun _ _ => .ite measurableSet_Ioc measurable_const measurable_const

variable {q s μ : ℝ} {n : ℕ}

variable (q s n) in

noncomputable abbrev windowStack : DigitProfile := .ofCount (windowCount q n <| · / s) (by fun_prop)

theorem windowCount_le (μ) : windowCount q n μ ≤ n := by
  grw [windowCount, Finset.card_filter_le, Nat.card_Ioc]
  omega

theorem sum_Ioc_inv_le_log_two (n : ℕ) : ∑ k ∈ .Ioc n (2 * n), (k : ℝ)⁻¹ ≤ Real.log 2 := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simp [Real.log_nonneg]
  calc _ = ∑ k ∈ .Ico n (2 * n), ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add']
    _ ≤ ∫ x in (n : ℝ)..(2 * n : ℕ), x⁻¹ :=
        (inv_antitoneOn_Icc_right (mod_cast pos)).sum_le_integral_Ico (by omega)
    _ = Real.log 2 := by simp [integral_inv_of_pos, pos, pos.ne']

variable (hq : 2 ≤ q)
include hq

theorem windowCount_eq (n : ℕ) (μ : ℝ) : windowCount q n μ =
    if μ ≤ 2 then ⌈n * trapezoid q μ⌉₊ else ⌊n * trapezoid q μ⌋₊ := by
  obtain nonpos | pos := le_or_gt μ 0
  ·
    have outside (k : ℕ) : μ ≤ 2 * n / k := nonpos.trans (by positivity)
    have zero : trapezoid q μ = 0 := by_contra fun ne => by
      linarith [(support_trapezoid_subset (by linarith) ne).1]
    simp [windowCount, zero, (outside _).not_gt]
  let x := 2 * n / μ
  have x_nonneg : 0 ≤ x := by positivity
  let a : ℝ := min (2 * n) (max n x)
  let b : ℝ := min (2 * n) (max n (q * x))
  have a_nonneg : 0 ≤ a := by positivity
  have count : windowCount q n μ = ⌊b⌋₊ - ⌊a⌋₊ := by
    rw [windowCount, ← Nat.card_Ioc]
    congr 1 with k
    obtain rfl | k_pos := k.eq_zero_or_pos
    · simp
    have window : μ ∈ Ioc (2 * n / k : ℝ) (q * (2 * n / k)) ↔ x < k ∧ k ≤ q * x := by
      simp [x, field, mul_comm]
    rw [Finset.mem_filter, window, ← Nat.cast_mem_Ioc_iff a_nonneg, Finset.mem_Ioc]
    rify [a, b, mem_Ioc, min_lt_iff, max_lt_iff, le_min_iff, le_max_iff]
    grind
  have double : 2 * x ≤ q * x := by gcongr
  have length : n * trapezoid q μ = b - a := by
    have nonneg : (0 : ℝ) ≤ n * 2 := by positivity
    simp only [trapezoid, ← mul_assoc, mul_sub, mul_max_of_nonneg, mul_min_of_nonneg, nonneg]
    grind
  rw [count, length]
  split_ifs with rising
  ·
    have le_x : n ≤ x := by grw [le_div_iff₀ pos, rising, mul_comm]
    have upper : b = (2 * n : ℕ) := by grind
    refine eq_of_forall_ge_iff fun m => ?_
    calc ⌊b⌋₊ - ⌊a⌋₊ ≤ m ↔ 2 * n ≤ ⌊a + m⌋₊ := by
          rw [upper, Nat.floor_natCast, tsub_le_iff_left, Nat.floor_add_natCast a_nonneg]
      _ ↔ b ≤ a + m := by rw [upper, Nat.le_floor_iff (by positivity)]
      _ ↔ ⌈b - a⌉₊ ≤ m := by rw [Nat.ceil_le, tsub_le_iff_left]
  ·
    have x_le : x ≤ n := by grw [div_le_iff₀ pos, ← not_le.1 rising, mul_comm]
    have lower : a = n := by grind
    rw [lower, Nat.floor_natCast, Nat.floor_sub_natCast]

theorem abs_windowCount_sub_le (n : ℕ) (μ : ℝ) : |windowCount q n μ - n * trapezoid q μ| ≤ 1 := by
  have nonneg : 0 ≤ n * trapezoid q μ := by positivity [trapezoid_nonneg q μ]
  rw [windowCount_eq hq]
  split_ifs
  · exact Nat.abs_ceil_sub_le nonneg
  · exact Nat.abs_floor_sub_le nonneg

theorem interlaced_windowStack (n : ℕ) :
    (windowStack q s (n + 1)).Interlaced (windowStack q s n) := by
  refine DigitProfile.interlaced_ofCount fun μ => ?_
  set φ := trapezoid q (μ / s)
  have nonneg : 0 ≤ φ := trapezoid_nonneg ..
  have lower : n * φ ≤ (n + 1 : ℕ) * φ := by gcongr; simp
  have upper : (n + 1 : ℕ) * φ ≤ n * φ + 1 := by
    simpa [add_mul] using trapezoid_le_one ..
  simp only [windowCount_eq hq]
  split_ifs
  · exact ⟨Nat.ceil_mono lower, (Nat.ceil_mono upper).trans_eq (Nat.ceil_add_one (by positivity))⟩
  · exact ⟨Nat.floor_mono lower,
      (Nat.floor_mono upper).trans_eq (Nat.floor_add_one (by positivity))⟩

theorem tendsto_windowCount_div {n : ℝ → ℕ} {h : ℝ}
    (limit : Tendsto (fun H => n H / H) atTop (𝓝 h)) (μ : ℝ) :
    Tendsto (fun H => windowCount q (n H) μ / H) atTop (𝓝 (h * trapezoid q μ)) := by
  have near (H) := abs_le.1 (abs_windowCount_sub_le hq (n H) μ)
  have error : Tendsto (fun H => (windowCount q (n H) μ - n H * trapezoid q μ) / H) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall (near · |>.1)) (.of_forall (near · |>.2)) tendsto_id
  simpa [sub_div, mul_div_right_comm] using error.add (limit.mul_const (trapezoid q μ))

variable (hs : 0 < s)
include hs

theorem support_windowCount : (windowCount q n <| · / s).support ⊆ Ioc s (2 * q * s) := by
  intro μ ne
  have : trapezoid q (μ / s) ≠ 0 := fun zero => ne (by simp [windowCount_eq hq, zero])
  simpa [one_lt_div hs, div_le_iff₀ hs] using support_trapezoid_subset (by linarith) this

theorem isSupportedIn_windowStack : (windowStack q s n).IsSupportedIn (.window n s (2 * q * s)) :=
  DigitProfile.isSupportedIn_ofCount _ (fun _ => windowCount_le _) (support_windowCount hq hs)

omit hq in

theorem windowCount_div : windowCount q n (μ / s) =
    ∑ k ∈ .Ioc n (2 * n), (Ioc (2 * n / k * s : ℝ) (q * (2 * n / k * s))).indicator 1 μ := by
  simp [windowCount, Finset.card_filter, indicator_apply, lt_div_iff₀ hs, div_le_iff₀ hs,
    mul_assoc, -Finset.sum_boole]

omit hq in

theorem lebesgueWeight_windowStack_le (hq : 1 < q) :
    lebesgueWeight (windowStack q s n) ≤ n * ((∫ μ in Ioi 0, trapezoid q μ) * s) := by
  let l (k : ℕ) := 2 * n / k * s
  have length {l : ℝ} (hl : 0 ≤ l) : ∫ μ in Ioi 0, (Ioc l (q * l)).indicator 1 μ = (q - 1) * l := by
    have le : l ≤ q * l := le_mul_of_one_le_left hl hq.le
    simp [integral_indicator_one, Ioc_inter_Ioi, hl, le, sub_mul]
  have integrable (a b : ℝ) : IntegrableOn ((Ioc a b).indicator (1 : ℝ → ℝ)) (Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  calc lebesgueWeight (windowStack q s n)
    _ = ∫ μ in Ioi 0, (windowCount q n (μ / s) : ℝ) := by
        simp [lebesgueWeight, DigitProfile.tsum_ofCount]
    _ = ∑ k ∈ .Ioc n (2 * n), ∫ μ in Ioi 0, (Ioc (l k) (q * l k)).indicator 1 μ := by
        rw [← integral_finsetSum _ fun k _ => integrable ..]
        simp [windowCount_div hs, indicator_apply, l]
    _ = ∑ k ∈ .Ioc n (2 * n), (q - 1) * l k := by simp (disch := positivity) only [length]
    _ = n * (2 * ((q - 1) * ∑ k ∈ .Ioc n (2 * n), (k : ℝ)⁻¹) * s) := by
        simp only [l, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ _ := by grw [sum_Ioc_inv_le_log_two, integral_trapezoid hq]
