module

public import Lib.Analysis.Mellin.Window

@[expose] public section

open MeasureTheory Mellin Real Set

namespace ExplicitFormula

variable {G : Type*} {N : ℕ} {q : ℝ}

section PrimeSide

variable [Group G] [Fintype G] (Λ : G → ℕ → ℝ) {f : G → ℝ → ℝ}

variable (f) in

noncomputable def primeSide : ℝ :=
  ∑' m : ℕ, ∑ σ, Λ σ m * ∑ τ, correlation (f τ) (f (σ * τ)) m

theorem primeSide_eq_sum {B : ℕ} (subset : ∀ τ, (f τ).support ⊆ Ioc 1 (B : ℝ)) :
    primeSide Λ f = ∑ σ, ∑ m ∈ Finset.Iic B, Λ σ m * ∑ τ, correlation (f τ) (f (σ * τ)) m := by
  have vanishes (τ τ') (m : ℕ) (large : m ∉ Finset.Iic B) : correlation (f τ) (f τ') m = 0 := by
    contrapose! large
    simpa using (support_correlation_subset (subset τ) (subset τ') large).2
  exact (tsum_eq_sum fun m large => by simp [vanishes _ _ m large]).trans Finset.sum_comm

theorem primeSide_div (c : ℝ) : primeSide Λ (f · · / c) = primeSide Λ f / c ^ 2 := by
  simp only [primeSide, correlation, div_mul_div_comm _ c, ← sq, integral_div]
  simp only [← Finset.sum_div, ← mul_div_assoc, tsum_div_const]

end PrimeSide

structure Ladder (G : Type*) (N : ℕ) (q : ℝ) where
  sheet : Fin N → G
  step : ℝ
  two_le : 2 ≤ q
  le_step : log (2 * q) ≤ step

namespace Ladder

variable (T : Ladder G N q) (h : Fin N → ℝ)

include T in
theorem one_le_log {y : ℝ} (le : 2 * q ≤ y) : 1 ≤ log y := by
  grw [le_log_iff_exp_le (by linarith [T.two_le]), exp_one_lt_three]
  linarith [T.two_le]

theorem one_le_step : 1 ≤ T.step := (T.one_le_log le_rfl).trans T.le_step

noncomputable def scale (i : Fin N) : ℝ := exp (i * T.step)

theorem scale_pos (i : Fin N) : 0 < T.scale i := exp_pos _

theorem one_le_scale (i : Fin N) : 1 ≤ T.scale i := one_le_exp (by positivity [T.one_le_step])

theorem mul_scale_le {i : Fin N} {j : ℕ} (lt : i < j) : 2 * q * T.scale i ≤ exp (j * T.step) := by
  have step_nonneg : 0 ≤ T.step := zero_le_one.trans T.one_le_step
  grw [scale, le_exp_log (2 * q), T.le_step, ← exp_add, ← one_add_mul,
    show (1 + i : ℝ) ≤ j from mod_cast by omega]

noncomputable def errorTerm : ℝ := ∑ i, T.scale i * h i ^ 2 * ((i + 1) * T.step + log N)

theorem sum_le_errorTerm : ∑ i, T.scale i * h i ^ 2 ≤ T.errorTerm h := by
  refine Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (by positivity [T.scale_pos i]) ?_
  grw [← T.one_le_step, ← log_natCast_nonneg]
  simp

variable {h} in

theorem sum_mul_log_le_errorTerm (pos : ∀ i, 0 < h i) {c : ℝ} (hc : 0 < c) :
    ∑ i, T.scale i * h i ^ 2 * log (c * (N * T.step) * (∑ j, h j) / h i) ≤
      (c + 2) * T.errorTerm h := by
  set M := ∑ j, h j
  set x := T.step
  have each (i) : T.scale i * h i ^ 2 * log (c * (N * x) * M / h i) ≤
      2 * (T.scale i * h i ^ 2 * ((i + 1) * x + log N)) + c * (h i * M / N) := by
    have M_pos : 0 < M := Finset.sum_pos (fun j _ => pos j) ⟨i, Finset.mem_univ i⟩
    have N_pos : (0 : ℝ) < N := mod_cast i.pos
    have x_pos : 0 < x := one_pos.trans_le T.one_le_step
    have ⟨s_pos, h_pos⟩ := And.intro (T.scale_pos i) (pos i)
    let t := c * M / (T.scale i * N * h i)
    have log_le := calc log (c * (N * x) * M / h i)
      _ = log (T.scale i * N ^ 2 * x * t) := congrArg log (by field [t])
      _ = i * x + 2 * log N + log x + log t := by
          simp (disch := positivity) [log_mul, scale, x]
      _ ≤ 2 * ((i + 1) * x + log N) + t := by
          grw [log_le_self x_pos.le, log_le_self (x := t) (by positivity)]
          linarith [(by positivity : 0 ≤ i * x)]
    grw [log_le]
    exact le_of_eq (by field [t])
  have square := calc M ^ 2 / N
    _ ≤ ∑ i, h i ^ 2 := div_le_of_le_mul₀ N.cast_nonneg (by positivity)
        (by simpa [mul_comm] using sq_sum_le_card_mul_sum_sq (s := .univ) (f := h))
    _ ≤ ∑ i, T.scale i * h i ^ 2 :=
        Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) (T.one_le_scale i)
    _ ≤ T.errorTerm h := T.sum_le_errorTerm h
  calc _ ≤ 2 * T.errorTerm h + c * (M ^ 2 / N) := by
        grw [each, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
          ← Finset.sum_mul, ← sq]
        rfl
    _ ≤ _ := by linear_combination c * square

noncomputable def degreeProduct : ℝ :=
  (∫ μ in Ioi 0, trapezoid q μ) * log q * (∑ i, h i * T.scale i) * ∑ j, h j

open Classical in

noncomputable def trapezoids (τ : G) (μ : ℝ) : ℝ :=
  ∑ i with T.sheet i = τ, h i * trapezoid q (μ / T.scale i)

theorem primeSide_trapezoids [Group G] [Fintype G] (Λ : G → ℕ → ℝ) :
    primeSide Λ (T.trapezoids h) = ∑ i, ∑ j, h i * h j * T.scale j * ∑' m : ℕ,
      Λ (T.sheet j * (T.sheet i)⁻¹) m * autocorrelation q (m / (T.scale i / T.scale j)) := by
  classical
  let φ (i μ) := trapezoid q (μ / T.scale i)
  let w (i j) (m : ℝ) := autocorrelation q (m / (T.scale i / T.scale j))
  let σ (i j) := T.sheet j * (T.sheet i)⁻¹
  have pos := T.scale_pos
  have q_pos : 0 < q := two_pos.trans_le T.two_le
  have integrable (i j) (m : ℝ) : IntegrableOn (fun μ => φ i (m * μ) * φ j μ) (Ioi 0) :=
    (integrableOn_trapezoid_div (one_lt_two.trans_le T.two_le) (pos j)).bdd_mul
      (Measurable.aestronglyMeasurable (by fun_prop)) <| .of_forall fun _ =>
        (norm_of_nonneg (trapezoid_nonneg ..)).trans_le (trapezoid_le_one ..)
  have pair (i j m) : correlation (φ i) (φ j) m = T.scale j * w i j m :=
    correlation_comp_div (pos j)
  have sheets (τ τ') (m : ℝ) : correlation (T.trapezoids h τ) (T.trapezoids h τ') m =
      ∑ i with T.sheet i = τ, ∑ j with T.sheet j = τ', h i * h j * T.scale j * w i j m := by
    rw [← Finset.sum_product']
    set pairs := ({i | T.sheet i = τ} : Finset _) ×ˢ ({j | T.sheet j = τ'} : Finset _)
    calc
      _ = ∫ μ in Ioi 0, ∑ x ∈ pairs, h x.1 * h x.2 * (φ x.1 (m * μ) * φ x.2 μ) := by
          simp [correlation, trapezoids, Finset.sum_mul_sum, pairs, Finset.sum_product,
            mul_mul_mul_comm, φ]
      _ = _ := by
          rw [integral_finsetSum _ fun _ _ => (integrable ..).const_mul _]
          simp only [integral_const_mul, mul_assoc, ← pair, correlation]
  let a (i j) (m : ℕ) := h i * h j * T.scale j * (Λ (σ i j) m * w i j m)
  have term (m : ℕ) := calc
    ∑ σ', Λ σ' m * ∑ τ, correlation (T.trapezoids h τ) (T.trapezoids h (σ' * τ)) m
    _ = ∑ i, ∑ j, ∑ σ' with T.sheet j = σ' * T.sheet i,
          Λ σ' m * (h i * h j * T.scale j * w i j m) := by
        simp [sheets, Finset.sum_filter, Finset.mul_sum, Finset.sum_comm (s := .univ (α := G))]
    _ = ∑ i, ∑ j, a i j m := by
        simp [← mul_inv_eq_iff_eq_mul, Finset.sum_filter, a, σ, mul_left_comm (Λ _ _)]
  have summable (i j) : Summable (a i j) :=
    (summable_of_ne_finset_zero fun m far => mul_eq_zero_of_right _
      (autocorrelation_div_eq_zero q_pos (div_pos (pos i) (pos j)) far)).mul_left _
  calc primeSide Λ (T.trapezoids h) = ∑' m, ∑ i, ∑ j, a i j m := tsum_congr term
    _ = ∑ i, ∑ j, ∑' m, a i j m := by simp [Summable.tsum_finsetSum, summable, summable_sum]
    _ = _ := by simp only [a, tsum_mul_left, σ, w]

end Ladder

end ExplicitFormula
