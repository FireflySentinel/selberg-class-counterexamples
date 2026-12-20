module

public import Lib.LFunction.Artin.OneSidedBound
public import New.Zeta.CastelnuovoSeveri

@[expose] public section

open Filter Finset LSeries Mellin NumberField Real

namespace ExplicitFormula

def HasLadderBound {G : Type*} [Group G] (x₀ : ℝ) (e : G → ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ x ≥ x₀, ∀ {N : ℕ} (τ : Fin N → G) {y : Fin N → ℝ}, (∀ i, 0 < y i) →
    ∑ j, ∑ i > j, y i * y j * e (τ j * (τ i)⁻¹) ((i - j) * x) ≤
      C * ∑ i, y i ^ 2 * ((i + 1) * x + log N)

variable {L : Type} [Field L] [NumberField L] {Q : ℕ} {q : ℝ}

variable (L) in

theorem exists_hasLadderBound [IsGalois ℚ L] [Fact (IsSquare (-1 : L))] :
    ∃ q > (1 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧
      HasLadderBound (log (2 * q)) (primeError L Q q) := by
  obtain ⟨q, hq, Q, hQ, C, hC, inequality⟩ := exists_castelnuovoSeveri L
  set κ := (∫ μ in Set.Ioi 0, trapezoid q μ) * log q
  have one_lt : 1 < q := one_lt_two.trans_le hq
  have κ_nonneg : 0 ≤ κ :=
    mul_nonneg (MeasureTheory.integral_nonneg (trapezoid_nonneg q)) (log_pos one_lt).le
  refine ⟨q, one_lt, Q, hQ, C + κ, by positivity, fun x le_x N τ y pos => ?_⟩
  let T : Ladder Gal(L/ℚ) N q := ⟨τ, x, hq, le_x⟩
  let Λ (σ : Gal(L/ℚ)) := roughPart Q (frobeniusVonMangoldt L σ)
  let root (i : Fin N) := exp (i * T.step / 2)
  have scale_eq (i) : T.scale i = root i ^ 2 := by simp [Ladder.scale, root, sq, ← exp_add]
  let h (i) := y i / root i
  have h_pos (i) : 0 < h i := by positivity [pos i]
  let S (i j) := smoothedSum q (Λ (T.sheet j * (T.sheet i)⁻¹)) (T.scale i / T.scale j)
  let P (i j) := h i * h j * T.scale j * S i j
  let D (i j) := κ * (h i * T.scale i) * h j
  let a (i j) := P i j - D i j
  have P_nonneg (i j) : 0 ≤ P i j := by
    have nonneg : 0 ≤ S i j := tsum_nonneg fun n => mul_nonneg
      (Set.indicator_nonneg (fun m _ => frobeniusVonMangoldt_nonneg L _ m) n)
      (autocorrelation_nonneg ..)
    positivity [h_pos i, h_pos j, T.scale_pos j]
  have pair (i j) : y i * y j * primeError L Q q (T.sheet j * (T.sheet i)⁻¹) ((i - j) * T.step) ≤
      a i j + a j i :=
    calc _ = y i * y j * ((S i j - κ * (T.scale i / T.scale j + 1)) / (root i / root j)) := by
          simp only [primeError, integral_autocorrelation one_lt, sub_mul _ _ T.step,
            sub_div (_ * T.step), exp_sub]
          rfl
      _ = P i j - (D i j + D j i) := by
          simp only [P, D, h, scale_eq]
          field [root]
      _ ≤ _ := by linear_combination P_nonneg j i
  have all := calc ∑ j, ∑ i, a i j
    _ = primeSide Λ (T.trapezoids h) - T.degreeProduct h := by
        rw [sum_comm, T.primeSide_trapezoids]
        simp only [a, D, sum_sub_distrib, ← mul_sum, ← sum_mul]
        rfl
    _ ≤ C * T.errorTerm h := sub_le_iff_le_add'.2 (inequality N T h h_pos)
  have diagonal := calc -∑ j, a j j
    _ ≤ κ * ∑ j, T.scale j * h j ^ 2 := by
        rw [← sum_neg_distrib, mul_sum]
        exact sum_le_sum fun j _ => by linear_combination P_nonneg j j
    _ ≤ κ * T.errorTerm h := by grw [T.sum_le_errorTerm]
  have square (i) : T.scale i * h i ^ 2 = y i ^ 2 := by
    rw [scale_eq]
    field [h, root]
  calc _ ≤ ∑ j, ∑ i > j, (a i j + a j i) := sum_le_sum fun j _ => sum_le_sum fun i _ => pair i j
    _ = ∑ j, ∑ i, a i j - ∑ j, a j j := by
        simp [sum_sum_Ioi_add_eq_sum_sum_off_diag, compl_eq_univ_sdiff]
    _ ≤ (C + κ) * T.errorTerm h := by linarith [all, diagonal]
    _ = (C + κ) * ∑ i, y i ^ 2 * ((i + 1) * T.step + log N) := by
        simp only [Ladder.errorTerm, square]

theorem HasLadderBound.hasOneSidedPrimeBound
    (h : HasLadderBound (log (2 * q)) (primeError L Q q)) (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasOneSidedPrimeBound L Q q := by
  obtain ⟨C, hC, ladder⟩ := h
  refine ⟨hq, hQ, 5 * C, by positivity, fun σ u pos => ?_⟩
  obtain near | far := le_total u (log (2 * q))
  ·
    exact (primeError_nonpos hq hQ σ near).trans (by positivity)
  have two : primeError L Q q σ u ≤ C * (u + log 2 + ((1 + 1) * u + log 2)) := by
    simpa [show Ioi (1 : Fin 2) = ∅ from rfl] using ladder u far ![σ, 1] (y := 1) (by simp)
  have log_le : log 2 ≤ u := (log_le_log two_pos (by linarith)).trans far
  grw [two, log_le]
  linarith

end ExplicitFormula
