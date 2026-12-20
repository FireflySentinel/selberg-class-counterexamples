module

public import SelbergOrthogonality.ZeroCount.ChosenBlockSum
public import SelbergOrthogonality.ZeroCount.ChosenSums

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem sum_dyadic_Ioc (c : ℕ → ℂ) (I : ℕ) :
    ∑ i ∈ range I, ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n = ∑ n ∈ Ioc 1 (2 ^ I), c n := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_range_succ, ih, ← pow_succ',
      Finset.sum_Ioc_consecutive _ Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos (Nat.le_succ I))]

theorem sum_Icc_one (c : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, c n = c 1 + ∑ n ∈ Ioc 1 N, c n := by
  rw [← Finset.sum_Ioc_add_eq_sum_Icc hN, add_comm]

def ePoly (i₀ : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ := ∑ n ∈ Icc 1 (2 ^ i₀), a n * (n : ℂ) ^ (-s)

def eInt (i₀ : ℕ) (v : ℝ → ℂ) (s : ℂ) : ℂ := ∫ y in (0 : ℝ)..(2 ^ i₀ : ℝ), v y * (y : ℂ) ^ (-s)

theorem eZero_eq (i₀ : ℕ) (a : ℕ → ℂ) (v : ℝ → ℂ) (s : ℂ) :
    eZero i₀ a v s = ePoly i₀ a s + eInt i₀ v s := rfl

theorem rms_ePoly (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q)
    {S : Finset ℕ} {t : ℕ → ℝ} {CL U lR : ℝ} (hCL : 0 ≤ CL) (hU : 0 ≤ U) (hlR : 0 ≤ lR)
    (hLS : ∀ i : ℕ, ∀ c : ℕ → ℂ, ∑ u ∈ S,
        ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      CL * (U + 2 ^ i * lR) * ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx : 3 / 5 ≤ x) :
    rms S (fun u => ePoly X.i₀ X.a₀ (q u)) ≤
      Q ^ (-(b / 8)) * (Real.sqrt (CL * U) + Real.sqrt (CL * (2 ^ X.i₀ * lR))) *
        (1 - qTen)⁻¹ := by
  have hQ8 : 0 < Q ^ (-(b / 8)) := Real.rpow_pos_of_pos hQ _
  have e : ∀ u, ePoly X.i₀ X.a₀ (q u) =
      ∑ i ∈ range X.i₀, ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), X.a₀ n * (n : ℂ) ^ (-(q u)) := by
    intro u
    unfold ePoly
    rw [sum_Icc_one _ _ Nat.one_le_two_pow, hspec.atoms_initial.1, zero_mul, zero_add,
      sum_dyadic_Ioc]
  rw [rms_congr (g := fun u => ∑ i ∈ range X.i₀,
      ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), X.a₀ n * (n : ℂ) ^ (-(q u))) (fun u _ => e u)]
  refine (rms_sum_le S (range X.i₀) _).trans ?_
  have hterm : ∀ i ∈ range X.i₀,
      rms S (fun u => ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), X.a₀ n * (n : ℂ) ^ (-(q u))) ≤
        Q ^ (-(b / 8)) * (Real.sqrt (CL * U) + Real.sqrt (CL * (2 ^ X.i₀ * lR))) * qTen ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hP0 : (0 : ℝ) < 2 ^ i := by positivity
    have hpos : ∀ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), 0 < n := fun n hn =>
      lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    refine (ms_poly hpos (hLS i) X.a₀ hq).trans ?_
    have hcoef : ∀ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖X.a₀ n‖ ≤ Q ^ (-(b / 8)) := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
      have h2' : n ≤ 2 ^ X.i₀ := by
        calc n ≤ 2 * 2 ^ i := h2
          _ = 2 ^ (i + 1) := by ring
          _ ≤ 2 ^ X.i₀ := Nat.pow_le_pow_right two_pos hi
      have h1' : 2 ≤ n := by
        have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        omega
      rw [hspec.atoms_initial.2 n h1' h2']
      exact hspec.coeff_le n h1'
    have hcard : (((Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => X.a₀ n ≠ 0).card : ℝ) ≤ 2 ^ i := by
      have h1 := Finset.card_filter_le (Ioc (2 ^ i) (2 * 2 ^ i)) (fun n => X.a₀ n ≠ 0)
      rw [Nat.card_Ioc] at h1
      have : 2 * 2 ^ i - 2 ^ i = 2 ^ i := by omega
      rw [this] at h1
      exact_mod_cast h1
    have hsum := sum_supp_le (N := Ioc (2 ^ i) (2 * 2 ^ i)) (e := -(2 * x))
      (E := ((2 : ℝ) ^ i) ^ (-(2 * x))) hQ8.le hcoef hcard
      (fun n hn => by
        have : ((2 : ℝ) ^ i) ≤ n := by
          have := (Finset.mem_Ioc.mp hn).1
          exact_mod_cast this.le
        exact Real.rpow_le_rpow_of_nonpos hP0 this (by linarith))
      (by positivity)
    have hΛ : 0 ≤ CL * (U + 2 ^ i * lR) := by positivity
    have hP1 : (2 : ℝ) ^ i ≤ 2 ^ X.i₀ := pow_le_pow_right₀ (by norm_num) hi.le
    have hsq : Real.sqrt (CL * (U + 2 ^ i * lR)) ≤
        Real.sqrt (CL * U) + Real.sqrt (CL * (2 ^ X.i₀ * lR)) := by
      rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      have : 0 ≤ 2 * Real.sqrt (CL * U) * Real.sqrt (CL * (2 ^ X.i₀ * lR)) := by positivity
      have : CL * (2 ^ i * lR) ≤ CL * (2 ^ X.i₀ * lR) := by gcongr
      nlinarith
    have hpw : ((2 : ℝ) ^ i) ^ (1 / 2 - x) ≤ qTen ^ i := by
      have h1 : ((2 : ℝ) ^ i) ^ (1 / 2 - x) ≤ ((2 : ℝ) ^ i) ^ (-(1 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
      have h2 : ((2 : ℝ) ^ i) ^ (-(1 / 10 : ℝ)) = qTen ^ i := by
        unfold qTen
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      linarith
    calc Real.sqrt (CL * (U + 2 ^ i * lR) *
          ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖X.a₀ n‖ ^ 2 * (n : ℝ) ^ (-(2 * x)))
        ≤ Real.sqrt (CL * (U + 2 ^ i * lR) *
          ((Q ^ (-(b / 8))) ^ 2 * ((2 : ℝ) ^ i) ^ (-(2 * x)) * 2 ^ i)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hΛ)
      _ = Real.sqrt (CL * (U + 2 ^ i * lR)) * (Q ^ (-(b / 8)) * ((2 : ℝ) ^ i) ^ (1 / 2 - x)) := by
          rw [Real.sqrt_mul hΛ]
          congr 1
          apply Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity) |>.mpr
          have e3 : ((2 : ℝ) ^ i) ^ (1 / 2 - x) * ((2 : ℝ) ^ i) ^ (1 / 2 - x) =
              ((2 : ℝ) ^ i) ^ (-(2 * x)) * 2 ^ i := by
            have : ((2 : ℝ) ^ i) ^ (-(2 * x)) * 2 ^ i = ((2 : ℝ) ^ i) ^ (-(2 * x) + 1) := by
              rw [Real.rpow_add hP0, Real.rpow_one]
            rw [this, ← Real.rpow_add hP0]
            congr 1; ring
          calc Q ^ (-(b / 8)) * ((2 : ℝ) ^ i) ^ (1 / 2 - x) *
                (Q ^ (-(b / 8)) * ((2 : ℝ) ^ i) ^ (1 / 2 - x))
              = (Q ^ (-(b / 8))) ^ 2 * (((2 : ℝ) ^ i) ^ (1 / 2 - x) *
                  ((2 : ℝ) ^ i) ^ (1 / 2 - x)) := by ring
            _ = _ := by rw [e3]; ring
      _ ≤ (Real.sqrt (CL * U) + Real.sqrt (CL * (2 ^ X.i₀ * lR))) *
            (Q ^ (-(b / 8)) * qTen ^ i) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← tsum_geometric_of_lt_one qTen_pos.le qTen_lt_one]
  exact (summable_geometric_of_lt_one qTen_pos.le qTen_lt_one).sum_le_tsum _
    (fun i _ => pow_nonneg qTen_pos.le i)

end Selberg.ZeroCount
