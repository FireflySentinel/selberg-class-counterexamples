module

public import SelbergOrthogonality.Radial.Strip.Block
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.MellinTransform

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

theorem poly_aeval_bound (p : Polynomial ℤ) :
    ∃ A ≥ 0, ∀ x : ℝ, |Polynomial.aeval x p| ≤ A * (1 + |x|) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [zsmul_eq_mul, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |x| ^ i ≤ (1 + |x|) ^ i := pow_le_pow_left₀ (abs_nonneg x) (by linarith) i
    _ ≤ (1 + |x|) ^ p.natDegree :=
        pow_le_pow_right₀ (by linarith [abs_nonneg x])
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem gauss_deriv_bound (n : ℕ) : ∃ B ≥ 0, ∀ x : ℝ,
    |iteratedDeriv n (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x| ≤ B * Real.exp (-(x ^ 2 / 4)) := by
  obtain ⟨A, hA, hAb⟩ := poly_aeval_bound (Polynomial.hermite n)
  rw [Polynomial.natDegree_hermite] at hAb
  refine ⟨A * n.factorial * Real.exp 2, by positivity, fun x => ?_⟩
  rw [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, abs_mul,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hAb x
  have h2 : (1 + |x|) ^ n ≤ n.factorial * Real.exp (1 + |x|) := by
    have := Real.pow_div_factorial_le_exp (1 + |x|) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h3 : Real.exp (1 + |x|) * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp 2 * Real.exp (-(x ^ 2 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (|x| - 2), sq_abs x]
  calc |Polynomial.aeval x (Polynomial.hermite n)| * Real.exp (-(x ^ 2 / 2))
      ≤ A * (1 + |x|) ^ n * Real.exp (-(x ^ 2 / 2)) := by gcongr
    _ ≤ A * (n.factorial * Real.exp (1 + |x|)) * Real.exp (-(x ^ 2 / 2)) := by gcongr
    _ = A * n.factorial * (Real.exp (1 + |x|) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ A * n.factorial * (Real.exp 2 * Real.exp (-(x ^ 2 / 4))) := by gcongr
    _ = A * n.factorial * Real.exp 2 * Real.exp (-(x ^ 2 / 4)) := by ring

theorem gauss_contDiff (n : ℕ) : ContDiff ℝ n (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) :=
  Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2).neg

theorem phi_deriv_bound (k : ℕ) : ∃ B ≥ 0, ∀ {y : ℝ}, 0 < y → ∀ s : ℝ,
    |iteratedDeriv k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
      B * (2 * π * y) ^ ((k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2) := by
  obtain ⟨B, hB, hb⟩ := gauss_deriv_bound k
  refine ⟨B, hB, fun {y} hy s => ?_⟩
  set c := Real.sqrt (2 * π * y)
  have hc2 : c ^ 2 = 2 * π * y := Real.sq_sqrt (by positivity)
  have hf : (fun s : ℝ => Real.exp (-π * y * s ^ 2)) =
      fun s => (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (c * s) := by
    funext s; congr 1; rw [mul_pow, hc2]; ring
  rw [hf, iteratedDeriv_comp_const_mul (gauss_contDiff k) c]
  simp only
  rw [abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := hb (c * s)
  have h2 : c ^ k = (2 * π * y) ^ ((k : ℝ) / 2) := by
    simp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  have h3 : Real.exp (-((c * s) ^ 2 / 4)) = Real.exp (-(π * y * s ^ 2) / 2) := by
    congr 1; rw [mul_pow, hc2]; ring
  rw [h3] at h1
  rw [← h2]
  calc c ^ k * |iteratedDeriv k (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (c * s)|
      ≤ c ^ k * (B * Real.exp (-(π * y * s ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B * c ^ k * Real.exp (-(π * y * s ^ 2) / 2) := by ring

theorem gauss_interp {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hk : 1 ≤ k) (hc : c.Good d Q k lam) {B : ℝ}
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ, |iteratedDeriv k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
      B * (2 * π * y) ^ ((k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    {y : ℝ} (hy : 0 < y) {s : ℝ} (hs : s ∈ Icc (rad d Q c.a) (rad d Q c.b)) :
    |Real.exp (-π * y * s ^ 2) - ∑ p ∈ c.S, c.wt d Q k p s * Real.exp (-π * y * rad d Q p ^ 2)| ≤
      (1 + ∑ p ∈ c.S, |c.wt d Q k p s|) * (B * (2 * π * y) ^ ((k : ℝ) / 2) *
        Real.exp (-(π * y * rad d Q c.a ^ 2) / 2) * (rad d Q c.b - rad d Q c.a) ^ k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set α := rad d Q c.a
  set β := rad d Q c.b
  have hα : 0 ≤ α := rad_nonneg d hQ hc.a_nonneg
  have hαβ : α < β := Cell.rad_strict hd hQ hc.a_nonneg hc.a_lt
  have hcd : ContDiff ℝ (n + 1) (fun s : ℝ => Real.exp (-π * y * s ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))
  have hxs : ∀ p ∈ c.S, rad d Q p ∈ Icc α β := fun p hp =>
    ⟨Cell.rad_mono hd hQ hc.a_nonneg (hc.mem p hp).1.le,
      Cell.rad_mono hd hQ (hc.a_nonneg.trans (hc.mem p hp).1.le) (hc.mem p hp).2⟩
  have key := interp_taylor (n := n) (g := fun s : ℝ => Real.exp (-π * y * s ^ 2)) hαβ.le
    (by exact_mod_cast hcd.contDiffOn)
    (C := B * (2 * π * y) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(π * y * α ^ 2) / 2))
    (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hαβ)
        (by exact_mod_cast hcd.contDiffAt) ht, Real.norm_eq_abs]
      refine (hBd hy t).trans ?_
      have hB : 0 ≤ B := by
        have := (abs_nonneg _).trans (hBd hy 0)
        have h0 : 0 < (2 * π * y) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(π * y * 0 ^ 2) / 2) := by
          positivity
        by_contra hneg
        push Not at hneg
        nlinarith
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have : α ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hα ht.1 2
      have : 0 ≤ π * y := by positivity
      nlinarith)
    c.S (fun p => c.wt d Q (n + 1) p s) (x := s) (fun p => rad d Q p) hs hxs
    (fun j hj => Cell.wt_exact hd hQ hc s (by omega))
  simp only [smul_eq_mul, Real.norm_eq_abs] at key
  refine key.trans ?_
  have hW : 0 ≤ 1 + ∑ p ∈ c.S, |c.wt d Q (n + 1) p s| := by positivity
  apply mul_le_mul_of_nonneg_left _ hW
  have hC0 : 0 ≤ B * (2 * π * y) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(π * y * α ^ 2) / 2) * (β - α) ^ (n + 1) := by
    have := (abs_nonneg _).trans (key.trans (le_refl _))
    have hB : 0 ≤ B := by
      have := (abs_nonneg _).trans (hBd hy 0)
      have h0 : 0 < (2 * π * y) ^ (((n + 1 : ℕ) : ℝ) / 2) * Real.exp (-(π * y * 0 ^ 2) / 2) := by
        positivity
      by_contra hneg
      push Not at hneg
      nlinarith
    have : 0 ≤ β - α := by linarith
    positivity
  have hf : (1:ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos n)
  exact div_le_self hC0 hf

end Selberg.Radial
