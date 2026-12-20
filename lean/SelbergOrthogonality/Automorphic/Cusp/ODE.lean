module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.Cusp

def polyExp (c : ℕ → ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ range m, ((t : ℂ) ^ i / (i.factorial : ℂ)) * c i

theorem hasDerivAt_polyExp (c : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    HasDerivAt (polyExp c (m + 1)) (polyExp (fun i => c (i + 1)) m t) t := by
  unfold polyExp
  have h : ∀ i ∈ range (m + 1), HasDerivAt (fun s : ℝ => ((s : ℂ) ^ i / (i.factorial : ℂ)) * c i)
      ((i : ℂ) * (t : ℂ) ^ (i - 1) / (i.factorial : ℂ) * c i) t := by
    intro i _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ i) ((i : ℂ) * (t : ℂ) ^ (i - 1)) t := by
      have := (hasDerivAt_pow i (t : ℂ)).comp_ofReal
      simpa using this
    exact (h1.div_const _).mul_const _
  convert HasDerivAt.fun_sum h using 1
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hi : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  field_simp

theorem polyExp_zero (c : ℕ → ℂ) (m : ℕ) : polyExp c (m + 1) 0 = c 0 := by
  unfold polyExp
  rw [sum_range_succ']
  simp

theorem ode_chain (u : ℕ → ℝ → ℂ) (μ : ℂ) (K : ℕ)
    (hu : ∀ i t, HasDerivAt (u i) (μ * u i t + u (i + 1) t) t) (hK : ∀ t, u K t = 0) :
    ∀ m j, j + m = K → ∀ t, u j t = Complex.exp (μ * t) * polyExp (fun i => u (j + i) 0) m t := by
  intro m
  induction m with
  | zero =>
    intro j hj t
    rw [add_zero] at hj
    subst hj
    simp [polyExp, hK]
  | succ m ih =>
    intro j hj t
    have ih' := ih (j + 1) (by omega)
    set w : ℝ → ℂ := fun s => Complex.exp (-(μ * s)) * u j s -
      polyExp (fun i => u (j + i) 0) (m + 1) s with hw
    have hexp : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (-(μ * r))) (-μ * Complex.exp (-(μ * s))) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => -(μ * (r : ℂ))) (-μ) s := by
        have := (((hasDerivAt_id (s : ℂ)).const_mul μ).fun_neg).comp_ofReal
        simpa using this
      have := h1.cexp
      rw [mul_comm] at this
      exact this
    have hder : ∀ s, HasDerivAt w 0 s := by
      intro s
      have h2 := ((hexp s).mul (hu j s)).sub (hasDerivAt_polyExp (fun i => u (j + i) 0) m s)
      convert h2 using 1
      rw [ih' s]
      have e1 : (fun i => u (j + (i + 1)) 0) = fun i => u (j + 1 + i) 0 := by
        funext i; congr 1; omega
      rw [e1]
      have e2 : Complex.exp (-(μ * s)) * Complex.exp (μ * s) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination (-(polyExp (fun i => u (j + 1 + i) 0) m s)) * e2
    have hconst := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0
    have hw0 : w 0 = 0 := by
      simp only [hw, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
      rw [polyExp_zero]
      simp
    rw [hw0] at hconst
    simp only [hw, sub_eq_zero] at hconst
    have e3 : Complex.exp (μ * t) * Complex.exp (-(μ * t)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc u j t = Complex.exp (μ * t) * (Complex.exp (-(μ * t)) * u j t) := by
          rw [← mul_assoc, e3, one_mul]
      _ = _ := by rw [hconst]

end Selberg.Automorphic.Cusp
