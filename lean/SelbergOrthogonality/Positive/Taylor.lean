module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
open Real Finset

namespace Selberg.Positive

def pc (c : ℂ) (j : ℕ) : ℂ := (∏ i ∈ range j, (c - i)) / (j.factorial : ℂ)

def taylorPoly (c : ℂ) (J : ℕ) (y h : ℝ) : ℂ :=
  ∑ j ∈ range J, pc c j * (y:ℂ)^(c-j) * (h:ℂ)^j

def taylorRem (c : ℂ) (J : ℕ) (y h : ℝ) : ℂ :=
  ((y+h:ℝ):ℂ)^c - taylorPoly c J y h

def pochNorm (c : ℂ) (J : ℕ) : ℝ := ∏ i ∈ range J, ‖c - i‖

theorem pc_succ (c : ℂ) (i : ℕ) : pc c (i+1) * ((i:ℂ)+1) = c * pc (c-1) i := by
  unfold pc
  rw [prod_range_succ', Nat.factorial_succ]
  have h1 : ∏ k ∈ range i, (c - ((k+1:ℕ):ℂ)) = ∏ k ∈ range i, (c - 1 - (k:ℂ)) := by
    refine prod_congr rfl fun k _ => ?_
    push_cast; ring
  rw [h1]
  have hf : ((i.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  push_cast
  field_simp
  ring

theorem hasDerivAt_ofReal_add_cpow {y w : ℝ} (hyw : 0 < y + w) (c : ℂ) :
    HasDerivAt (fun h : ℝ => ((y+h:ℝ):ℂ)^c) (c * ((y+w:ℝ):ℂ)^(c-1)) w := by
  have hs : ((y:ℂ) + (w:ℂ)) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_mem_slitPlane.mpr hyw
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := c) hs).hasDerivAt.comp (w:ℂ)
    ((hasDerivAt_id (w:ℂ)).const_add (y:ℂ))
  have h2 := h1.comp_ofReal
  convert h2 using 1
  · funext h; simp [Function.comp]
  · push_cast; ring

theorem hasDerivAt_taylorPoly_succ (c : ℂ) (J : ℕ) (y w : ℝ) :
    HasDerivAt (fun h : ℝ => taylorPoly c (J+1) y h) (c * taylorPoly (c-1) J y w) w := by
  unfold taylorPoly
  have hterm : ∀ j ∈ range (J+1), HasDerivAt (fun h : ℝ => pc c j * (y:ℂ)^(c-j) * (h:ℂ)^j)
      (pc c j * (y:ℂ)^(c-j) * ((j:ℂ) * (w:ℂ)^(j-1))) w := by
    intro j _
    have hp : HasDerivAt (fun h : ℝ => (h:ℂ)^j) ((j:ℂ) * (w:ℂ)^(j-1)) w := by
      have := (hasDerivAt_pow j (w:ℂ)).comp_ofReal
      simpa using this
    exact hp.const_mul _
  have hs := HasDerivAt.fun_sum hterm
  convert hs using 1
  rw [sum_range_succ', mul_sum]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have hpc := pc_succ c i
  have e1 : c - ((i+1:ℕ):ℂ) = c - 1 - (i:ℂ) := by push_cast; ring
  rw [e1]
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination (-((y:ℂ)^(c-1-(i:ℂ)) * (w:ℂ)^i)) * hpc

theorem hasDerivAt_taylorRem_succ {y w : ℝ} (hyw : 0 < y + w) (c : ℂ) (J : ℕ) :
    HasDerivAt (fun h : ℝ => taylorRem c (J+1) y h) (c * taylorRem (c-1) J y w) w := by
  unfold taylorRem
  have := (hasDerivAt_ofReal_add_cpow hyw c).sub (hasDerivAt_taylorPoly_succ c J y w)
  convert this using 1
  ring

theorem taylorRem_zero_right (c : ℂ) (J : ℕ) (y : ℝ) (hJ : 0 < J) :
    taylorRem c J y 0 = 0 := by
  unfold taylorRem taylorPoly
  obtain ⟨J', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  rw [sum_range_succ']
  have hz : ∀ i ∈ range J', pc c (i+1) * (y:ℂ)^(c-((i+1:ℕ):ℂ)) * ((0:ℝ):ℂ)^(i+1) = 0 := by
    intro i _; simp
  rw [sum_eq_zero hz]
  simp [pc]

theorem norm_ofReal_cpow_le {y h : ℝ} (hy : 0 < y) (hh : 0 ≤ h) {c : ℂ} (hc : c.re ≤ 0) :
    ‖((y+h:ℝ):ℂ)^c‖ ≤ y^c.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact rpow_le_rpow_of_nonpos hy (by linarith) hc

theorem taylorRem_bound (J : ℕ) : ∀ (c : ℂ), c.re ≤ 0 → ∀ {y h : ℝ}, 0 < y → 0 ≤ h →
    ‖taylorRem c J y h‖ ≤ pochNorm c J / (J.factorial : ℝ) * h^J * y^(c.re - J) := by
  induction J with
  | zero =>
    intro c hc y h hy hh
    simp only [taylorRem, taylorPoly, range_zero, sum_empty, sub_zero, pochNorm, prod_empty,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero, CharP.cast_eq_zero]
    exact norm_ofReal_cpow_le hy hh hc
  | succ J ih =>
    intro c hc y h hy hh
    have hc1 : (c-1).re ≤ 0 := by simp; linarith
    set K : ℝ := ‖c‖ * (pochNorm (c-1) J / (J.factorial : ℝ)) * y^((c-1).re - J)
    have hK : 0 ≤ K := by unfold K pochNorm; positivity
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun w : ℝ => taylorRem c (J+1) y w) (a := 0) (b := h)
      (f' := fun w => c * taylorRem (c-1) J y w)
      (B := fun w => K / ((J:ℝ)+1) * w^(J+1)) (B' := fun w => K * w^J)
      (fun w hw => (hasDerivAt_taylorRem_succ (by linarith [hw.1]) c J).continuousAt.continuousWithinAt)
      (fun w hw => (hasDerivAt_taylorRem_succ (by linarith [hw.1]) c J).hasDerivWithinAt)
      (by simp [taylorRem_zero_right c (J+1) y (Nat.succ_pos J)])
      (by fun_prop)
      (fun w _ => by
        have := ((hasDerivAt_pow (J+1) w).const_mul (K / ((J:ℝ)+1))).hasDerivWithinAt (s := Set.Ici w)
        convert this using 1
        push_cast
        field_simp)
      (fun w hw => by
        rw [norm_mul]
        have := ih (c-1) hc1 hy hw.1
        calc ‖c‖ * ‖taylorRem (c-1) J y w‖ ≤ ‖c‖ * (pochNorm (c-1) J / (J.factorial : ℝ) * w^J *
            y^((c-1).re - J)) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = K * w^J := by unfold K; ring)
      (Set.right_mem_Icc.mpr hh)
    refine key.trans (le_of_eq ?_)
    unfold K pochNorm
    rw [prod_range_succ', Nat.factorial_succ]
    have e1 : ∏ k ∈ range J, ‖c - ((k+1:ℕ):ℂ)‖ = ∏ k ∈ range J, ‖c - 1 - (k:ℂ)‖ := by
      refine prod_congr rfl fun k _ => ?_
      push_cast; ring_nf
    rw [e1]
    have e2 : (c-1).re - (J:ℝ) = c.re - ((J+1:ℕ):ℝ) := by simp; ring
    rw [e2]
    simp only [CharP.cast_eq_zero, sub_zero]
    have hf : (J.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos J).ne'
    push_cast
    field_simp

end Selberg.Positive
