module

public import SelbergOrthogonality.Radial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
open Real Set Filter Topology
namespace Selberg.Radial

theorem cpos {x : ℝ} (hx : 0 < x) (z : ℂ) : (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

theorem cpow_contDiffOn (c : ℂ) (n : ℕ) :
    ContDiffOn ℝ n (fun r : ℝ => (r : ℂ) ^ c) (Ioi 0) := by
  have h : ContDiffOn ℝ n (fun r : ℝ => Complex.exp ((Real.log r : ℂ) * c)) (Ioi 0) := by
    have hl : ContDiffOn ℝ n Real.log (Ioi 0) :=
      Real.contDiffOn_log.mono fun r hr => ne_of_gt hr
    have hl' : ContDiffOn ℝ n (fun r : ℝ => (Real.log r : ℂ)) (Ioi 0) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hl
    exact Complex.contDiff_exp.comp_contDiffOn (hl'.mul contDiffOn_const)
  exact h.congr fun r hr => cpos hr c

theorem iter_cpow (c : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun r : ℝ => (r : ℂ) ^ c) x =
      (∏ i ∈ Finset.range j, (c - i)) * (x : ℂ) ^ (c - j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j (fun r : ℝ => (r : ℂ) ^ c) =ᶠ[𝓝 x]
        fun r => (∏ i ∈ Finset.range j, (c - i)) * (r : ℂ) ^ (c - j) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun r hr => ih hr
    rw [h.deriv_eq, Finset.prod_range_succ]
    by_cases hcj : c - j = 0
    · have : (fun r : ℝ => (∏ i ∈ Finset.range j, (c - i)) * (r : ℂ) ^ (c - j)) =
          fun _ => (∏ i ∈ Finset.range j, (c - i)) := by
        funext r; rw [hcj, Complex.cpow_zero, mul_one]
      rw [this, deriv_const, hcj, mul_zero, zero_mul]
    · rw [((hasDerivAt_ofReal_cpow_const hx.ne' hcj).const_mul _).deriv]
      push_cast
      ring_nf

theorem norm_prod_sub_le (c : ℂ) (j : ℕ) :
    ‖∏ i ∈ Finset.range j, (c - i)‖ ≤ (‖c‖ + j) ^ j := by
  have key : ∀ m ≤ j, ‖∏ i ∈ Finset.range m, (c - i)‖ ≤ (‖c‖ + j) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, norm_mul, pow_succ]
      have h1 := ih (by omega)
      have h2 : ‖c - m‖ ≤ ‖c‖ + j := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast]
        have : (m : ℝ) ≤ j := by exact_mod_cast (by omega : m ≤ j)
        linarith
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  exact key j le_rfl

theorem cpow_interp {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) {c : ℂ} (hc : c.re ≤ 0) (n : ℕ)
    {ι : Type*} (S : Finset ι) (A : ι → ℝ) {x : ℝ} (xs : ι → ℝ) (hx : x ∈ Icc α β)
    (hxs : ∀ i ∈ S, xs i ∈ Icc α β)
    (hexact : ∀ j ≤ n, ∑ i ∈ S, A i * (xs i - α) ^ j = (x - α) ^ j) :
    ‖(x : ℂ) ^ c - ∑ i ∈ S, A i • (xs i : ℂ) ^ c‖ ≤
      (1 + ∑ i ∈ S, |A i|) *
        ((‖c‖ + (n + 1)) ^ (n + 1) * α ^ (c.re - (n + 1)) * (β - α) ^ (n + 1)) := by
  have hsub : Icc α β ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hα hy.1
  have hcd := (cpow_contDiffOn c (n + 1)).mono hsub
  have hW : 0 ≤ ∑ i ∈ S, |A i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq
    have hx' : x = α := le_antisymm hx.2 hx.1
    have hxs' : ∀ i ∈ S, xs i = α := fun i hi => le_antisymm (hxs i hi).2 (hxs i hi).1
    have h0 := hexact 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at h0
    have e : ∑ i ∈ S, A i • (xs i : ℂ) ^ c = (x : ℂ) ^ c := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hxs' i hi], ← Finset.sum_smul, h0, one_smul,
        hx']
    rw [e, sub_self, norm_zero]
    positivity
  have key := interp_taylor (n := n) (g := fun r : ℝ => (r : ℂ) ^ c) hab
    (by exact_mod_cast hcd)
    (C := (‖c‖ + (n + 1)) ^ (n + 1) * α ^ (c.re - (n + 1)))
    (fun y hy => by
      have hy0 : 0 < y := hsub hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
        ((cpow_contDiffOn c (n + 1)).contDiffAt (Ioi_mem_nhds hy0)) hy, iter_cpow c _ hy0,
        norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have e1 := norm_prod_sub_le c (n + 1)
      push_cast at e1 ⊢
      have e2 : y ^ (c.re - ((n:ℝ) + 1)) ≤ α ^ (c.re - ((n:ℝ) + 1)) :=
        rpow_le_rpow_of_nonpos hα hy.1 (by linarith)
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      gcongr)
    S A xs hx hxs hexact
  refine key.trans ?_
  gcongr
  exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem cpow_triv {α : ℝ} (hα : 0 < α) {c : ℂ} (hc : c.re ≤ 0) {ι : Type*} (S : Finset ι)
    (A : ι → ℝ) {x : ℝ} (xs : ι → ℝ) (hx : α ≤ x) (hxs : ∀ i ∈ S, α ≤ xs i) :
    ‖(x : ℂ) ^ c - ∑ i ∈ S, A i • (xs i : ℂ) ^ c‖ ≤ (1 + ∑ i ∈ S, |A i|) * α ^ c.re := by
  have hb : ∀ y : ℝ, α ≤ y → ‖(y : ℂ) ^ c‖ ≤ α ^ c.re := fun y hy => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hα.trans_le hy)]
    exact rpow_le_rpow_of_nonpos hα hy hc
  calc ‖(x : ℂ) ^ c - ∑ i ∈ S, A i • (xs i : ℂ) ^ c‖
      ≤ ‖(x : ℂ) ^ c‖ + ∑ i ∈ S, |A i| * ‖(xs i : ℂ) ^ c‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ α ^ c.re + ∑ i ∈ S, |A i| * α ^ c.re := by
        gcongr with i hi
        · exact hb x hx
        · exact hb _ (hxs i hi)
    _ = (1 + ∑ i ∈ S, |A i|) * α ^ c.re := by rw [← Finset.sum_mul]; ring

end Selberg.Radial
