module

public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

noncomputable section
open Set Finset
open scoped Nat
namespace Selberg.Radial

theorem interp_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {g : ℝ → E} {α β C : ℝ} (hab : α ≤ β) (hg : ContDiffOn ℝ (n + 1) g (Icc α β))
    (hC : ∀ y ∈ Icc α β, ‖iteratedDerivWithin (n + 1) g (Icc α β) y‖ ≤ C)
    {ι : Type*} (S : Finset ι) (A : ι → ℝ) {x : ℝ} (xs : ι → ℝ) (hx : x ∈ Icc α β)
    (hxs : ∀ i ∈ S, xs i ∈ Icc α β)
    (hexact : ∀ j ≤ n, ∑ i ∈ S, A i * (xs i - α) ^ j = (x - α) ^ j) :
    ‖g x - ∑ i ∈ S, A i • g (xs i)‖ ≤
      (1 + ∑ i ∈ S, |A i|) * (C * (β - α) ^ (n + 1) / (n.factorial : ℝ)) := by
  set T := fun y => taylorWithinEval g n (Icc α β) α y
  have hT : ∑ i ∈ S, A i • T (xs i) = T x := by
    simp only [T, taylor_within_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := hexact j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC α ⟨le_rfl, hab⟩)
  set R := C * (β - α) ^ (n + 1) / (n.factorial : ℝ)
  have hR : ∀ y ∈ Icc α β, ‖g y - T y‖ ≤ R := fun y hy => by
    refine (taylor_mean_remainder_bound hab hg hy hC).trans ?_
    have h1 : 0 ≤ y - α := sub_nonneg.mpr hy.1
    have h2 : y - α ≤ β - α := by linarith [hy.2]
    unfold R
    gcongr
  have e : g x - ∑ i ∈ S, A i • g (xs i) =
      (g x - T x) - ∑ i ∈ S, A i • (g (xs i) - T (xs i)) := by
    rw [← hT]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  calc ‖(g x - T x) - ∑ i ∈ S, A i • (g (xs i) - T (xs i))‖
      ≤ ‖g x - T x‖ + ∑ i ∈ S, |A i| * ‖g (xs i) - T (xs i)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ R + ∑ i ∈ S, |A i| * R := by
        gcongr with i hi
        · exact hR x hx
        · exact hR _ (hxs i hi)
    _ = (1 + ∑ i ∈ S, |A i|) * R := by rw [← Finset.sum_mul]; ring

end Selberg.Radial
