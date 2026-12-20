module

public import SelbergOrthogonality.Artin.EisTheta
public import Theorems.Bridge.CyclotomicZeta

@[expose] public section

noncomputable section
open NumberField Module Complex Filter Set
open scoped Topology

namespace Selberg.Artin

theorem critical_twist_of_zeta_product {ι : Type} [Fintype ι] (c : ι → PrimChar)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {b : ℕ} (hb : 0 < b) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E {s : ℂ | 0 < s.re}) (hEn : ∀ s, E s ≠ 0)
    (he : ∀ s : ℂ, 1 < s.re →
      entireZeta L s ^ b * E s =
        (s - 1) ^ (b - finrank ℚ L) *
          (entireZeta K s * ∏ i, LSeries (twist artinL (c i)) s) ^ finrank ℚ L)
    (i : ι) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hf : ∀ s : ℂ, 1 < s.re → F s = Jf (c i).q s * LSeries (twist artinL (c i)) s)
    {s : ℂ} (hs : 0 < s.re) (hz : F s = 0) : s.re = 1 / 2 := by
  classical
  choose H hHd hH1 hHg hHfe using fun j : ι => artin_completion (c j)
  let G : ι → ℂ → ℂ := fun j => if j = i then F else H j
  have hGd (j : ι) : Differentiable ℂ (G j) := by
    by_cases hj : j = i
    · simp only [G, ite_eq_left hj]; exact hF
    · simp only [G, ite_eq_right hj]; exact hHd j
  have hG1 (j : ι) (z : ℂ) (h : 1 < z.re) :
      G j z = Jf (c j).q z * LSeries (twist artinL (c j)) z := by
    by_cases hj : j = i
    · subst j
      simpa only [G, ite_eq_left rfl] using hf z h
    · simpa only [G, ite_eq_right hj] using hH1 j z h
  let U : Set ℂ := {z | 0 < z.re}
  let A (j : ι) (z : ℂ) : ℂ := G j z / Jf (c j).q z
  have hAd (j : ι) : DifferentiableOn ℂ (A j) U := by
    intro z hz
    have hJ := Jf_diff (c j).pos.ne' (show 0 < z.re from hz)
    exact ((hGd j z).div hJ.1 hJ.2).differentiableWithinAt
  have hA1 (j : ι) (z : ℂ) (h : 1 < z.re) : A j z = LSeries (twist artinL (c j)) z := by
    change G j z / Jf (c j).q z = _
    rw [hG1 j z h, mul_comm, mul_div_cancel_right₀ _ (Jf_diff (c j).pos.ne' (lt_trans zero_lt_one h)).2]
  let lhs (z : ℂ) := entireZeta L z ^ b * E z
  let rhs (z : ℂ) := (z - 1) ^ (b - finrank ℚ L) * (entireZeta K z * ∏ j, A j z) ^ finrank ℚ L
  have hleft : DifferentiableOn ℂ lhs U :=
    ((differentiable_entireZeta L).differentiableOn.pow b).mul hE
  have hprod : DifferentiableOn ℂ (fun z => ∏ j, A j z) U :=
    DifferentiableOn.fun_finsetProd (u := Finset.univ) fun j _ => hAd j
  have hright : DifferentiableOn ℂ rhs U :=
    ((differentiable_id.sub_const 1).differentiableOn.pow _).mul
      (((differentiable_entireZeta K).differentiableOn.mul hprod).pow _)
  have heq (z : ℂ) (h : 1 < z.re) : lhs z = rhs z := by
    dsimp only [lhs, rhs]
    rw [he z h]
    simp only [hA1 _ z h]
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  have heqU : EqOn lhs rhs U :=
    (hleft.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hright.analyticOnNhd hU) hUc (show (2 : ℂ) ∈ U by norm_num [U])
      (hnear.mono heq)
  have hAi : A i s = 0 := by simp [A, G, hz]
  have hP : (∏ j, A j s) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hAi
  have hn : finrank ℚ L ≠ 0 := (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have hRs : rhs s = 0 := by simp [rhs, hP, zero_pow hn]
  have hLs : entireZeta L s ^ b * E s = 0 := (heqU hs).trans hRs
  have hzeta : entireZeta L s = 0 := (pow_eq_zero_iff hb.ne').mp ((mul_eq_zero.mp hLs).resolve_right (hEn s))
  exact Theorems.Bridge.re_eq_half_of_entireZeta_eq_zero L hs hzeta

end Selberg.Artin
