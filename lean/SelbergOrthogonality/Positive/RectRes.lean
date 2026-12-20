module

public import SelbergOrthogonality.NearOne.Contour

@[expose] public section

noncomputable section

open Complex Set Filter
open scoped Topology

namespace Selberg.Positive

theorem mem_border_bot {z w : ℂ} {t : ℝ} (ht : t ∈ uIcc z.re w.re) :
    (t : ℂ) + z.im * I ∈ RectangleBorder z w := by
  refine Or.inl (Or.inl (Or.inl ?_))
  rw [mem_reProdIm]
  simpa using ht

theorem mem_border_left {z w : ℂ} {t : ℝ} (ht : t ∈ uIcc z.im w.im) :
    (z.re : ℂ) + t * I ∈ RectangleBorder z w := by
  refine Or.inl (Or.inl (Or.inr ?_))
  rw [mem_reProdIm]
  simpa using ht

theorem mem_border_top {z w : ℂ} {t : ℝ} (ht : t ∈ uIcc z.re w.re) :
    (t : ℂ) + w.im * I ∈ RectangleBorder z w := by
  refine Or.inl (Or.inr ?_)
  rw [mem_reProdIm]
  simpa using ht

theorem mem_border_right {z w : ℂ} {t : ℝ} (ht : t ∈ uIcc z.im w.im) :
    (w.re : ℂ) + t * I ∈ RectangleBorder z w := by
  refine Or.inr ?_
  rw [mem_reProdIm]
  simpa using ht

theorem hderiv_h {F f : ℂ → ℂ} {c t : ℝ} (h : HasDerivAt F (f (t + c * I)) (t + c * I)) :
    HasDerivAt (fun u : ℝ => F (u + c * I)) (f (t + c * I)) t := by
  have hl : HasDerivAt (fun u : ℝ => (u : ℂ) + c * I) 1 t := by
    simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).add_const (c * I)
  have := h.comp t hl
  rw [mul_one] at this
  exact this

theorem hderiv_v {F f : ℂ → ℂ} {c t : ℝ} (h : HasDerivAt F (f (c + t * I)) (c + t * I)) :
    HasDerivAt (fun u : ℝ => F (c + u * I)) (f (c + t * I) * I) t := by
  have hl : HasDerivAt (fun u : ℝ => (c : ℂ) + u * I) I t := by
    simpa using (((hasDerivAt_id (t : ℂ)).comp_ofReal).mul_const I).const_add (c : ℂ)
  exact h.comp t hl

theorem rect_deriv_zero {F f : ℂ → ℂ} {z w : ℂ}
    (hF : ∀ s ∈ RectangleBorder z w, HasDerivAt F (f s) s)
    (hc : ContinuousOn f (RectangleBorder z w)) : RectangleIntegral f z w = 0 := by
  obtain ⟨i1, i2, i3, i4⟩ := hc.rectangleBorder_integrable
  have e1 : ∫ t in z.re..w.re, f (t + z.im * I) = F (w.re + z.im * I) - F (z.re + z.im * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv_h (hF _ (mem_border_bot ht))) i1
  have e2 : ∫ t in z.re..w.re, f (t + w.im * I) = F (w.re + w.im * I) - F (z.re + w.im * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv_h (hF _ (mem_border_top ht))) i2
  have e3 : I * ∫ t in z.im..w.im, f (w.re + t * I) = F (w.re + w.im * I) - F (w.re + z.im * I) := by
    rw [mul_comm, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv_v (hF _ (mem_border_right ht))) (i3.mul_const I)
  have e4 : I * ∫ t in z.im..w.im, f (z.re + t * I) = F (z.re + w.im * I) - F (z.re + z.im * I) := by
    rw [mul_comm, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv_v (hF _ (mem_border_left ht))) (i4.mul_const I)
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [e1, e2, e3, e4]
  ring

theorem rect_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (RectangleBorder z w))
    (hg : ContinuousOn g (RectangleBorder z w)) :
    RectangleIntegral (fun s => f s + g s) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  obtain ⟨f1, f2, f3, f4⟩ := hf.rectangleBorder_integrable
  obtain ⟨g1, g2, g3, g4⟩ := hg.rectangleBorder_integrable
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [intervalIntegral.integral_add f1 g1, intervalIntegral.integral_add f2 g2,
    intervalIntegral.integral_add f3 g3, intervalIntegral.integral_add f4 g4]
  ring

theorem rect_sub {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (RectangleBorder z w))
    (hg : ContinuousOn g (RectangleBorder z w)) :
    RectangleIntegral (fun s => f s - g s) z w = RectangleIntegral f z w - RectangleIntegral g z w := by
  obtain ⟨f1, f2, f3, f4⟩ := hf.rectangleBorder_integrable
  obtain ⟨g1, g2, g3, g4⟩ := hg.rectangleBorder_integrable
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [intervalIntegral.integral_sub f1 g1, intervalIntegral.integral_sub f2 g2,
    intervalIntegral.integral_sub f3 g3, intervalIntegral.integral_sub f4 g4]
  ring

theorem rect_const_mul (f : ℂ → ℂ) (z w c : ℂ) :
    RectangleIntegral (fun s => c * f s) z w = c * RectangleIntegral f z w := by
  have := RectangleIntegral.const_smul f z w c
  simpa only [smul_eq_mul] using this

theorem rect_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z w : ℂ}
    (hf : ∀ i ∈ S, ContinuousOn (f i) (RectangleBorder z w)) :
    RectangleIntegral (fun s => ∑ i ∈ S, f i s) z w = ∑ i ∈ S, RectangleIntegral (f i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp [RectangleIntegral, HIntegral, VIntegral]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rect_add (hf a (Finset.mem_insert_self _ _)) (continuousOn_finsetSum _ fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem not_mem_border {z w p : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) : p ∉ RectangleBorder z w := by
  rw [rectangle_mem_nhds_iff, uIoo_of_le hzw, uIoo_of_le hzw', mem_reProdIm] at hp
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hp
  intro h
  rcases h with ((h | h) | h) | h <;> rw [mem_reProdIm] at h
  · exact absurd (mem_singleton_iff.mp h.2) b1.ne'
  · exact absurd (mem_singleton_iff.mp h.1) a1.ne'
  · exact absurd (mem_singleton_iff.mp h.2) b2.ne
  · exact absurd (mem_singleton_iff.mp h.1) a2.ne

theorem sub_ne_of_border {z w p s : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hs : s ∈ RectangleBorder z w) : s - p ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  exact not_mem_border hzw hzw' hp (h ▸ hs)

def eL (p L : ℂ) (s : ℂ) : ℂ := exp ((s - p) * L)

theorem eL_hasDerivAt (p L s : ℂ) : HasDerivAt (eL p L) (eL p L s * L) s := by
  have h : HasDerivAt (fun s : ℂ => (s - p) * L) L s := by
    simpa using ((hasDerivAt_id s).sub_const p).mul_const L
  exact h.cexp

theorem eL_differentiable (p L : ℂ) : Differentiable ℂ (eL p L) := fun s =>
  (eL_hasDerivAt p L s).differentiableAt

theorem zpow_sub_hasDerivAt (p : ℂ) (m : ℤ) {s : ℂ} (hs : s - p ≠ 0) :
    HasDerivAt (fun s : ℂ => (s - p) ^ m) (m * (s - p) ^ (m - 1)) s := by
  exact HasDerivAt.comp_sub_const s p (hasDerivAt_zpow m (s - p) (Or.inl hs))

theorem cont_term {z w p : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hp : Rectangle z w ∈ 𝓝 p)
    (L : ℂ) (m : ℤ) :
    ContinuousOn (fun s => eL p L s * (s - p) ^ m) (RectangleBorder z w) := fun s hs =>
  ((eL_differentiable p L s).continuousAt.mul
    (zpow_sub_hasDerivAt p m (sub_ne_of_border hzw hzw' hp hs)).continuousAt).continuousWithinAt

theorem rect_eL_zero {z w p : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (L : ℂ) :
    RectangleIntegral (fun s => eL p L s * (s - p) ^ (-(1 : ℤ))) z w = 2 * (Real.pi : ℂ) * I := by
  have hd : Differentiable ℂ (dslope (eL p L) p) := fun s =>
    ((differentiableOn_dslope (univ_mem : univ ∈ 𝓝 p)).mpr
      (eL_differentiable p L).differentiableOn s (mem_univ s)).differentiableAt (univ_mem)
  have heq : EqOn (fun s => eL p L s * (s - p) ^ (-(1 : ℤ)))
      (fun s => 1 / (s - p) + dslope (eL p L) p s) (RectangleBorder z w) := by
    intro s hs
    have hsp := sub_ne_of_border hzw hzw' hp hs
    have h1 := sub_smul_dslope (eL p L) p s
    have h0 : eL p L p = 1 := by simp [eL]
    rw [smul_eq_mul, h0] at h1
    simp only [zpow_neg, zpow_one]
    field_simp
    linear_combination -h1
  rw [RectangleIntegral_congr heq]
  have hc1 : ContinuousOn (fun s : ℂ => 1 / (s - p)) (RectangleBorder z w) := fun s hs =>
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_of_border hzw hzw' hp hs)).continuousWithinAt
  rw [rect_add hc1 hd.continuous.continuousOn]
  have h2 : RectangleIntegral (dslope (eL p L) p) z w = 0 :=
    HolomorphicOn.vanishesOnRectangle (U := univ) hd.differentiableOn (subset_univ _)
  have h3 := ResidueTheoremInRectangle (c := (1 : ℂ)) hzw hzw' hp
  rw [RectangleIntegral'] at h3
  rw [h2, add_zero]
  have hne : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := by
    simp [I_ne_zero]
  rw [smul_eq_mul, div_mul_eq_mul_div, one_mul, div_eq_one_iff_eq hne] at h3
  exact h3

theorem rect_eL (z w p : ℂ) (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hp : Rectangle z w ∈ 𝓝 p)
    (L : ℂ) (n : ℕ) :
    RectangleIntegral (fun s => eL p L s * (s - p) ^ (-((n : ℤ) + 1))) z w =
      2 * (Real.pi : ℂ) * I * (L ^ n / (n.factorial : ℂ)) := by
  induction n with
  | zero => simpa using rect_eL_zero hzw hzw' hp L
  | succ n ih =>
    have hF : ∀ s ∈ RectangleBorder z w, HasDerivAt (fun s => eL p L s * (s - p) ^ (-((n : ℤ) + 1)))
        (L * (eL p L s * (s - p) ^ (-((n : ℤ) + 1))) -
          ((n : ℂ) + 1) * (eL p L s * (s - p) ^ (-(((n + 1 : ℕ) : ℤ) + 1)))) s := by
      intro s hs
      have hsp := sub_ne_of_border hzw hzw' hp hs
      have h := (eL_hasDerivAt p L s).mul (zpow_sub_hasDerivAt p (-((n : ℤ) + 1)) hsp)
      convert h using 1
      have e : -((n : ℤ) + 1) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      rw [← e]
      push_cast
      ring
    have hA : ContinuousOn (fun s => L * (eL p L s * (s - p) ^ (-((n : ℤ) + 1))))
        (RectangleBorder z w) := continuousOn_const.mul (cont_term hzw hzw' hp L _)
    have hB : ContinuousOn (fun s => ((n : ℂ) + 1) * (eL p L s * (s - p) ^ (-(((n + 1 : ℕ) : ℤ) + 1))))
        (RectangleBorder z w) := continuousOn_const.mul (cont_term hzw hzw' hp L _)
    have hz := rect_deriv_zero hF (hA.sub hB)
    rw [rect_sub hA hB, rect_const_mul, rect_const_mul, ih] at hz
    set J := RectangleIntegral (fun s => eL p L s * (s - p) ^ (-(((n + 1 : ℕ) : ℤ) + 1))) z w
    have hn : ((n : ℂ) + 1) ≠ 0 := by norm_cast
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hJ : J = L * (2 * (Real.pi : ℂ) * I * (L ^ n / (n.factorial : ℂ))) / ((n : ℂ) + 1) := by
      rw [eq_div_iff hn]
      linear_combination -hz
    rw [hJ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp

def tc (g : ℂ → ℂ) (p : ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | (i + 1) => dslope (tc g p i) p

theorem tc_expand (g : ℂ → ℂ) (p : ℂ) (k : ℕ) (s : ℂ) :
    g s = ∑ i ∈ Finset.range k, tc g p i p * (s - p) ^ i + (s - p) ^ k * tc g p k s := by
  induction k with
  | zero => simp [tc]
  | succ k ih =>
    have h1 := sub_smul_dslope (tc g p k) p s
    rw [smul_eq_mul] at h1
    rw [Finset.sum_range_succ, ih]
    change _ = _ + _ + (s - p) ^ (k + 1) * dslope (tc g p k) p s
    rw [pow_succ]
    linear_combination -(s - p) ^ k * h1

theorem tc_differentiableOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {p : ℂ} (hp : p ∈ U) (k : ℕ) : DifferentiableOn ℂ (tc g p k) U := by
  induction k with
  | zero => exact hg
  | succ k ih => exact (differentiableOn_dslope (hU.mem_nhds hp)).mpr ih

theorem rect_taylor_exp {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {z w p : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hRU : Rectangle z w ⊆ U)
    (hp : Rectangle z w ∈ 𝓝 p) (L : ℂ) (k : ℕ) :
    RectangleIntegral (fun s => g s * eL p L s * (s - p) ^ (-(k : ℤ))) z w =
      2 * (Real.pi : ℂ) * I * ∑ i ∈ Finset.range k,
        tc g p i p * (L ^ (k - 1 - i) / ((k - 1 - i).factorial : ℂ)) := by
  have hpU : p ∈ U := hRU (mem_of_mem_nhds hp)
  have hq : DifferentiableOn ℂ (fun s => tc g p k s * eL p L s) U :=
    (tc_differentiableOn hU hg hpU k).mul (eL_differentiable p L).differentiableOn
  have heq : EqOn (fun s => g s * eL p L s * (s - p) ^ (-(k : ℤ)))
      (fun s => (∑ i ∈ Finset.range k, tc g p i p *
        (eL p L s * (s - p) ^ (-(((k - 1 - i : ℕ) : ℤ) + 1)))) + tc g p k s * eL p L s)
      (RectangleBorder z w) := by
    intro s hs
    have hsp := sub_ne_of_border hzw hzw' hp hs
    simp only
    rw [tc_expand g p k s, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have e : (s - p) ^ i * (s - p) ^ (-(k : ℤ)) = (s - p) ^ (-(((k - 1 - i : ℕ) : ℤ) + 1)) := by
        rw [← zpow_natCast, ← zpow_add₀ hsp]
        congr 1
        push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + i ≤ k by omega)]
        ring
      rw [← e]
      ring
    · rw [show (s - p) ^ k * tc g p k s * eL p L s * (s - p) ^ (-(k : ℤ)) =
          tc g p k s * eL p L s * ((s - p) ^ k * (s - p) ^ (-(k : ℤ))) by ring,
        ← zpow_natCast, ← zpow_add₀ hsp]
      simp
  rw [RectangleIntegral_congr heq]
  have hterm : ∀ i ∈ Finset.range k, ContinuousOn (fun s => tc g p i p *
      (eL p L s * (s - p) ^ (-(((k - 1 - i : ℕ) : ℤ) + 1)))) (RectangleBorder z w) :=
    fun i _ => continuousOn_const.mul (cont_term hzw hzw' hp L _)
  have hqc : ContinuousOn (fun s => tc g p k s * eL p L s) (RectangleBorder z w) :=
    hq.continuousOn.mono ((rectangleBorder_subset_rectangle z w).trans hRU)
  rw [rect_add (continuousOn_finsetSum _ hterm) hqc, rect_sum _ hterm]
  have h0 : RectangleIntegral (fun s => tc g p k s * eL p L s) z w = 0 :=
    HolomorphicOn.vanishesOnRectangle hq hRU
  rw [h0, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rect_const_mul, rect_eL z w p hzw hzw' hp L]
  ring

end Selberg.Positive
