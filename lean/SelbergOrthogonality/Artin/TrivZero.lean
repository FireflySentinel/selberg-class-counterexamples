module

public import SelbergOrthogonality.Reflection
public import SelbergOrthogonality.ZeroCount.HeckeCount
public import SelbergOrthogonality.Artin.MovingSetup

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace Selberg

lemma GlobalEuler.LSeries_ne {a : Coeff} (h : GlobalEuler a) {s : ℂ} (hs : 1 < s.re) :
    LSeries a s ≠ 0 := by
  obtain ⟨θ, C, b, -, -, -, he⟩ := h
  rw [(he s hs).2]
  exact Complex.exp_ne_zero _

lemma Archimedean.reciprocal_eq_zero (A : Archimedean) (s : ℂ) :
    A.reciprocal s = 0 ↔ ∃ j, ∃ n : ℕ, (A.weight j : ℂ) * s + A.shift j = -n := by
  unfold Archimedean.reciprocal
  rw [mul_eq_zero, Finset.prod_eq_zero_iff]
  simp only [Complex.cpow_eq_zero_iff, Complex.ofReal_eq_zero, A.hQ.ne', false_and, false_or,
    Finset.mem_univ, true_and, inv_eq_zero, Complex.Gamma_eq_zero_iff]

theorem Continuation.zero_iff_pole {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (hL : ∀ s : ℂ, 1 < s.re → LSeries a s ≠ 0) {s : ℂ}
    (hs : s.re < 0) :
    g s = 0 ↔ ∃ j, ∃ n : ℕ, (A.weight j : ℂ) * s + A.shift j = -n := by
  have hw : 1 < (1 - conj s).re := by simp; linarith
  have hw0 : 0 < (1 - conj s).re := by linarith
  have hw1 : 1 - conj s ≠ 1 := by simp; intro he; simp [he] at hs
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at hs
  have hv : value m g (1 - conj s) ≠ 0 := by
    rw [value, ← (h.series _ hw).LSeries_eq]
    exact hL _ hw
  have hc : A.root * conj (A.factor (1 - conj s) * value m g (1 - conj s)) ≠ 0 := by
    refine mul_ne_zero (fun h0 => by simpa [h0] using A.hr) ?_
    rw [map_ne_zero_iff _ (starRingEnd ℂ).injective]
    exact mul_ne_zero (A.factor_ne hw0) hv
  have he := h.left_equation hs
  rw [← A.reciprocal_eq_zero]
  constructor
  · intro h0
    have : value m g s = 0 := by simp [value, h0]
    rw [this] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  · intro h0
    rw [h0, mul_zero] at he
    simpa [value, sub_ne_zero.mpr hs1] using he

theorem Continuation.ne_mul {a aM c : Coeff} {A AM : Archimedean} {mM : ℕ} {g gM : ℂ → ℂ}
    (h : Continuation a A 0 g) (hE : GlobalEuler a) (hM : Continuation aM AM mM gM)
    (hME : GlobalEuler aM) (hc : SelbergClass c) {s₀ : ℂ} (hs : s₀.re < 0)
    (hA : ¬ ∃ j, ∃ n : ℕ, (A.weight j : ℂ) * s₀ + A.shift j = -n)
    (hAM : ∃ j, ∃ n : ℕ, (AM.weight j : ℂ) * s₀ + AM.shift j = -n) : a ≠ aM * c := by
  intro e
  obtain ⟨-, -, -, Ac, mc, gc, hcc⟩ := hc
  have key : ∀ s, g s * (s - 1) ^ (mM + mc) = gM s * gc s := by
    suffices (fun s => g s * (s - 1) ^ (mM + mc)) = fun s => gM s * gc s from
      fun s => congrFun this s
    have hf : Differentiable ℂ fun s => g s * (s - 1) ^ (mM + mc) := by
      have := h.entire
      fun_prop
    have hg : Differentiable ℂ fun s => gM s * gc s := hM.entire.mul hcc.entire
    refine funext fun s => (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ)) ?_ (mem_univ s)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    change 1 < z.re at hz
    have hz1 : z - 1 ≠ 0 := by intro h0; rw [sub_eq_zero] at h0; simp [h0] at hz
    have e1 := (h.series z hz).LSeries_eq
    have e2 := (hM.series z hz).LSeries_eq
    have e3 := (hcc.series z hz).LSeries_eq
    have hm := ArithmeticFunction.LSeries_mul' (f := aM) (g := c)
      (hM.series z hz).LSeriesSummable (hcc.series z hz).LSeriesSummable
    rw [← e, e1, e2, e3] at hm
    simp only [pow_zero, div_one] at hm
    rw [hm, pow_add]
    field_simp
  have hM0 : gM s₀ = 0 := (hM.zero_iff_pole (fun s hs => hME.LSeries_ne hs) hs).mpr hAM
  have hs1 : s₀ - 1 ≠ 0 := by intro h0; rw [sub_eq_zero] at h0; norm_num [h0] at hs
  have hg0 : g s₀ = 0 := by
    have := key s₀
    rw [hM0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hs1)
  exact hA ((h.zero_iff_pole (fun s hs => hE.LSeries_ne hs) hs).mp hg0)

namespace Artin

theorem twArch_no_pole {d L : ℕ} (hL : 2 ≤ L) (χ : PrimChar) :
    ¬ ∃ j, ∃ n : ℕ, ((twArch d L χ).weight j : ℂ) * (-1 - (twistE d χ : ℂ)) +
      (twArch d L χ).shift j = -n := by
  rintro ⟨j, n, hj⟩
  have he : twistE d χ < 2 := Nat.mod_lt _ (by norm_num)
  have he' : (twistE d χ : ℝ) ≤ 1 := by exact_mod_cast (by omega : twistE d χ ≤ 1)
  change ((twistArchWeight d j : ℝ) : ℂ) * (-1 - (twistE d χ : ℂ)) +
    ((twistArchShift d L (twistE d χ) j : ℝ) : ℂ) = -n at hj
  have h2 := congrArg Complex.re hj
  simp at h2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold twistArchWeight twistArchShift at h2
  by_cases hj' : j.val < d / 2
  · simp only [hj', ↓reduceIte, ↓reduceDIte, one_mul, twistDiscreteShift] at h2
    have hw : (6 : ℝ) ≤ twistDiscreteWeight d L ⟨j.val, hj'⟩ := by
      unfold twistDiscreteWeight
      exact_mod_cast (by omega)
    linarith
  · simp only [hj', ↓reduceIte, ↓reduceDIte] at h2
    have h3 : (2 : ℝ) * n = 1 := by linarith
    have h4 : 2 * n = 1 := by exact_mod_cast h3
    omega

theorem twist_ne_hecke {d L : ℕ} (hL : 2 ≤ L) {χ : PrimChar} {a : Coeff} {g : ℂ → ℂ}
    (hsel : SelbergClass a) (hc : Continuation a (twArch d L χ) 0 g) {M : ℂ → ℂ} {v : ℂ}
    (hMd : Differentiable ℂ M) (hMg : QuadraticGrowth M)
    (hM1 : ∀ s : ℂ, 1 < s.re → M s = Jf χ.q s * LSeries (twist artinL χ) s)
    (hv : ‖v‖ = 1) (hfe : ∀ s, M s = v * conj (M (1 - conj s))) (c : Coeff)
    (hcs : SelbergClass c) : a ≠ twist artinL χ * c :=
  hc.ne_mul hsel.2.2.1 (hecke_completed hMd hMg hM1 hv hfe).cont (twist_artinL_euler χ).2 hcs
    (s₀ := -1 - (twistE d χ : ℂ))
    (by simp only [sub_re, neg_re, one_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (twistE d χ)])
    (twArch_no_pole hL χ) ⟨(⟨0, by simp⟩ : Fin 1), 1 + twistE d χ, by
      change ((1 : ℝ) : ℂ) * (-1 - (twistE d χ : ℂ)) + ((0 : ℝ) : ℂ) = _
      push_cast; ring⟩

end Artin

end Selberg
