module

public import SelbergOrthogonality.Automorphic.Eisenstein.Schwartz
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Asymptotics

namespace Selberg.Automorphic.Eisenstein

lemma locallyIntegrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {S : Set ℝ}
    (h : ∀ i ∈ s, LocallyIntegrableOn (f i) S) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using locallyIntegrableOn_const (0 : ℂ)
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def combine {ι : Type*} (s : Finset ι) (a : ι → ℂ) (P : ι → WeakFEPair ℂ) (k : ℝ) (hk : 0 < k)
    (hPk : ∀ i, (P i).k = k) (hPε : ∀ i, (P i).ε = 1) : WeakFEPair ℂ where
  f x := ∑ i ∈ s, a i * (P i).f x
  g x := ∑ i ∈ s, a i * (P i).g x
  k := k
  ε := 1
  f₀ := ∑ i ∈ s, a i * (P i).f₀
  g₀ := ∑ i ∈ s, a i * (P i).g₀
  hf_int := locallyIntegrableOn_finset_sum s fun i _ => (P i).hf_int.smul (a i)
  hg_int := locallyIntegrableOn_finset_sum s fun i _ => (P i).hg_int.smul (a i)
  hk := hk
  hε := one_ne_zero
  h_feq x hx := by
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (P i).h_feq x hx
    rw [hPε i, hPk i, smul_eq_mul] at this
    rw [this]
    ring
  hf_top r := by
    have h : (fun x => (∑ i ∈ s, a i * (P i).f x) - ∑ i ∈ s, a i * (P i).f₀) =
        fun x => ∑ i ∈ s, a i * ((P i).f x - (P i).f₀) := by
      funext x
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    exact IsBigO.fun_sum fun i _ => ((P i).hf_top r).const_mul_left (a i)
  hg_top r := by
    have h : (fun x => (∑ i ∈ s, a i * (P i).g x) - ∑ i ∈ s, a i * (P i).g₀) =
        fun x => ∑ i ∈ s, a i * ((P i).g x - (P i).g₀) := by
      funext x
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    exact IsBigO.fun_sum fun i _ => ((P i).hg_top r).const_mul_left (a i)

lemma analyticOnNhd_univ {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f univ :=
  fun z _ => hf.analyticAt z

lemma eventually_re_gt (k : ℝ) : ∀ᶠ s : ℂ in 𝓝 ((k + 1 : ℝ) : ℂ), k < s.re := by
  have h : IsOpen {s : ℂ | k < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact h.mem_nhds (by simp)

theorem WeakFEPair.Λ_eq_of_f_eq (P Q : WeakFEPair ℂ) (hk : P.k = Q.k)
    (hf : ∀ x ∈ Ioi (0 : ℝ), P.f x = Q.f x) (hf₀ : P.f₀ = Q.f₀) :
    P.Λ = Q.Λ ∧ P.ε * P.g₀ = Q.ε * Q.g₀ := by
  have hM : ∀ s : ℂ, P.k < s.re → P.Λ s = Q.Λ s := by
    intro s hs
    have h1 := (P.hasMellin hs).2
    have h2 := (Q.hasMellin (hk ▸ hs)).2
    rw [← h1, ← h2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [hf x hx, hf₀]
  have hΛ₀ : ∀ s : ℂ, P.k < s.re → (P.Λ₀ s - Q.Λ₀ s) * (P.k - s) =
      P.ε * P.g₀ - Q.ε * Q.g₀ := by
    intro s hs
    have hne : (P.k : ℂ) - s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [P.Λ₀_eq, Q.Λ₀_eq, hM s hs, hf₀, ← hk]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hD : (fun s => (P.Λ₀ s - Q.Λ₀ s) * (P.k - s) - (P.ε * P.g₀ - Q.ε * Q.g₀)) =
      fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := ((P.k + 1 : ℝ) : ℂ)) ?_ ?_ ?_
    · exact analyticOnNhd_univ (((P.differentiable_Λ₀.sub Q.differentiable_Λ₀).mul
        (differentiable_const _ |>.sub differentiable_id)).sub (differentiable_const _))
    · exact analyticOnNhd_univ (differentiable_const _)
    · filter_upwards [eventually_re_gt P.k] with s hs
      rw [hΛ₀ s hs, sub_self]
  have hc : P.ε * P.g₀ = Q.ε * Q.g₀ := by
    have := congrFun hD (P.k : ℂ)
    simp only [sub_self, mul_zero, zero_sub, neg_eq_zero] at this
    exact sub_eq_zero.1 this
  have hE : P.Λ₀ = Q.Λ₀ := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := ((P.k + 1 : ℝ) : ℂ))
      (analyticOnNhd_univ P.differentiable_Λ₀) (analyticOnNhd_univ Q.differentiable_Λ₀) ?_
    filter_upwards [eventually_re_gt P.k] with s hs
    have h := hΛ₀ s hs
    rw [hc, sub_self] at h
    have hne : (P.k : ℂ) - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      simp at this
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)
  refine ⟨funext fun s => ?_, hc⟩
  have h3 : P.ε / ((P.k : ℂ) - s) * P.g₀ = Q.ε / ((P.k : ℂ) - s) * Q.g₀ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hc]
  unfold WeakFEPair.Λ
  rw [hE, hf₀, ← hk]
  simp only [smul_eq_mul]
  rw [h3]

end Selberg.Automorphic.Eisenstein
