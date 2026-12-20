module

public import SelbergOrthogonality.Automorphic.NonVanish.Main
public import SelbergOrthogonality.Automorphic.Arch.JPSSDefs

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace Selberg.Automorphic

theorem rc_of_glue {S T : ParameterSystem} {N : ℕ} {y : ℝ} {e : ℕ} (hy1 : y ≤ 1)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hD : ∀ t : ℝ, y ≤ t → (t : ℂ) ∈ D)
    {I A Q : ℝ → ℂ → ℂ} {R : ℝ → ℂ}
    (hI : ∀ t : ℝ, y ≤ t → DifferentiableOn ℂ (I t) (D \ {1}))
    (hres : ∀ t : ℝ, y ≤ t → Tendsto (fun s => (s - 1) * I t s) (𝓝[≠] 1) (𝓝 (R t)))
    (he : e = 1 ∨ e = 0 ∧ R 1 = 0)
    (hA : ∀ t : ℝ, y ≤ t → AnalyticOnNhd ℂ (A t) D)
    (hAt : ∀ t : ℝ, y ≤ t → A t t ≠ 0)
    (hQ : ∀ t : ℝ, y ≤ t → AnalyticOnNhd ℂ (Q t) D)
    (hunf : ∀ t : ℝ, y ≤ t → ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧ I t s * Q t s = A t s * L') :
    RealContinuation S T N y e := by
  classical
  have h1H : (1 : ℂ) ∈ D := by simpa using hD 1 hy1
  have hIat : ∀ t : ℝ, y ≤ t → ∀ z ∈ D, z ≠ 1 → DifferentiableAt ℂ (I t) z := fun t ht z hz hz1 =>
    (hI t ht).differentiableAt ((hDo.sdiff isClosed_singleton).mem_nhds ⟨hz, hz1⟩)
  set G : ℝ → ℂ → ℂ := fun t => Function.update (fun s => (s - 1) * I t s * Q t s) 1
    (R t * Q t 1) with hG
  have hGne : ∀ t s, s ≠ 1 → G t s = (s - 1) * I t s * Q t s := fun t s hs => by
    simp [hG, Function.update_of_ne hs]
  have hGa : ∀ t, y ≤ t → AnalyticOnNhd ℂ (G t) D := by
    intro t ht s hs
    by_cases hs1 : s = 1
    · subst hs1
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
      · have h0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ D := nhdsWithin_le_nhds (hDo.mem_nhds h1H)
        filter_upwards [h0, self_mem_nhdsWithin] with z hzH hz1
        have hev : G t =ᶠ[𝓝 z] fun s => (s - 1) * I t s * Q t s := by
          filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
          exact hGne t w hw
        exact ((((differentiableAt_id.sub (differentiableAt_const _)).mul
          (hIat t ht z hzH hz1))).mul (hQ t ht z hzH).differentiableAt).congr_of_eventuallyEq hev
      · rw [hG, continuousAt_update_same]
        exact (hres t ht).mul ((hQ t ht 1 h1H).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · have hev : G t =ᶠ[𝓝 s] fun s => (s - 1) * I t s * Q t s := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
        exact hGne t w hw
      have hIa : AnalyticAt ℂ (I t) s := (hI t ht).analyticAt
        ((hDo.sdiff isClosed_singleton).mem_nhds ⟨hs, hs1⟩)
      exact (((analyticAt_id.sub analyticAt_const).mul hIa).mul (hQ t ht s hs)).congr hev.symm
  have hident : ∀ t t', y ≤ t → y ≤ t' → ∀ s ∈ D, G t s * A t' s = G t' s * A t s := by
    intro t t' ht ht' s hs
    have hE : AnalyticOnNhd ℂ (fun s => G t s * A t' s - G t' s * A t s) D := fun z hz =>
      ((hGa t ht z hz).mul (hA t' ht' z hz)).sub ((hGa t' ht' z hz).mul (hA t ht z hz))
    have hfr : ∃ᶠ z in 𝓝[≠] (1 : ℂ), G t z * A t' z - G t' z * A t z = 0 := by
      refine nv_tendsto_ofReal_one.frequently (Eventually.frequently ?_)
      filter_upwards [hunf t ht, hunf t' ht', self_mem_nhdsWithin] with s ⟨L₁, hL₁, h₁⟩
        ⟨L₂, hL₂, h₂⟩ hs
      have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hs)
      rw [hL₂.unique hL₁] at h₂
      rw [hGne t _ hs1, hGne t' _ hs1]
      linear_combination ((s : ℂ) - 1) * A t' s * h₁ - ((s : ℂ) - 1) * A t s * h₂
    have := hE.eqOn_zero_of_preconnected_of_frequently_eq_zero hDc h1H hfr hs
    simpa [sub_eq_zero] using this
  set τ : ℂ → ℝ := fun s => if h : ∃ t : ℝ, y ≤ t ∧ A t s ≠ 0 then h.choose else y with hτ
  set L : ℂ → ℂ := fun s => G (τ s) s / ((s - 1) * A (τ s) s) with hL
  have hloc : ∀ t, y ≤ t → ∀ s ∈ D, A t s ≠ 0 → L s = G t s / ((s - 1) * A t s) := by
    intro t ht s hs hAs
    have h : ∃ t : ℝ, y ≤ t ∧ A t s ≠ 0 := ⟨t, ht, hAs⟩
    obtain ⟨ht', hA'⟩ := h.choose_spec
    simp only [hL, hτ, h, ↓reduceDIte]
    have hid := hident h.choose t ht' ht s hs
    by_cases hs1 : s = 1
    · simp [hs1]
    · have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
      rw [div_eq_div_iff (mul_ne_zero hs1' hA') (mul_ne_zero hs1' hAs)]
      linear_combination (s - 1) * hid
  have hnear : ∀ t, y ≤ t → ∀ᶠ s in 𝓝 (t : ℂ), L s = G t s / ((s - 1) * A t s) := by
    intro t ht
    filter_upwards [hDo.mem_nhds (hD t ht),
      (hA t ht t (hD t ht)).continuousAt.eventually_ne (hAt t ht)] with s hs hAs
    exact hloc t ht s hs hAs
  have hA1 : A 1 1 ≠ 0 := by simpa using hAt 1 hy1
  have hA1a : AnalyticAt ℂ (A 1) 1 := hA 1 hy1 1 h1H
  have hG1a : AnalyticAt ℂ (G 1) 1 := hGa 1 hy1 1 h1H
  have hnear1 : ∀ᶠ s in 𝓝 (1 : ℂ), L s = G 1 s / ((s - 1) * A 1 s) := by
    simpa using hnear 1 hy1
  refine ⟨L, fun s => (if e = 1 then G 1 s else dslope (G 1) 1 s) / A 1 s, ?_, ?_, ?_, ?_⟩
  · rcases he with he | ⟨he, -⟩
    · simp only [he, ↓reduceIte]
      exact hG1a.div hA1a hA1
    · simp only [he, zero_ne_one, ↓reduceIte]
      exact (nv_analyticAt_dslope hG1a).div hA1a hA1
  · filter_upwards [nhdsWithin_le_nhds hnear1, self_mem_nhdsWithin] with s hs hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    rw [hs]
    rcases he with he | ⟨he, hR⟩
    · simp only [he, ↓reduceIte, pow_one]
      field_simp
    · have hG11 : G 1 1 = 0 := by simp [hG, hR]
      simp only [he, zero_ne_one, ↓reduceIte, pow_zero, inv_one, one_mul,
        dslope_of_ne _ hs1, slope_def_field, hG11, sub_zero]
      field_simp
  · intro x hx hx1
    have hx1' : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
    refine ((hGa x hx x (hD x hx)).div ((analyticAt_id.sub analyticAt_const).mul
      (hA x hx x (hD x hx))) (mul_ne_zero (sub_ne_zero.2 hx1') (hAt x hx))).congr ?_
    filter_upwards [hnear x hx] with s hs
    exact hs.symm
  · have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, L s = G 1 s / ((s - 1) * A 1 s) ∧ A 1 s ≠ 0 :=
      (nv_tendsto_ofReal_one.mono_right nhdsWithin_le_nhds).eventually
        (hnear1.and (hA1a.continuousAt.eventually_ne hA1))
    filter_upwards [hunf 1 hy1, hev, self_mem_nhdsWithin] with s ⟨L', hL', hIs⟩ ⟨hLs, hAs⟩ hs
    have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hs)
    have hs1' : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hs1
    rw [hLs, hGne 1 _ hs1, mul_assoc, hIs]
    have : ((s : ℂ) - 1) * (A 1 s * L') / (((s : ℂ) - 1) * A 1 s) = L' := by
      field_simp
    rw [this]
    exact hL'

end Selberg.Automorphic
