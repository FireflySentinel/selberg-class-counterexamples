module

public import SelbergOrthogonality.Automorphic.Mult.Pair
public import SelbergOrthogonality.Automorphic.NonVanish.Coeff

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace Selberg.Automorphic

def RealContinuation (S T : ParameterSystem) (N : ℕ) (y : ℝ) (e : ℕ) : Prop :=
  ∃ L h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧ (∀ᶠ s in 𝓝[≠] (1 : ℂ), L s = ((s - 1) ^ e)⁻¹ * h s) ∧
    (∀ x : ℝ, y ≤ x → x ≠ 1 → AnalyticAt ℂ L x) ∧
    ∀ᶠ s : ℝ in 𝓝[>] 1, HasProd (fun p : primesFrom N => rankinFactor S T p s) (L s)

theorem nv_analyticAt_conj {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f (conj x)) :
    AnalyticAt ℂ (fun s => conj (f (conj s))) x := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have ht : Tendsto (fun s : ℂ => conj s) (𝓝 x) (𝓝 (conj x)) := Complex.continuous_conj.tendsto x
  filter_upwards [ht.eventually hf] with z hz
  exact (differentiableAt_conj_conj_iff (f := f) (x := z)).mpr hz

theorem nv_analyticAt_dslope {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (dslope f c) c := by
  have hU : {z | AnalyticAt ℂ f z} ∈ 𝓝 c := (isOpen_analyticAt ℂ f).mem_nhds hf
  exact ((Complex.differentiableOn_dslope hU).mpr fun z hz =>
    hz.differentiableAt.differentiableWithinAt).analyticAt hU

theorem nv_tendsto_ofReal_one : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs h
    have : s = 1 := by exact_mod_cast Set.mem_singleton_iff.mp h
    exact (ne_of_gt hs) this

theorem nv_tendsto_conj_one : Tendsto (fun s : ℂ => conj s) (𝓝[≠] (1 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Complex.continuous_conj.tendsto (1 : ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs h
    exact hs (by simpa using congrArg conj h)

theorem nv_rankinFactor_add (S T : ParameterSystem) (p : ℕ) (s : ℂ) :
    rankinFactor (fun q => S q + T q) (fun q => S q + T q) p s =
      rankinFactor S S p s * rankinFactor T T p s * rankinFactor S T p s *
        rankinFactor T S p s := by
  unfold rankinFactor
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.prod_map_mul]
  ring

theorem nv_rankinFactor_swap (S T : ParameterSystem) (p : ℕ) (x : ℝ) :
    rankinFactor T S p x = conj (rankinFactor S T p x) := by
  unfold rankinFactor
  rw [Multiset.prod_map_prod_map (T p) (S p), map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
  simp only [Function.comp_apply, map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ => ?_)
  simp only [map_inv₀, map_sub, map_one, map_mul, Complex.conj_conj,
    conj_natCast_cpow, map_neg, Complex.conj_ofReal]
  ring

theorem nv_main {S T : ParameterSystem} {N₀ d : ℕ} (hd : 1 ≤ d)
    (hS : ∀ p, p.Prime → N₀ ≤ p → ∀ α ∈ S p, ‖α‖ ^ 2 ≤ p)
    (hT : ∀ p, p.Prime → N₀ ≤ p → ∀ α ∈ T p, ‖α‖ ^ 2 ≤ p)
    (hcard : ∀ p, p.Prime → N₀ ≤ p → 1 ≤ Multiset.card (S p) + Multiset.card (T p) ∧
      Multiset.card (S p) + Multiset.card (T p) ≤ d)
    (hSc : ∀ p, p.Prime → N₀ ≤ p → ‖(S p).prod‖ = 1)
    (hTc : ∀ p, p.Prime → N₀ ≤ p → ‖(T p).prod‖ = 1)
    (hSS : RealContinuation S S N₀ (d : ℝ)⁻¹ 1) (hTT : RealContinuation T T N₀ (d : ℝ)⁻¹ 1)
    (hST : RealContinuation S T N₀ (d : ℝ)⁻¹ 0) :
    PoleData S T N₀ 0 := by
  obtain ⟨L₁, h₁, h₁a, h₁e, h₁r, h₁p⟩ := hSS
  obtain ⟨L₂, h₂, h₂a, h₂e, h₂r, h₂p⟩ := hTT
  obtain ⟨L₃, h₃, h₃a, h₃e, h₃r, h₃p⟩ := hST
  have h₃e' : ∀ᶠ s in 𝓝[≠] (1 : ℂ), L₃ s = h₃ s := h₃e.mono fun s hs => by simpa using hs
  refine ⟨h₃, h₃a, ?_, ?_⟩
  swap
  · filter_upwards [h₃p, nv_tendsto_ofReal_one.eventually h₃e'] with s hs hrs
    simpa [hrs] using hs
  intro h0
  set g₃ : ℂ → ℂ := dslope h₃ 1 with hg₃def
  have hg₃a : AnalyticAt ℂ g₃ 1 := nv_analyticAt_dslope h₃a
  have hg₃ : ∀ s, h₃ s = (s - 1) * g₃ s := by
    intro s
    have := sub_smul_dslope h₃ 1 s
    rw [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  set L₄ : ℂ → ℂ := fun s => conj (L₃ (conj s)) with hL₄
  set g₄ : ℂ → ℂ := fun s => conj (g₃ (conj s)) with hg₄def
  have hg₄a : AnalyticAt ℂ g₄ 1 := nv_analyticAt_conj (by simpa using hg₃a)
  set H : ℂ → ℂ := fun s => h₁ s * h₂ s * g₃ s * g₄ s with hH
  have hHa : AnalyticAt ℂ H 1 := ((h₁a.mul h₂a).mul hg₃a).mul hg₄a
  set D : ℂ → ℂ := fun s => if s = 1 then H 1 else L₁ s * L₂ s * L₃ s * L₄ s with hDdef
  have hconjev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), L₃ (conj s) = h₃ (conj s) :=
    nv_tendsto_conj_one.eventually h₃e'
  have hP : ∀ᶠ s in 𝓝[≠] (1 : ℂ), D s = H s := by
    filter_upwards [h₁e, h₂e, h₃e', hconjev, self_mem_nhdsWithin] with s e1 e2 e3 e4 hs
    have hs' : s ≠ 1 := hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs'
    simp only [hDdef, hs', ↓reduceIte, hH, hL₄, hg₄def]
    rw [e1, e2, e3, e4, hg₃ s, hg₃ (conj s), map_mul, map_sub, Complex.conj_conj, map_one]
    field_simp
  have hD1 : D =ᶠ[𝓝 1] H := by
    rw [eventually_nhdsWithin_iff] at hP
    filter_upwards [hP] with s hs
    by_cases h : s = 1
    · subst h
      simp [hDdef]
    · exact hs h
  have hDan : ∀ x : ℝ, (d : ℝ)⁻¹ ≤ x → AnalyticAt ℂ D x := by
    intro x hx
    by_cases hx1 : x = 1
    · rw [hx1, Complex.ofReal_one]
      exact hHa.congr hD1.symm
    · have hx1' : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
      have hne : ∀ᶠ s in 𝓝 (x : ℂ), s ≠ 1 := isOpen_ne.mem_nhds hx1'
      have hL4 : AnalyticAt ℂ L₄ x :=
        nv_analyticAt_conj (by rw [Complex.conj_ofReal]; exact h₃r x hx hx1)
      refine ((((h₁r x hx hx1).mul (h₂r x hx hx1)).mul (h₃r x hx hx1)).mul hL4).congr ?_
      filter_upwards [hne] with s hs
      simp [hDdef, hs]
  have h₄p : ∀ᶠ s : ℝ in 𝓝[>] 1,
      HasProd (fun p : primesFrom N₀ => rankinFactor T S p s) (L₄ s) := by
    filter_upwards [h₃p] with s hs
    have h := hs.map (starRingEnd ℂ) Complex.continuous_conj
    simp only [hL₄, Complex.conj_ofReal]
    convert h using 1
    funext p
    exact nv_rankinFactor_swap S T p s
  set P : ParameterSystem := fun q => S q + T q with hPdef
  have hPp : ∀ᶠ s : ℝ in 𝓝[>] 1,
      HasProd (fun p : primesFrom N₀ => rankinFactor P P p s) (D s) := by
    filter_upwards [h₁p, h₂p, h₃p, h₄p, self_mem_nhdsWithin] with s e1 e2 e3 e4 hs
    have hs1 : (s : ℂ) ≠ 1 := by
      intro h
      have : s = 1 := by exact_mod_cast h
      exact (ne_of_gt hs) this
    have hD : D s = L₁ s * L₂ s * L₃ s * L₄ s := by simp [hDdef, hs1]
    rw [hD]
    convert ((e1.mul e2).mul e3).mul e4 using 1
    funext p
    exact nv_rankinFactor_add S T p s
  obtain ⟨u, hu1, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hPp
  have hbP : ∀ p, p.Prime → N₀ ≤ p → ∀ α ∈ P p, ‖α‖ ^ 2 ≤ p := by
    intro p hp hN α hα
    rcases Multiset.mem_add.mp hα with h | h
    · exact hS p hp hN α h
    · exact hT p hp hN α h
  have heu : ∀ x : ℝ, 1 < x → x < u →
      LSeriesSummable (fun n => (nvCoeff P N₀ n : ℂ)) x ∧
        D x = exp (LSeries (fun n => (nvCoeff P N₀ n : ℂ)) x) :=
    fun x h1 h2 => nv_euler P N₀ hbP h1 (hu ⟨h1, h2⟩)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum := nv_landau (v := nvCoeff P N₀) (nvCoeff_nonneg P N₀) (y := (d : ℝ)⁻¹) (a := 1)
    (b := u) (inv_le_one_of_one_le₀ hd') hu1 (fun x hx _ => hDan x hx)
    (fun x h1 h2 => (heu x h1 h2).1) (fun x h1 h2 => (heu x h1 h2).2)
  refine nv_not_summable P N₀ d hd (fun p hp hN => ?_) (fun p hp hN => ?_) hsum
  · simpa [hPdef, Multiset.card_add] using hcard p hp hN
  · simp [hPdef, Multiset.prod_add, hSc p hp hN, hTc p hp hN]

end Selberg.Automorphic
