module

public import SelbergOrthogonality.Automorphic.RS.ArchPkg
public import SelbergOrthogonality.Automorphic.RS.JArchPkg
public import SelbergOrthogonality.Automorphic.NonVanish.Wire
public import SelbergOrthogonality.Automorphic.RS.JpssDiag

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ComplexConjugate ENNReal

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.JPSS
open Selberg.Automorphic.Measure

variable {m r : ℕ}

theorem rc_jpss_at (hm : 1 ≤ m) {y : ℝ} (hy1 : y ≤ 1) (hy : 0 < y)
    {V W : Submodule ℂ (AdelicGL (m + (r + 1)) → ℂ)}
    {V' W' : Submodule ℂ (AdelicGL m → ℂ)}
    {φ₁ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ} {τ : ℝ}
    {N : ℕ} {β : ℕ → Fin (m + (r + 1)) → ℂ} {γ : ℕ → Fin m → ℂ}
    (hK : KirHyp V W φ₁ τ) (hVW' : IsAutomorphicRep V' W') (hφ'V : φ' ∈ V') (hc' : IsCuspForm φ')
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ₁ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (hne : ∃ g : GL (Fin (m + (r + 1))) ℝ, whit φ₁ (g, 1) ≠ 0)
    (hne' : ∃ g : GL (Fin m) ℝ, whit φ' (g, 1) ≠ 0)
    {S T : ParameterSystem}
    (hSN : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hTN : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p))
    (hβb : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 ≤ p)
    (hγb : ∀ p ∈ primesFrom N, ∀ i, ‖γ p i‖ ^ 2 ≤ p)
    (hβS : ∀ σ : ℝ, 1 < σ → Summable fun t : Fin (m + (r + 1)) → ℕ =>
      ‖eulerCoef (jcoef 0 N β β) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖)
    (hγS : ∀ σ : ℝ, 1 < σ → Summable fun t : Fin m → ℕ =>
      ‖eulerCoef (jcoef 0 N γ γ) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖) :
    RealContinuation S T N y 0 := by
  classical
  have hφ' : WhitOK φ' := (hVW'.1 φ' hφ'V).whitOK
  let D := {s : ℂ | 0 < s.re}
  have hex : ∀ t : ℝ, y ≤ t → ∃ I A : ℂ → ℂ, Differentiable ℂ I ∧ AnalyticOnNhd ℂ A D ∧
      A t ≠ 0 ∧ ∀ σ : ℝ, 1 < σ → ∃ L', HasProd (fun p : primesFrom N => rankinFactor S T p σ) L' ∧
        I σ = A σ * L' := by
    intro t ht
    obtain ⟨G, hG, hGA, hGt⟩ := jArchPkg hm hK hVW' hφ'V hne hne' t (hy.trans_le ht)
    obtain ⟨Φ, hΦ, J, M, hM, hCls, hEΦ, hMW⟩ := exists_surg (hK.whitOK hG) hφ'
      (trSpan_good hK.rep hK.mem hK.cent hE G hG).2
    let K := ((iwC (haarB m) : ℝ) : ℂ) * (jcst (m := m) N J : ℂ) * M
    have hK0 : K ≠ 0 := mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by exact_mod_cast iwC_ne_zero (haarB m)))
      (Complex.ofReal_ne_zero.mpr (jcst_pos _ _).ne')) hM
    obtain ⟨hI, hu⟩ := j_global hm ((hK.cusp_words hG).fspan hΦ) hVW' hφ'V hc'
    refine ⟨jpssInt m (r + 1) Φ φ', fun s => K * jarch m (r + 1) G φ' s, hI,
      fun s hs => analyticAt_const.mul (hGA s hs), mul_ne_zero hK0 hGt, fun σ hσ => ?_⟩
    have hw : ∀ s : ℂ, Arch.iwInt m
        (fun z => whit Φ (JPSS.iota m (r + 1) (z, 1)) * conj (whit φ' (z, 1)))
          (s - ((r + 1 : ℕ) : ℂ) / 2) = M * jarch m (r + 1) G φ' s := iwInt_iota_eq hMW
    have hA : DifferentiableOn ℂ (fun s => Arch.iwInt m
        (fun z => whit Φ (JPSS.iota m (r + 1) (z, 1)) * conj (whit φ' (z, 1)))
          (s - ((r + 1 : ℕ) : ℂ) / 2)) {s : ℂ | 1 < s.re} := by
      simp_rw [hw]
      exact fun s hs => ((hGA s ((show (0 : ℝ) < s.re from zero_lt_one.trans (show (1 : ℝ) < s.re from hs)))).differentiableAt.const_mul M).differentiableWithinAt
    obtain ⟨L', hL', he⟩ := jpss_identity hCls hφ' hEΦ hE' hSN hTN hβb hγb
      (fun σ hσ => hsum_tuple (hβS σ hσ) (hγS σ hσ)) hI hu hA σ hσ
    refine ⟨L', hL', ?_⟩
    rw [he, hw]
    simp only [K, mul_assoc]
  choose! I A hI hA hAt hfac using hex
  refine rc_of_glue (D := D) (I := I) (A := A) (Q := fun _ _ => 1) (R := fun _ => 0) hy1
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
    (fun t ht => hy.trans_le ht) (fun t ht => (hI t ht).differentiableOn)
    (fun t ht => ?_) (Or.inr ⟨rfl, rfl⟩) hA hAt (fun _ _ _ _ => analyticAt_const) ?_
  · have hc : ContinuousAt (fun s : ℂ => (s - 1) * I t s) 1 :=
      (continuousAt_id.sub continuousAt_const).mul (hI t ht 1).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · intro t ht
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simpa only [mul_one] using hfac t ht σ hσ

theorem diag_rankOne {N : ℕ} (γ : ℕ → Fin 1 → ℂ)
    (hn : ∀ p ∈ primesFrom N, ‖γ p 0‖ = 1) :
    ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ γ γ v μ‖ₑ ≠ ⊤ := by
  intro σ hσ
  let S : ParameterSystem := fun p => univ.val.map (γ p)
  have hfac : ∀ p ∈ primesFrom N, rankinFactor S S p σ = (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ := by
    intro p hp
    have e : S p = {γ p 0} := univ_map_fin_one _
    rw [rankinFactor_single e e, Complex.mul_conj', hn p hp]
    simp
  have hp' : 1 < (σ : ℂ).re := by simpa using hσ
  have hP := hasProd_primesFrom_of (f := fun p : ℕ => (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹)
    (riemannZeta_eulerProduct_hasProd hp')
    (fun p hp => inv_ne_zero (one_sub_ne_zero_of_norm_lt (by
      simpa using norm_mul_cpow_lt hp (c := 1) (by simp) (w := σ) (by simpa using zero_lt_one.trans hσ)))) N
  let e : {v // v ∉ placesBelow N} ≃ primesFrom N := primesFromEquiv N
  have hV := (e.hasProd_iff (f := fun p : primesFrom N => (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹)).mpr hP
  let normE : ℂ →* ℝ≥0∞ :=
    { toFun := fun z => ‖z‖ₑ
      map_one' := enorm_one
      map_mul' := enorm_mul }
  have hVn := hV.map normE (show Continuous fun z : ℂ => ‖z‖ₑ from continuous_enorm)
  have hsum : (fun v : {v // v ∉ placesBelow N} => ∑' μ, ‖fRS σ γ γ v μ‖ₑ) =
      fun v => ‖(1 - ((pr v.1 : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ₑ := by
    funext v
    have hp : pr v.1 ∈ primesFrom N := ⟨Fact.out, not_lt.mp fun h => v.2 (mem_placesBelow.mpr h)⟩
    have hβ : ∀ i : Fin 1, ‖γ (pr v.1) i‖ ^ 2 * (pr v.1 : ℝ) ^ (-σ) < 1 := by
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [hn _ hp, one_pow, one_mul]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.1.one_lt) (by linarith)
    rw [tsum_enorm_fRS_diag S σ γ v.1 rfl hβ, hfac _ hp]
  rw [hsum, show (fun v : {v // v ∉ placesBelow N} => ‖(1 - ((pr v.1 : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ₑ) =
    (fun v : {v // v ∉ placesBelow N} => normE ((1 - (((e v : primesFrom N) : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹)) from rfl]
  have hVn' : HasProd (fun v : {v // v ∉ placesBelow N} => normE
    ((1 - (((e v : primesFrom N) : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹)) _ := hVn
  rw [hVn'.tprod_eq]
  exact enorm_ne_top

theorem cuspWitness (m : ℕ) (hm : 1 ≤ m) {T : ParameterSystem} (hT : T ∈ CuspSet m) :
    ∃ (V W : Submodule ℂ (AdelicGL m → ℂ)) (γ : ℕ → Fin m → ℂ) (φ' : AdelicGL m → ℂ),
      IsAutomorphicRep V W ∧ IsCuspForm φ' ∧ φ' ∈ V ∧ (∃ g : GL (Fin m) ℝ, whit φ' (g, 1) ≠ 0) ∧
      (∀ᶠ p in atTop, p.Prime → ExactAt φ' p (γ p) ∧ T p = univ.val.map (γ p)) ∧
      ∀ᶠ N in atTop, ∀ σ : ℝ, 1 < σ → Summable fun t : Fin m → ℕ =>
        ‖eulerCoef (jcoef 0 N γ γ) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ := by
  classical
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    obtain ⟨V, W, hVW, hc, hγ, hnorm⟩ := cuspSet_exact hT
    let γ : ℕ → Fin 1 → ℂ := fun p => if h : ∃ b : Fin 1 → ℂ, SatakeAt V W p b ∧ T p = univ.val.map b then h.choose else 0
    have hγ' : ∀ᶠ p in atTop, p.Prime → SatakeAt V W p (γ p) ∧ T p = univ.val.map (γ p) := by
      filter_upwards [hγ] with p hp hpr
      have h := hp hpr
      simp only [γ, h, ↓reduceDIte]
      exact h.choose_spec
    obtain ⟨φ, hφV, hφ0, hE⟩ := exists_exact_eigen_of hcFinite_one le_rfl hVW hc
      (hγ'.mono fun p hp hpr => (hp hpr).1)
    obtain ⟨g, hg⟩ := exists_whit_ne (by omega) (hVW.1 φ hφV).whitOK (hc φ hφV)
      (hVW.1 φ hφV).toSmoothAuto.realSmooth hφ0
    let φ' := rightFinite g.2 φ
    have hφ'V := hVW.2.1.1 φ hφV g.2
    refine ⟨V, W, γ, φ', hVW, hc _ hφ'V, hφ'V, ⟨g.1, ?_⟩, ?_, ?_⟩
    · rw [show φ' = rightFinite g.2 φ from rfl, whit_rightFinite, one_mul]
      exact hg
    · filter_upwards [eventually_exactAt_rightFinite hE g.2, hγ'] with p hp hp' hpr
      exact ⟨hp hpr, (hp' hpr).2⟩
    · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hnorm.and hγ')
      filter_upwards [eventually_ge_atTop N₀] with N hN
      apply diagSum 1 N γ
      apply diag_rankOne γ
      intro p hp
      obtain ⟨h1, h2⟩ := hN₀ p (hN.trans hp.2)
      have h1 := h1 hp.1
      obtain ⟨-, h2⟩ := h2 hp.1
      rw [h2, univ_map_fin_one, Multiset.prod_singleton] at h1
      exact h1
  · obtain ⟨V, W, γ, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hγ, hN⟩ := exists_unfoldClass hm2 hT
    obtain ⟨φ', hφ'V, -, hne, hτ', hE'⟩ := exists_one_ne hVW (by omega) hc hφV hφ0 hτ hU.exact
    refine ⟨V, W, γ, φ', hVW, hc _ hφ'V, hφ'V, hne, ?_, ?_⟩
    · filter_upwards [hE', hγ] with p hp hp' hpr
      exact ⟨hp hpr, (hp' hpr).2⟩
    · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hU.exact
      filter_upwards [eventually_ge_atTop N₀] with N hN
      obtain ⟨ρ, rfl⟩ : ∃ ρ, m = ρ + 2 := ⟨m - 2, by omega⟩
      have hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (γ (pr v)) := fun v hv =>
        hN₀ (pr v) (hN.trans hv) Fact.out
      exact diagSum (ρ + 2) N γ (hd_of_ne hVW (by omega) hc hφV hφ0 hτ hE
        (finSBS_nonneg ∅ fun _ => 0) (fun v _ => finSBS_good _ (Finset.notMem_empty v))
        (finMass_finSBS_ne_zero _ _))

theorem rc_jpss_cusp (hm : 1 ≤ m) {y : ℝ} (hy1 : y ≤ 1) (hy : 0 < y)
    {S T : ParameterSystem} (hS : S ∈ CuspSet (m + (r + 1))) (hT : T ∈ CuspSet m) :
    ∀ᶠ N in atTop, RealContinuation S T N y 0 := by
  obtain ⟨V, W, β, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hβ, hN⟩ := exists_unfoldClass (by omega) hS
  obtain ⟨V', W', γ, φ', hVW', hc', hφ'V, hne', hE', hγSum⟩ := cuspWitness m hm hT
  obtain ⟨c, ψ, hza, h0a, hτa, hEa⟩ := exists_zEig_good hVW (by omega) hφV hφ0 hτ hU.exact
  obtain ⟨ψc, hψcV, hstc, ⟨y₁, hy₁⟩, hτc, hEc⟩ := exists_one_ne hVW (by omega) hc hza.1 h0a hτa hEa
  have hzc : ψc ∈ Arch.KirLie.zEig V c := hstc _ (Arch.KirLie.zEig_stable (by omega) hVW c) hza
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hEc.and (hβ.and hE'))
  filter_upwards [eventually_ge_atTop N₁, cuspSet_bound' hS, cuspSet_bound' hT, hγSum] with N hNp hbS hbT hγS
  have hEN : ∀ v : Place, N ≤ pr v → ExactAt ψc (pr v) (β (pr v)) := fun v hv =>
    (hN₁ (pr v) (hNp.trans hv)).1 Fact.out
  have hEN' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)) := fun v hv =>
    ((hN₁ (pr v) (hNp.trans hv)).2.2 Fact.out).1
  have hSN : ∀ p ∈ primesFrom N, S p = univ.val.map (β p) := fun p hp => ((hN₁ p (hNp.trans hp.2)).2.1 hp.1).2
  have hTN : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p) := fun p hp => ((hN₁ p (hNp.trans hp.2)).2.2 hp.1).2
  have hK : KirHyp V W ψc τ := ⟨hVW, by omega, hc, hψcV, hτc, c, hzc⟩
  have hne : ∃ g : GL (Fin (m + (r + 1))) ℝ, whit ψc (g, 1) ≠ 0 := ⟨y₁, hy₁⟩
  have hφ₁0 : ψc ≠ 0 := by
    intro h0
    rw [h0, whit_zero] at hy₁
    exact hy₁ rfl
  have hβS : ∀ σ : ℝ, 1 < σ → Summable fun t : Fin (m + (r + 1)) → ℕ =>
      ‖eulerCoef (jcoef 0 N β β) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ :=
    diagSum _ N β (hd_of_ne (r := m + r) hVW (by omega) hc hψcV hφ₁0 hτc hEN
      (finSBS_nonneg ∅ fun _ => 0) (fun v _ => finSBS_good _ (Finset.notMem_empty v))
      (finMass_finSBS_ne_zero _ _))
  exact rc_jpss_at hm hy1 hy hK hVW' hφ'V hc' hEN hEN' hne hne' hSN hTN
    (fun p hp i => (hbS p hp.1 hp.2).1 _ (by rw [hSN p hp]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩))
    (fun p hp i => (hbT p hp.1 hp.2).1 _ (by rw [hTN p hp]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)) hβS hγS

theorem jpssPkg_of_arch
    (n n' : ℕ) (y : ℝ) (hm : 2 ≤ n') (hlt : n' < n) (hy : 0 < y) :
    JpssPkg n n' y := by
  intro S hS T hT
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = n' + (r + 1) := ⟨n - n' - 1, by omega⟩
  filter_upwards [rc_jpss_cusp (by omega : 1 ≤ n') (min_le_right y 1)
    (lt_min hy one_pos) hS hT] with N hN
  obtain ⟨L, h, ha, he, hr, hp⟩ := hN
  exact ⟨L, h, ha, he, fun x hx => hr x ((min_le_left _ _).trans hx), hp⟩

theorem gl1Pkg_of_arch
    (n : ℕ) (y : ℝ) (hn : 2 ≤ n) (hy : 0 < y) : GL1Pkg n y := by
  intro S hS T hT
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 1 + (r + 1) := ⟨n - 2, by omega⟩
  filter_upwards [rc_jpss_cusp le_rfl (min_le_right y 1)
    (lt_min hy one_pos) hS hT] with N hN
  obtain ⟨L, h, ha, he, hr, hp⟩ := hN
  exact ⟨L, h, ha, he, fun x hx => hr x ((min_le_left _ _).trans hx), hp⟩

theorem _root_.Selberg.rankinSelbergInput : RankinSelbergInput :=
  rankinSelbergInput_of_packages (fun m _ hy => archPkg m hy) jpssPkg_of_arch gl1Pkg_of_arch

end Selberg.Automorphic.RS
