module

public import SelbergOrthogonality.Automorphic.RS.K0Core
public import SelbergOrthogonality.Automorphic.RS.KirD3e
public import SelbergOrthogonality.Automorphic.RS.GL1Pole
public import SelbergOrthogonality.Automorphic.RS.C1Exact
public import SelbergOrthogonality.Automorphic.Input
public import SelbergOrthogonality.Automorphic.Cusp.LeviMain

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.Cusp

section Glue

theorem rankinFactor_congr {S T S' T' : ParameterSystem} {p : ℕ} (hS : S p = S' p)
    (hT : T p = T' p) (s : ℂ) : rankinFactor S T p s = rankinFactor S' T' p s := by
  unfold rankinFactor
  rw [hS, hT]

theorem logPole_congr {S T S' T' : ParameterSystem} {N K : ℕ}
    (hS : ∀ p ∈ primesFrom N, S p = S' p) (hT : ∀ p ∈ primesFrom N, T p = T' p)
    (h : LogPole S T N K) : LogPole S' T' N K := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, hC.mono fun s ⟨L, hL, h0, hb⟩ => ⟨L, ?_, h0, hb⟩⟩
  have e : (fun p : primesFrom N => rankinFactor S' T' p s) =
      fun p : primesFrom N => rankinFactor S T p s :=
    funext fun p => (rankinFactor_congr (hS p p.2) (hT p p.2) _).symm
  rw [e]
  exact hL

theorem eventually_logPole_congr {S T S' T' : ParameterSystem} {K : ℕ} (hS : AgreeAlmostAll S S')
    (hT : AgreeAlmostAll T T') (h : ∀ᶠ N in atTop, LogPole S T N K) :
    ∀ᶠ N in atTop, LogPole S' T' N K := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hS.and hT)
  filter_upwards [h, eventually_ge_atTop N₁] with N hN h1
  exact logPole_congr (fun p hp => (hN₁ p (h1.trans hp.2)).1 hp.1)
    (fun p hp => (hN₁ p (h1.trans hp.2)).2 hp.1) hN

theorem logPole_swap {S T : ParameterSystem} {N K : ℕ} (h : LogPole S T N K) : LogPole T S N K := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, hC.mono fun s ⟨L, hL, h0, hb⟩ => ⟨conj L, ?_, by simpa using h0, by
    rwa [Complex.norm_conj]⟩⟩
  have e : (fun p : primesFrom N => rankinFactor T S p s) =
      fun p : primesFrom N => conj (rankinFactor S T p s) :=
    funext fun p => nv_rankinFactor_swap S T p s
  rw [e]
  exact hL.map (starRingEnd ℂ) Complex.continuous_conj

theorem cuspSet_card {n : ℕ} {σ : ParameterSystem} (hσ : σ ∈ CuspSet n) :
    ∀ᶠ p in atTop, p.Prime → Multiset.card (σ p) = n := by
  obtain ⟨-, ⟨V, W, -, -, s, hs⟩, -⟩ := hσ
  filter_upwards [hs] with p hp hpr
  obtain ⟨β, -, hβ⟩ := hp hpr
  rw [hβ, Multiset.card_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]

theorem not_agree_of_ne {n n' : ℕ} {σ σ' : ParameterSystem} (hσ : σ ∈ CuspSet n)
    (hσ' : σ' ∈ CuspSet n') (hne : n ≠ n') : ¬ AgreeAlmostAll σ σ' := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((cuspSet_card hσ).and ((cuspSet_card hσ').and h))
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨h1, h2, h3⟩ := hN p hNp
  exact hne ((h1 hp).symm.trans ((congrArg Multiset.card (h3 hp)).trans (h2 hp)))

theorem shift_or_twist {σ σ' : ParameterSystem} (hne : ¬ AgreeAlmostAll σ σ') :
    (∀ t : ℝ, ¬ AgreeAlmostAll σ fun p => (σ' p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I)))) ∨
      ∃ u : ℝ, u ≠ 0 ∧ AgreeAlmostAll σ' (shiftSystem σ (u * Complex.I)) := by
  by_cases h : ∃ t : ℝ,
      AgreeAlmostAll σ fun p => (σ' p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I)))
  · right
    obtain ⟨t, ht⟩ := h
    refine ⟨-t, fun h0 => hne ?_, ?_⟩
    · have h0' : t = 0 := neg_eq_zero.mp h0
      subst h0'
      filter_upwards [ht] with p hp hpr
      rw [hp hpr]
      simp
    · filter_upwards [ht] with p hp hpr
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
      rw [shiftSystem, hp hpr, Multiset.map_map]
      have e : ((fun α => α * (p : ℂ) ^ (-(((-t : ℝ) : ℂ) * Complex.I))) ∘
          fun α => α * (p : ℂ) ^ (-((t : ℂ) * Complex.I))) = id := by
        funext α
        show α * (p : ℂ) ^ (-((t : ℂ) * Complex.I)) * (p : ℂ) ^ (-(((-t : ℝ) : ℂ) * Complex.I)) = α
        rw [mul_assoc, ← Complex.cpow_add _ _ hp0,
          show -((t : ℂ) * Complex.I) + -(((-t : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
          Complex.cpow_zero, mul_one]
      rw [e, Multiset.map_id]
  · exact Or.inl (not_exists.mp h)

theorem cuspSet_bound_one {S : ParameterSystem} (hS : S ∈ CuspSet 1) :
    ∀ᶠ N in atTop, ∀ p, p.Prime → N ≤ p →
      (∀ α ∈ S p, ‖α‖ ^ 2 ≤ p) ∧ ‖(S p).prod‖ = 1 ∧ Multiset.card (S p) = 1 := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((cuspSet_card hS).and hS.2.2)
  filter_upwards [eventually_ge_atTop N₁] with N hN p hp hNp
  have hc := (hN₁ p (hN.trans hNp)).1 hp
  have hn := (hN₁ p (hN.trans hNp)).2 hp
  refine ⟨fun α hα => ?_, hn, hc⟩
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
  rw [ha, Multiset.mem_singleton] at hα
  rw [ha, Multiset.prod_singleton] at hn
  rw [hα, hn, one_pow]
  exact_mod_cast hp.one_lt.le

theorem cuspSet_bound' {n : ℕ} {S : ParameterSystem} (hS : S ∈ CuspSet n) :
    ∀ᶠ N in atTop, ∀ p, p.Prime → N ≤ p →
      (∀ α ∈ S p, ‖α‖ ^ 2 ≤ p) ∧ ‖(S p).prod‖ = 1 ∧ Multiset.card (S p) = n := by
  rcases n with _ | _ | m
  · exact absurd hS.1 (by norm_num)
  · exact cuspSet_bound_one hS
  · exact cuspSet_bound (m := m) hS

theorem logPole_of_rc {S T : ParameterSystem} {n n' : ℕ} (hn : 1 ≤ n)
    (hbS : ∀ᶠ N in atTop, ∀ p, p.Prime → N ≤ p →
      (∀ α ∈ S p, ‖α‖ ^ 2 ≤ p) ∧ ‖(S p).prod‖ = 1 ∧ Multiset.card (S p) = n)
    (hbT : ∀ᶠ N in atTop, ∀ p, p.Prime → N ≤ p →
      (∀ α ∈ T p, ‖α‖ ^ 2 ≤ p) ∧ ‖(T p).prod‖ = 1 ∧ Multiset.card (T p) = n')
    (hSS : ∀ᶠ N in atTop, RealContinuation S S N ((n + n' : ℕ) : ℝ)⁻¹ 1)
    (hTT : ∀ᶠ N in atTop, RealContinuation T T N ((n + n' : ℕ) : ℝ)⁻¹ 1)
    (hST : ∀ᶠ N in atTop, RealContinuation S T N ((n + n' : ℕ) : ℝ)⁻¹ 0) :
    ∀ᶠ N in atTop, LogPole S T N 0 := by
  filter_upwards [hbS, hbT, hSS, hTT, hST] with N h1 h2 h3 h4 h5
  have hc : ∀ p, p.Prime → N ≤ p → 1 ≤ Multiset.card (S p) + Multiset.card (T p) ∧
      Multiset.card (S p) + Multiset.card (T p) ≤ n + n' := fun p hp hNp => by
    rw [(h1 p hp hNp).2.2, (h2 p hp hNp).2.2]
    exact ⟨by omega, le_rfl⟩
  obtain ⟨h, hA, h0, hP⟩ := nv_main (d := n + n') (by omega) (fun p hp hNp => (h1 p hp hNp).1)
    (fun p hp hNp => (h2 p hp hNp).1) hc (fun p hp hNp => (h1 p hp hNp).2.1)
    (fun p hp hNp => (h2 p hp hNp).2.1) h3 h4 h5
  exact logPole_of_analytic hA h0 hP

theorem logPole_of_poleData {S T : ParameterSystem} {N K : ℕ} (h : PoleData S T N K) :
    LogPole S T N K := by
  obtain ⟨h, hA, h0, hP⟩ := h
  exact logPole_of_analytic hA h0 hP

end Glue

section Same

variable {m : ℕ}

theorem logPole_diag {σ σ' : ParameterSystem} (hσ : σ ∈ CuspSet (m + 2))
    (h : AgreeAlmostAll σ σ') : ∀ᶠ N in atTop, LogPole σ σ' N 1 := by
  obtain ⟨V, W, β, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hβ, -⟩ := exists_unfoldClass (by omega) hσ
  have hS : AgreeAlmostAll (fun p => Finset.univ.val.map (β p)) σ := by
    filter_upwards [hβ] with p hp hpr
    exact (hp hpr).2.symm
  have hS' : AgreeAlmostAll (fun p => Finset.univ.val.map (β p)) σ' := by
    filter_upwards [hS, h] with p h1 h2 hpr
    exact (h1 hpr).trans (h2 hpr)
  exact eventually_logPole_congr hS hS'
    (c1_logPole_exact (r := m + 1) hVW (by omega) hc hφV hφ0 hU hτ)

theorem logPole_off (hK0 : K0Core m) (hD3 : D3e m) (hAP : ArchPkg m ((2 * (m + 2) : ℕ) : ℝ)⁻¹)
    {σ σ' : ParameterSystem} (hσ : σ ∈ CuspSet (m + 2)) (hσ' : σ' ∈ CuspSet (m + 2))
    (hne : ¬ AgreeAlmostAll σ σ') : ∀ᶠ N in atTop, LogPole σ σ' N 0 := by
  rcases shift_or_twist hne with htw | ⟨u, hu, hag⟩
  · filter_upwards [nv_cusp hK0 hD3 hAP hσ hσ' htw] with N hN
    exact logPole_of_poleData hN
  · have h0 : ∀ᶠ N in atTop, LogPole σ (shiftSystem σ (u * Complex.I)) N 0 := by
      filter_upwards [nv_shift hK0 hD3 hAP hσ] with N hN
      exact logPole_of_poleData (hN u hu)
    exact eventually_logPole_congr (Eventually.of_forall fun _ _ => rfl)
      (hag.mono fun _ h hp => (h hp).symm) h0

open Classical in
theorem clause4_same (hK0 : K0Core m) (hD3 : D3e m)
    (hAP : ArchPkg m ((2 * (m + 2) : ℕ) : ℝ)⁻¹) {σ σ' : ParameterSystem}
    (hσ : σ ∈ CuspSet (m + 2)) (hσ' : σ' ∈ CuspSet (m + 2)) :
    ∀ᶠ N in atTop, LogPole σ σ' N (if AgreeAlmostAll σ σ' then 1 else 0) := by
  by_cases h : AgreeAlmostAll σ σ'
  · simp only [h, ↓reduceIte]
    exact logPole_diag hσ h
  · simp only [h, ↓reduceIte]
    exact logPole_off hK0 hD3 hAP hσ hσ' h

end Same

section Pkg

def JpssPkg (n n' : ℕ) (y : ℝ) : Prop :=
  ∀ S ∈ CuspSet n, ∀ T ∈ CuspSet n', ∀ᶠ N in atTop, RealContinuation S T N y 0

def GL1Pkg (n : ℕ) (y : ℝ) : Prop :=
  ∀ S ∈ CuspSet n, ∀ T ∈ CuspSet 1, ∀ᶠ N in atTop, RealContinuation S T N y 0

theorem one_diag_data {S : ParameterSystem} (hS : S ∈ CuspSet 1) (y : ℝ) :
    ∀ᶠ N in atTop, PoleData S S N 1 ∧ RealContinuation S S N y 1 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cuspSet_bound_one hS)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hfac : ∀ p ∈ primesFrom N, ∀ s : ℂ,
      rankinFactor S S p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro p hp s
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp ((hN₀ N hN p hp.1 hp.2).2.2)
    have hnorm : ‖a‖ = 1 := by
      simpa [ha] using (hN₀ N hN p hp.1 hp.2).2.1
    rw [rankinFactor_single ha ha, Complex.mul_conj', hnorm]
    simp
  let E : ℂ → ℂ := fun s => ∏ p ∈ (Finset.range N).subtype Nat.Prime,
    (1 - ((p : ℕ) : ℂ) ^ (-s))
  have hEa : ∀ z : ℂ, AnalyticAt ℂ E z := by
    intro z
    refine Finset.analyticAt_fun_prod _ fun p hp => ?_
    exact analyticAt_const.sub (analyticAt_const.cpow analyticAt_id.neg
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using p.2.pos))))
  have hE1 : E 1 ≠ 0 := by
    simpa [E] using eFac_ne_zero N (fun _ => 1) (fun _ => by simp) (w := 1) (by simp)
  let G : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hGa : AnalyticAt ℂ G 1 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z ≠ 1 := hz
      refine ((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul
        (differentiableAt_riemannZeta hne)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [G, Function.update_of_ne hw]
    · simpa [G, continuousAt_update_same] using riemannZeta_residue_one
  let h : ℂ → ℂ := fun z => G z * E z
  let L : ℂ → ℂ := fun z => riemannZeta z * E z
  have hh : AnalyticAt ℂ h 1 := hGa.mul (hEa 1)
  have hh1 : h 1 ≠ 0 := by simpa [h, G] using hE1
  have hre : ∀ z : ℂ, z ≠ 1 → L z = ((z - 1) ^ (1 : ℕ))⁻¹ * h z := by
    intro z hz
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    simp [L, h, G, Function.update_of_ne hz, ← mul_assoc, hsub]
  have hprod : ∀ᶠ s : ℝ in 𝓝[>] 1, HasProd (fun p : primesFrom N => rankinFactor S S p s) (L s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < ((s : ℂ)).re := by simpa using hs
    have e : (fun p : primesFrom N => rankinFactor S S p s) =
        fun p : primesFrom N => (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ)))⁻¹ :=
      funext fun p => hfac p p.2 s
    rw [e]
    simpa [L, E] using hasProd_primesFrom_of (f := fun p : ℕ => (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹)
      (riemannZeta_eulerProduct_hasProd hs')
      (fun p hp => inv_ne_zero (one_sub_ne_zero_of_norm_lt (by
        simpa using norm_mul_cpow_lt hp (c := 1) (by simp) (w := s)
          (by simpa using zero_lt_one.trans (show (1 : ℝ) < s from hs))))) N
  refine ⟨⟨h, hh, hh1, ?_⟩, ⟨L, h, hh, ?_, ?_, hprod⟩⟩
  · filter_upwards [hprod, self_mem_nhdsWithin] with s hs h1
    have h1' : (s : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt (show (1 : ℝ) < s from h1))
    rwa [← hre s h1']
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hre z hz
  · intro x _ hx
    exact (analyticOn_riemannZeta (x : ℂ) (by
      have hx' : (x : ℂ) ≠ 1 := by exact_mod_cast hx
      exact hx')).mul (hEa x)

end Pkg

section Input

variable (hK0 : ∀ m, K0Core m) (hD3 : ∀ m, D3e m) (hAP : ∀ m (y : ℝ), 0 < y → ArchPkg m y)
  (hJ : ∀ n n' (y : ℝ), 2 ≤ n' → n' < n → 0 < y → JpssPkg n n' y)
  (hG1 : ∀ n (y : ℝ), 2 ≤ n → 0 < y → GL1Pkg n y)

include hK0 hD3 hAP in
theorem rc_self' {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {S : ParameterSystem}
    (hS : S ∈ CuspSet n) : ∀ᶠ N in atTop, RealContinuation S S N y 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact rc_self (hK0 m) (hD3 m) (hAP m y hy0) hy1 hS

include hK0 hD3 hAP hJ hG1 in
theorem logPole_gt {n n' : ℕ} (hlt : n' < n) {σ σ' : ParameterSystem} (hσ : σ ∈ CuspSet n)
    (hσ' : σ' ∈ CuspSet n') : ∀ᶠ N in atTop, LogPole σ σ' N 0 := by
  have hn' : 1 ≤ n' := hσ'.1
  have hy : (0 : ℝ) < ((n + n' : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (show 0 < n + n' by omega))
  have hy1 : ((n + n' : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  have hSS := rc_self' hK0 hD3 hAP (by omega) hy hy1 hσ
  rcases Nat.lt_or_ge n' 2 with h2 | h2
  · have h1 : n' = 1 := by omega
    subst h1
    exact logPole_of_rc (by omega) (cuspSet_bound' hσ) (cuspSet_bound' hσ') hSS
      ((one_diag_data hσ' _).mono fun _ h => h.2) (hG1 n _ (by omega) hy σ hσ σ' hσ')
  · exact logPole_of_rc (by omega) (cuspSet_bound' hσ) (cuspSet_bound' hσ') hSS
      (rc_self' hK0 hD3 hAP h2 hy hy1 hσ') (hJ n n' _ h2 hlt hy σ hσ σ' hσ')

open Classical in
include hK0 hD3 hAP hJ hG1 in
theorem clause4 {n n' : ℕ} {σ σ' : ParameterSystem} (hσ : σ ∈ CuspSet n)
    (hσ' : σ' ∈ CuspSet n') :
    ∀ᶠ N in atTop, LogPole σ σ' N (if AgreeAlmostAll σ σ' then 1 else 0) := by
  by_cases hnn : n = n'
  · subst hnn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have h1 : n = 1 := by have := hσ.1; omega
      subst h1
      exact gl1_logPole hσ hσ'
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact clause4_same (hK0 m) (hD3 m) (hAP m _ (inv_pos.mpr (by positivity))) hσ hσ'
  · have hna := not_agree_of_ne hσ hσ' hnn
    simp only [hna, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hnn with hlt | hlt
    · exact (logPole_gt hK0 hD3 hAP hJ hG1 hlt hσ' hσ).mono fun _ h => logPole_swap h
    · exact logPole_gt hK0 hD3 hAP hJ hG1 hlt hσ hσ'

include hK0 hD3 hAP hJ hG1 in
theorem rankinSelbergInput_of : RankinSelbergInput := by
  refine ⟨CuspSet, fun S hS => nearly_cusp hS, fun n σ hσ => hσ.2.2,
    fun n σ hσ t => cuspSet_shift hσ t, ?_⟩
  intro n n' σ hσ σ' hσ'
  exact clause4 hK0 hD3 hAP hJ hG1 hσ hσ'

end Input

theorem rankinSelbergInput_of_packages
    (hAP : ∀ m (y : ℝ), 0 < y → ArchPkg m y)
    (hJ : ∀ n n' (y : ℝ), 2 ≤ n' → n' < n → 0 < y → JpssPkg n n' y)
    (hG1 : ∀ n (y : ℝ), 2 ≤ n → 0 < y → GL1Pkg n y) : RankinSelbergInput :=
  rankinSelbergInput_of k0Core d3e hAP hJ hG1

end Selberg.Automorphic.RS
