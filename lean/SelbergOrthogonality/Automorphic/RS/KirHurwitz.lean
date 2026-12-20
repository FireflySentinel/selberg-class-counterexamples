module

public import SelbergOrthogonality.Automorphic.RS.HunfPair
public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp
public import SelbergOrthogonality.Automorphic.NonVanish.Hurwitz
public import SelbergOrthogonality.Automorphic.RS.PairCls

@[expose] public section

noncomputable section

open Complex Filter Topology Set Finset Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal Selberg.Automorphic.Reduce
open Selberg.Automorphic.Eisenstein (Euc FinSB finPart finMass)
open Selberg.Automorphic.JPSS (PosQ SPos smallS mem_smallS)
open Selberg.Automorphic.Arch (iwInt)
open scoped SchwartzMap ComplexOrder ENNReal

namespace Selberg.Automorphic.RS

variable {r : ℕ}

theorem rc_kirHurwitz (hr : 1 ≤ r) {V W : Submodule ℂ (AdelicGL (r + 1) → ℂ)}
    (hVW : IsAutomorphicRep V W) {φ : AdelicGL (r + 1) → ℂ} (hφV : φ ∈ V) (hφ : WhitOK φ)
    (hc : IsCuspForm φ) {τ τ' : ℝ} (hτ : UnitCentral τ φ)
    (hA1 : Admissible (rsMeasure (r + 1)) fun g => φ g * starRingEnd ℂ (φ g))
    {S T : ParameterSystem} {N : ℕ} {β γ : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p))
    (hdβ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (hdγ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ γ γ v μ‖ₑ ≠ ⊤)
    {y : ℝ} (hy1 : y ≤ 1) {e : ℕ} {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hD : ∀ t : ℝ, y ≤ t → (t : ℂ) ∈ D) (hD0 : ∀ s ∈ D, 0 < s.re)
    (hD1 : ∀ s ∈ D, s + ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ) = 1 → s = 1)
    {ι : Type*} {F : ℝ → Filter ι} [∀ t, (F t).NeBot]
    {φ' : ℝ → ι → AdelicGL (r + 1) → ℂ} {Φ : ℝ → ι → 𝓢(Euc (r + 1), ℂ)}
    {Φf : ℝ → ι → FinSB (r + 1)} {CS C c : ℝ → ι → ℂ} {A : ℝ → ι → ℂ → ℂ} {P H : ℝ → ℂ → ℂ}
    (hφ' : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, IsSmoothAuto (φ' t i) ∧ WhitOK (φ' t i) ∧
      IsCuspForm (φ' t i) ∧ UnitCentral τ' (φ' t i) ∧
      Admissible (rsMeasure (r + 1)) (fun g => φ' t i g * starRingEnd ℂ (φ' t i g)) ∧
      ∀ v : Place, N ≤ pr v → ExactAt (φ' t i) (pr v) (γ (pr v)))
    (hΦ : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, (∀ x, 0 ≤ Φ t i x) ∧ (∀ x, 0 ≤ (Φf t i).Φ x) ∧
      ∀ v : Place, N ≤ pr v → GoodPhi (Φf t i) v)
    (hBS : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ σ : ℝ, 1 < σ →
      ∑' a : SPos (r + 1) N, boxT φ (φ' t i) (Φ t i) (Φf t i) σ a.1 =
        CS t i * iwInt (r + 1) (fun x => psiW φ (φ' t i) (Φ t i) (Φf t i) (x, 1)) σ)
    (hArch : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ σ : ℝ, 1 < σ →
      iwInt (r + 1) (fun x => psiW φ (φ' t i) (Φ t i) (Φf t i) (x, 1)) σ = C t i * A t i σ)
    (hK : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, CS t i * C t i ≠ 0)
    (he : e = 1 ∨ e = 0 ∧ (τ ≠ τ' ∨ ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t,
      ∫ g, φ g * starRingEnd ℂ (φ' t i g) ∂rsMeasure (r + 1) = 0))
    (hP : ∀ t : ℝ, y ≤ t → AnalyticOnNhd ℂ (P t) D)
    (hPt : ∀ t : ℝ, y ≤ t → analyticOrderAt (P t) t ≠ ⊤)
    (hPA : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, AnalyticOnNhd ℂ (fun s => P t s * A t i s) D)
    (hlim : ∀ t : ℝ, y ≤ t → ∃ U ∈ 𝓝 (t : ℂ),
      TendstoUniformlyOn (fun i s => c t i * (P t s * A t i s)) (H t) (F t) U)
    (hH : ∀ t : ℝ, y ≤ t → analyticOrderAt (H t) t ≤ analyticOrderAt (P t) t) :
    RealContinuation S T N y e := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ, Δ = ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ) := ⟨_, rfl⟩
  rw [← hΔ] at hD1
  have hΔre : Δ.re = 0 := by
    rw [hΔ]
    simp [Complex.div_re]
  have hn : 2 ≤ r + 1 := by omega
  set I' : ℝ → ι → ℂ → ℂ := fun t i s =>
    rsInt (rsMeasure (r + 1)) (fun g => φ g * starRingEnd ℂ (φ' t i g)) (Φ t i) (Φf t i) (s + Δ) *
      (CS t i * C t i)⁻¹ with hI'
  set R' : ℝ → ι → ℂ := fun t i => if Δ = 0 then
    (∫ v, Φ t i v) * finMass (Φf t i) 1 / ((r + 1 : ℕ) : ℂ) *
      (∫ g, φ g * starRingEnd ℂ (φ' t i g) ∂rsMeasure (r + 1)) * (CS t i * C t i)⁻¹ else 0 with hR'
  have hI : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, DifferentiableOn ℂ (I' t i) (D \ {1}) := by
    intro t ht
    filter_upwards [hφ' t ht] with i hi
    intro s hs
    have h0 : s + Δ ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, hΔre, add_zero, Complex.zero_re] at h'
      exact (hD0 s hs.1).ne' h'
    have h1 : s + Δ ≠ 1 := fun h => hs.2 (hD1 s hs.1 h)
    have hd := (rs_global hVW hn hφV hc hi.1 (Φ t i) (Φf t i)).2.1 (s + Δ) h0 h1
    have hc' : DifferentiableAt ℂ (fun z : ℂ => z + Δ) s := differentiableAt_id.add_const Δ
    exact ((hd.comp s hc').mul_const (CS t i * C t i)⁻¹).differentiableWithinAt
  have hres : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t,
      Tendsto (fun s => (s - 1) * I' t i s) (𝓝[≠] 1) (𝓝 (R' t i)) := by
    intro t ht
    filter_upwards [hφ' t ht] with i hi
    have hg := rs_global hVW hn hφV hc hi.1 (Φ t i) (Φf t i)
    by_cases hΔ0 : Δ = 0
    · have h := hg.2.2.mul_const (CS t i * C t i)⁻¹
      simp only [hR', hΔ0, ite_true]
      refine h.congr fun s => ?_
      simp only [hI', hΔ0, add_zero]
      ring
    · have h1 : (1 : ℂ) + Δ ≠ 1 := fun h => hΔ0 (by simpa using h)
      have h0 : (1 : ℂ) + Δ ≠ 0 := by
        intro h
        have h' := congrArg Complex.re h
        simp [hΔre] at h'
      have hd := hg.2.1 (1 + Δ) h0 h1
      have hcomp : ContinuousAt (fun s : ℂ => rsInt (rsMeasure (r + 1))
          (fun g => φ g * starRingEnd ℂ (φ' t i g)) (Φ t i) (Φf t i) (s + Δ)) 1 :=
        ContinuousAt.comp (g := rsInt (rsMeasure (r + 1))
          (fun g => φ g * starRingEnd ℂ (φ' t i g)) (Φ t i) (Φf t i)) (f := fun s : ℂ => s + Δ)
          hd.continuousAt (continuousAt_id.add continuousAt_const)
      have hc' : ContinuousAt (fun s : ℂ => (s - 1) * I' t i s) 1 :=
        (continuousAt_id.sub continuousAt_const).mul (hcomp.mul continuousAt_const)
      have h := hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
      simp only [hR', hΔ0, ite_false]
      simpa using h
  have he' : e = 1 ∨ e = 0 ∧ ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, R' t i = 0 := by
    rcases he with h | ⟨h0, hne | h⟩
    · exact Or.inl h
    · have hΔ0 : Δ ≠ 0 := by
        rw [hΔ]
        exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)) I_ne_zero)
          (Nat.cast_ne_zero.mpr (by omega))
      exact Or.inr ⟨h0, fun t ht => Eventually.of_forall fun i => by simp [hR', hΔ0]⟩
    · refine Or.inr ⟨h0, fun t ht => ?_⟩
      filter_upwards [h t ht] with i hi
      simp [hR', hi]
  have hunf : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧
        I' t i s * (fun _ : ℂ => (1 : ℂ)) s = A t i s * L' := by
    intro t ht
    filter_upwards [hφ' t ht, hΦ t ht, hBS t ht, hArch t ht, hK t ht] with i hi hΦi hBi hAi hKi
    obtain ⟨-, hw, hcu, hτi, hAd, hEi⟩ := hi
    filter_upwards [hunf_pair hΦi.1 hΦi.2.1 hφ hw hc hcu hτ hτi hA1 hAd hE hEi hΦi.2.2 hS hT
      hdβ hdγ hBi hAi hKi] with s ⟨L', hL', hEq⟩
    refine ⟨L', hL', ?_⟩
    rw [← hΔ] at hEq
    simpa [hI'] using hEq
  exact rc_of_hurwitz (φ := F) (I := I') (A := A)
    (Q := fun _ _ _ => 1) (R := R') (c := c) (P := P) (H := H)
    hy1 hDo hDc hD hI hres he' hP hPt hPA
    (fun _ _ => Eventually.of_forall fun _ _ _ => analyticAt_const) hlim hH hunf

theorem rc_kirHurwitz_cls (hr : 1 ≤ r) {V W : Submodule ℂ (AdelicGL (r + 1) → ℂ)}
    (hVW : IsAutomorphicRep V W) {φ : AdelicGL (r + 1) → ℂ} (hφV : φ ∈ V)
    (hc : IsCuspForm φ) {τ τ' : ℝ} (hτ : UnitCentral τ φ)
    (hA1 : Admissible (rsMeasure (r + 1)) fun g => φ g * starRingEnd ℂ (φ g))
    {S T : ParameterSystem} {N : ℕ} {β γ : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p))
    (hdβ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (hdγ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ γ γ v μ‖ₑ ≠ ⊤)
    {L J : Place → ℕ} (hJ : ∀ v ∈ smallS N, 1 ≤ J v ∧ J v ≤ L v)
    (hφcls : BadCls (smallS N) L J φ)
    {y : ℝ} (hy1 : y ≤ 1) {e : ℕ} {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hD : ∀ t : ℝ, y ≤ t → (t : ℂ) ∈ D) (hD0 : ∀ s ∈ D, 0 < s.re)
    (hD1 : ∀ s ∈ D, s + ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ) = 1 → s = 1)
    {ι : Type*} {F : ℝ → Filter ι} [∀ t, (F t).NeBot]
    {φ' : ℝ → ι → AdelicGL (r + 1) → ℂ} {Φ : ℝ → ι → 𝓢(Euc (r + 1), ℂ)}
    {C c : ℝ → ι → ℂ} {A : ℝ → ι → ℂ → ℂ} {P H : ℝ → ℂ → ℂ}
    (hφ' : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, IsSmoothAuto (φ' t i) ∧
      IsCuspForm (φ' t i) ∧ UnitCentral τ' (φ' t i) ∧
      Admissible (rsMeasure (r + 1)) (fun g => φ' t i g * starRingEnd ℂ (φ' t i g)) ∧
      (∀ v : Place, N ≤ pr v → ExactAt (φ' t i) (pr v) (γ (pr v))) ∧
      BadCls (smallS N) L J (φ' t i))
    (hΦ : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ x, 0 ≤ Φ t i x)
    (hArch : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ σ : ℝ, 1 < σ →
      iwInt (r + 1) (fun x => psiW φ (φ' t i) (Φ t i) (finSBS (smallS N) L) (x, 1)) σ =
        C t i * A t i σ)
    (hC : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, C t i ≠ 0)
    (he : e = 1 ∨ e = 0 ∧ (τ ≠ τ' ∨ ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t,
      ∫ g, φ g * starRingEnd ℂ (φ' t i g) ∂rsMeasure (r + 1) = 0))
    (hP : ∀ t : ℝ, y ≤ t → AnalyticOnNhd ℂ (P t) D)
    (hPt : ∀ t : ℝ, y ≤ t → analyticOrderAt (P t) t ≠ ⊤)
    (hPA : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, AnalyticOnNhd ℂ (fun s => P t s * A t i s) D)
    (hlim : ∀ t : ℝ, y ≤ t → ∃ U ∈ 𝓝 (t : ℂ),
      TendstoUniformlyOn (fun i s => c t i * (P t s * A t i s)) (H t) (F t) U)
    (hH : ∀ t : ℝ, y ≤ t → analyticOrderAt (H t) t ≤ analyticOrderAt (P t) t) :
    RealContinuation S T N y e := by
  have hSN : ∀ v, pr v < N → v ∈ smallS N := fun v hv => mem_smallS.mpr hv
  have hgood : ∀ v : Place, N ≤ pr v → GoodPhi (finSBS (r := r) (smallS N) L) v :=
    fun v hv => finSBS_good L fun h => (mem_smallS.mp h).not_ge hv
  refine rc_kirHurwitz hr hVW hφV hφcls.whitOK hc hτ hA1 hE hS hT hdβ hdγ hy1 hDo hDc hD hD0 hD1
    (φ' := φ') (Φ := Φ) (Φf := fun _ _ => finSBS (smallS N) L)
    (CS := fun _ _ => CSof (r := r) (smallS N) L J) (C := C) (c := c) (A := A) (P := P) (H := H)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hArch (fun t ht => ?_) he hP hPt hPA hlim hH
  · filter_upwards [hφ' t ht] with i ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h6.whitOK, h2, h3, h4, h5⟩
  · filter_upwards [hΦ t ht] with i hi
    exact ⟨hi, finSBS_nonneg _ _, hgood⟩
  · filter_upwards [hφ' t ht] with i hi
    intro σ _
    exact hBS_of_cls hSN (fun v hv => (hJ v hv).1) (fun v hv => (hJ v hv).2) hφcls
      hi.2.2.2.2.2 _ σ
  · filter_upwards [hC t ht] with i hi
    exact mul_ne_zero (CSof_ne_zero _ _ _) hi

end Selberg.Automorphic.RS
