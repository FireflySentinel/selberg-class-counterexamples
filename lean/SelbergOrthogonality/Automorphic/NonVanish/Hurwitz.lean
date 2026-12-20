module

public import SelbergOrthogonality.Automorphic.NonVanish.Wire

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace Selberg.Automorphic

theorem hur_iteratedDeriv {ι : Type*} {φ : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U)
    (hlim : TendstoLocallyUniformlyOn F f φ U) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv m (F i)) (iteratedDeriv m f) φ U ∧
      ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv m (F i)) U := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hlim, hF⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [iteratedDeriv_succ]
    refine ⟨h1.deriv h2 hU, ?_⟩
    filter_upwards [h2] with i hi using hi.deriv hU

theorem hur_order_le {ι : Type*} {φ : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (hF : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U)
    (hlim : TendstoLocallyUniformlyOn F f φ U) (hf : analyticOrderAt f z ≠ ⊤) :
    ∀ᶠ i in φ, analyticOrderAt (F i) z ≤ analyticOrderAt f z := by
  rcases φ.eq_or_neBot with rfl | hne
  · simp
  have hfa : AnalyticAt ℂ f z := (hlim.differentiableOn hF hU).analyticAt (hU.mem_nhds hz)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hf
  have hdk : iteratedDeriv k f z ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hfa).1 hk.symm).2
  have ht := (hur_iteratedDeriv hU hF hlim k).1.tendsto_at hz
  filter_upwards [ht.eventually_ne hdk, hF] with i hi hFi
  have hFa : AnalyticAt ℂ (F i) z := hFi.analyticAt (hU.mem_nhds hz)
  rw [← hk]
  by_contra hlt
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (F i) z := by
    push_cast
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top k)).2 (not_le.1 hlt)
  exact hi ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hFa).1 hle k (Nat.lt_succ_self k))

theorem hur_div {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z ∈ U)
    {j : ℕ} (hj : (j : ℕ∞) ≤ analyticOrderAt f z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ s, s ≠ z → g s = f s / (s - z) ^ j) ∧
      (analyticOrderAt f z = j → g z ≠ 0) := by
  have key : ∀ g₀ : ℂ → ℂ, AnalyticAt ℂ g₀ z → (∀ᶠ s in 𝓝 z, f s = (s - z) ^ j • g₀ s) →
      ∃ g, AnalyticOnNhd ℂ g U ∧ (∀ s, s ≠ z → g s = f s / (s - z) ^ j) ∧ g z = g₀ z := by
    intro g₀ hg₀ hfg
    refine ⟨Function.update (fun s => f s / (s - z) ^ j) z (g₀ z), ?_,
      fun s hs => by simp [Function.update_of_ne hs], by simp⟩
    intro w hw
    by_cases hwz : w = z
    · subst hwz
      refine hg₀.congr ?_
      filter_upwards [hfg] with s hs
      by_cases hsz : s = w
      · subst hsz
        simp
      · have hp : (s - w) ^ j ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hsz)
        rw [Function.update_of_ne hsz, hs, smul_eq_mul, mul_div_cancel_left₀ _ hp]
    · have hev : (fun s => f s / (s - z) ^ j) =ᶠ[𝓝 w]
          Function.update (fun s => f s / (s - z) ^ j) z (g₀ z) := by
        filter_upwards [isOpen_ne.mem_nhds hwz] with s hs
        simp [Function.update_of_ne hs]
      exact ((hf w hw).div ((analyticAt_id.sub analyticAt_const).pow j)
        (pow_ne_zero _ (sub_ne_zero.2 hwz))).congr hev
  by_cases hfo : analyticOrderAt f z = j
  · obtain ⟨g₀, hg₀, hg₀z, hfg⟩ := ((hf z hz).analyticOrderAt_eq_natCast).1 hfo
    obtain ⟨g, hga, hgs, hgz⟩ := key g₀ hg₀ hfg
    exact ⟨g, hga, hgs, fun _ => hgz ▸ hg₀z⟩
  · obtain ⟨g₀, hg₀, hfg⟩ := (natCast_le_analyticOrderAt (hf z hz)).1 hj
    obtain ⟨g, hga, hgs, -⟩ := key g₀ hg₀ hfg
    exact ⟨g, hga, hgs, fun h => absurd h hfo⟩

theorem rc_of_hurwitz {S T : ParameterSystem} {N : ℕ} {y : ℝ} {e : ℕ} (hy1 : y ≤ 1)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hD : ∀ t : ℝ, y ≤ t → (t : ℂ) ∈ D)
    {ι : Type*} {φ : ℝ → Filter ι} [∀ t, (φ t).NeBot] {I A Q : ℝ → ι → ℂ → ℂ}
    {R c : ℝ → ι → ℂ} {P H : ℝ → ℂ → ℂ}
    (hI : ∀ t : ℝ, y ≤ t → ∀ᶠ i in φ t, DifferentiableOn ℂ (I t i) (D \ {1}))
    (hres : ∀ t : ℝ, y ≤ t → ∀ᶠ i in φ t,
      Tendsto (fun s => (s - 1) * I t i s) (𝓝[≠] 1) (𝓝 (R t i)))
    (he : e = 1 ∨ e = 0 ∧ ∀ t : ℝ, y ≤ t → ∀ᶠ i in φ t, R t i = 0)
    (hP : ∀ t : ℝ, y ≤ t → AnalyticOnNhd ℂ (P t) D)
    (hPt : ∀ t : ℝ, y ≤ t → analyticOrderAt (P t) t ≠ ⊤)
    (hPA : ∀ t : ℝ, y ≤ t → ∀ᶠ i in φ t,
      AnalyticOnNhd ℂ (fun s => P t s * A t i s) D)
    (hQ : ∀ t : ℝ, y ≤ t → ∀ᶠ i in φ t, AnalyticOnNhd ℂ (Q t i) D)
    (hlim : ∀ t : ℝ, y ≤ t → ∃ U ∈ 𝓝 (t : ℂ),
      TendstoUniformlyOn (fun i s => c t i * (P t s * A t i s)) (H t) (φ t) U)
    (hH : ∀ t : ℝ, y ≤ t → analyticOrderAt (H t) t ≤ analyticOrderAt (P t) t)
    (hunf : ∀ t : ℝ, y ≤ t → ∀ᶠ i in φ t, ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧
        I t i s * Q t i s = A t i s * L') :
    RealContinuation S T N y e := by
  have hdata : ∀ t : ℝ, y ≤ t → ∃ (i : ι) (Af Qf : ℂ → ℂ),
      DifferentiableOn ℂ (I t i) (D \ {1}) ∧
      Tendsto (fun s => (s - 1) * I t i s) (𝓝[≠] 1) (𝓝 (R t i)) ∧
      (e = 0 → R t i = 0) ∧ AnalyticOnNhd ℂ Af D ∧ Af t ≠ 0 ∧ AnalyticOnNhd ℂ Qf D ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
        HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧ I t i s * Qf s = Af s * L' := by
    intro t ht
    obtain ⟨U, hU, hUl⟩ := hlim t ht
    have hVo : IsOpen (interior U ∩ D) := isOpen_interior.inter hDo
    have htV : (t : ℂ) ∈ interior U ∩ D := ⟨mem_interior_iff_mem_nhds.2 hU, hD t ht⟩
    have hFV : ∀ᶠ i in φ t,
        DifferentiableOn ℂ (fun s => c t i * (P t s * A t i s)) (interior U ∩ D) := by
      filter_upwards [hPA t ht] with i hi
      exact (hi.differentiableOn.const_mul (c t i)).mono inter_subset_right
    have hlimV : TendstoLocallyUniformlyOn (fun i s => c t i * (P t s * A t i s)) (H t) (φ t)
        (interior U ∩ D) :=
      (hUl.mono fun x hx => interior_subset hx.1).tendstoLocallyUniformlyOn
    have hord := hur_order_le hVo htV hFV hlimV (ne_top_of_le_ne_top (hPt t ht) (hH t ht))
    have he' : ∀ᶠ i in φ t, e = 0 → R t i = 0 := by
      rcases he with he | ⟨-, hR⟩
      · exact Eventually.of_forall fun i h => absurd (h.symm.trans he) zero_ne_one
      · filter_upwards [hR t ht] with i hi _ using hi
    obtain ⟨i, hIi, hresi, hRi, hPAi, hQi, hunfi, hordi⟩ := ((hI t ht).and ((hres t ht).and
      (he'.and ((hPA t ht).and ((hQ t ht).and ((hunf t ht).and hord)))))).exists
    have hBa : AnalyticAt ℂ (fun s => P t s * A t i s) t := hPAi t (hD t ht)
    have hcB : analyticOrderAt (fun s => P t s * A t i s) t ≤
        analyticOrderAt (fun s => c t i * (P t s * A t i s)) t := by
      rw [show (fun s => c t i * (P t s * A t i s)) =
        (fun _ => c t i) * fun s => P t s * A t i s from rfl,
        analyticOrderAt_mul analyticAt_const hBa]
      exact le_add_self
    have hjB := hcB.trans (hordi.trans (hH t ht))
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (hPt t ht) hjB)
    obtain ⟨Af, hAfa, hAfs, hAft⟩ := hur_div hPAi (hD t ht) hj.le
    have hQPa : AnalyticOnNhd ℂ (fun s => Q t i s * P t s) D := fun s hs =>
      (hQi s hs).mul (hP t ht s hs)
    have hjQP : (j : ℕ∞) ≤ analyticOrderAt (fun s => Q t i s * P t s) t := by
      rw [show (fun s => Q t i s * P t s) = Q t i * P t from rfl,
        analyticOrderAt_mul (hQi t (hD t ht)) (hP t ht t (hD t ht)), hj]
      exact hjB.trans le_add_self
    obtain ⟨Qf, hQfa, hQfs, -⟩ := hur_div hQPa (hD t ht) hjQP
    refine ⟨i, Af, Qf, hIi, hresi, hRi, hAfa, hAft hj.symm, hQfa, ?_⟩
    have hne : ∀ᶠ s : ℝ in 𝓝[>] 1, (s : ℂ) ≠ t := by
      rcases eq_or_ne t 1 with rfl | h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact_mod_cast ne_of_gt hs
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h.symm)] with s hs
        exact_mod_cast hs
    filter_upwards [hunfi, hne] with s ⟨L', hL', hIs⟩ hst
    refine ⟨L', hL', ?_⟩
    have hp : ((s : ℂ) - t) ^ j ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hst)
    rw [hAfs _ hst, hQfs _ hst]
    field_simp
    linear_combination P t s * hIs
  have : Nonempty ι := (φ 0).nonempty_of_neBot
  choose! i Af Qf hIi hresi hRi hAfa hAft hQfa hunfi using hdata
  refine rc_of_glue (I := fun t => I t (i t)) (A := Af) (Q := Qf) (R := fun t => R t (i t))
    hy1 hDo hDc hD hIi hresi ?_ hAfa hAft hQfa hunfi
  rcases he with he | ⟨he, -⟩
  · exact Or.inl he
  · exact Or.inr ⟨he, hRi 1 hy1 he⟩

end Selberg.Automorphic
