module

public import SelbergOrthogonality.TwistPrimitive.FactorData
public import SelbergOrthogonality.TwistPrimitive.Window
public import SelbergOrthogonality.ZeroCount.RvMFE

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Selberg.Explicit

lemma ord_le_of_bdd {f g : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hg : AnalyticAt ℂ g ρ)
    (hf' : analyticOrderAt f ρ ≠ ⊤) (hg' : analyticOrderAt g ρ ≠ ⊤) {K : ℝ}
    (h : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖f (ρ + ((ε : ℝ) : ℂ))‖ ≤ K * ‖g (ρ + ((ε : ℝ) : ℂ))‖) :
    analyticOrderNatAt g ρ ≤ analyticOrderNatAt f ρ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨uf, huf, huf0, hfe⟩ := (hf.analyticOrderNatAt_eq_iff hf').1 rfl
  obtain ⟨ug, hug, -, hge⟩ := (hg.analyticOrderNatAt_eq_iff hg').1 rfl
  set a := analyticOrderNatAt f ρ
  set c := analyticOrderNatAt g ρ
  have hT : Tendsto (fun ε : ℝ => ρ + (ε : ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    have : Tendsto (fun ε : ℝ => ρ + (ε : ℂ)) (𝓝 0) (𝓝 (ρ + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun ε : ℝ => ‖uf (ρ + ((ε : ℝ) : ℂ))‖) (𝓝[>] 0) (𝓝 ‖uf ρ‖) :=
    (huf.continuousAt.tendsto.comp hT).norm
  have hca : 1 ≤ c - a := by omega
  have hR0 : Tendsto (fun ε : ℝ => K * ε ^ (c - a) * ‖ug (ρ + ((ε : ℝ) : ℂ))‖) (𝓝[>] 0)
      (𝓝 (K * (0 : ℝ) ^ (c - a) * ‖ug ρ‖)) := by
    refine Tendsto.mul (Tendsto.const_mul K ?_) (hug.continuousAt.tendsto.comp hT).norm
    exact ((continuous_pow _).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_pow (by omega), mul_zero, zero_mul] at hR0
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖uf (ρ + ((ε : ℝ) : ℂ))‖ ≤ K * ε ^ (c - a) * ‖ug (ρ + ((ε : ℝ) : ℂ))‖ := by
    filter_upwards [hT.eventually hfe, hT.eventually hge, h, self_mem_nhdsWithin] with ε e1 e2 e3 e4
    have hε : (0 : ℝ) < ε := e4
    rw [e1, e2] at e3
    simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hε.le] at e3
    have hc : ε ^ c = ε ^ a * ε ^ (c - a) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hc] at e3
    have ha : 0 < ε ^ a := pow_pos hε a
    have : ε ^ a * ‖uf (ρ + ((ε : ℝ) : ℂ))‖ ≤ ε ^ a * (K * ε ^ (c - a) * ‖ug (ρ + ((ε : ℝ) : ℂ))‖) := by
      linarith
    exact le_of_mul_le_mul_left this ha
  have := le_of_tendsto_of_tendsto hL hR0 hev
  exact huf0 (norm_le_zero_iff.1 this)

lemma order_mul_pow_sub {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hρ : ρ ≠ 1) (m : ℕ) :
    analyticOrderAt (fun s => f s * (s - 1) ^ m) ρ = analyticOrderAt f ρ := by
  have hq : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ m) ρ := by fun_prop
  have := analyticOrderAt_mul hf hq
  simp only [Pi.mul_def] at this
  rw [this, hq.analyticOrderAt_eq_zero.2 (pow_ne_zero _ (sub_ne_zero.2 hρ)), add_zero]

theorem ord_line {aM b : Coeff} {AM Ab : Archimedean} {mM mb : ℕ} {gM gb : ℂ → ℂ}
    {bM bb : ℕ → ℕ → ℂ}
    (hM : Continuation aM AM mM gM) (hME : GlobalEuler aM)
    (hrM : ∀ s : ℂ, 1 < s.re → Summable (logTerm bM s) ∧
      LSeries aM s = cexp (∑' i, logTerm bM s i))
    (hb : Continuation b Ab mb gb) (hbE : GlobalEuler b)
    (hrb : ∀ s : ℂ, 1 < s.re → Summable (logTerm bb s) ∧
      LSeries b s = cexp (∑' i, logTerm bb s i))
    (hsum : Summable fun i : Nat.Primes × ℕ =>
      Real.exp (-(freq i / 2)) * ‖coef bM i - coef bb i‖) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    analyticOrderNatAt (xi AM mM gM) ρ = analyticOrderNatAt (xi Ab mb gb) ρ := by
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set F : Nat.Primes × ℕ → ℂ → ℂ := fun i s => logTerm bM s i - logTerm bb s i with hF
  set u : Nat.Primes × ℕ → ℝ := fun i =>
    Real.exp (-(freq i / 2)) * ‖coef bM i - coef bb i‖ / Real.log 2 with hu
  have hus : Summable u := hsum.div_const _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFb : ∀ i s, 1 / 2 ≤ s.re → ‖F i s‖ ≤ u i := by
    intro i s hs
    have hfr := log_two_le_freq i
    have hf0 : 0 < freq i := lt_of_lt_of_le hl2 hfr
    have e : F i s = (bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1)) * cexp (-(s * freq i)) := by
      simp only [hF, logTerm_eq]
      ring
    have ec : ‖coef bM i - coef bb i‖ = ‖bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1)‖ * freq i := by
      simp only [coef]
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf0.le]
    rw [e, norm_mul, Complex.norm_exp]
    have hre : (-(s * (freq i : ℂ))).re = -(s.re * freq i) := by
      simp [Complex.mul_re]
    rw [hre, hu]
    simp only
    rw [ec, le_div_iff₀ hl2]
    have h1 : Real.exp (-(s.re * freq i)) ≤ Real.exp (-(freq i / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hn := norm_nonneg (bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1))
    calc ‖bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1)‖ * Real.exp (-(s.re * freq i)) * Real.log 2
        ≤ ‖bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1)‖ * Real.exp (-(freq i / 2)) * freq i := by
          gcongr
      _ = Real.exp (-(freq i / 2)) * (‖bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1)‖ * freq i) := by ring
  set D : ℂ → ℂ := fun s => ∑' i, F i s with hD
  have hDd : DifferentiableOn ℂ D U := by
    refine differentiableOn_tsum_of_summable_norm hus (fun i => ?_) hUo
      (fun i w hw => hFb i w (le_of_lt hw))
    have e : F i = fun s => (bM i.1 (i.2 + 1) - bb i.1 (i.2 + 1)) * cexp (-(s * freq i)) := by
      funext s
      simp only [hF, logTerm_eq]
      ring
    rw [e]
    fun_prop
  set K := ∑' i, u i with hK
  have hDb : ∀ s, 1 / 2 ≤ s.re → ‖D s‖ ≤ K := fun s hs =>
    tsum_of_norm_bounded hus.hasSum fun i => hFb i s hs
  have hDre : ∀ s, 1 / 2 ≤ s.re → |(D s).re| ≤ K := fun s hs =>
    (Complex.abs_re_le_norm _).trans (hDb s hs)
  set Φ : ℂ → ℂ := fun s => gM s * (s - 1) ^ mb with hΦ
  set Ψ : ℂ → ℂ := fun s => gb s * (s - 1) ^ mM with hΨ
  have hident : ∀ s : ℂ, 1 < s.re → Φ s = Ψ s * cexp (D s) := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have : s = 1 := sub_eq_zero.1 h
      rw [this] at hs
      simp at hs
    have eD : ∑' i, logTerm bM s i = ∑' i, logTerm bb s i + D s := by
      simp only [hD, hF]
      rw [(hrM s hs).1.tsum_sub (hrb s hs).1]
      ring
    have e1 := (hrM s hs).2
    have e2 := (hrb s hs).2
    rw [eD, Complex.exp_add, ← e2, lseries_eq hM hs, lseries_eq hb hs] at e1
    simp only [hΦ, hΨ]
    field_simp at e1
    linear_combination e1
  have hEq : EqOn Φ (fun s => Ψ s * cexp (D s)) U := by
    have hΦa : AnalyticOnNhd ℂ Φ U := by
      have : Differentiable ℂ Φ := hM.entire.mul (by fun_prop)
      exact fun z _ => this.analyticAt z
    have hΨa : AnalyticOnNhd ℂ (fun s => Ψ s * cexp (D s)) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUo
      exact ((hb.entire.mul (by fun_prop)).differentiableOn).mul hDd.cexp
    refine hΦa.eqOn_of_preconnected_of_eventuallyEq hΨa (convex_halfSpace_re_gt _).isPreconnected
      (show (2 : ℂ) ∈ U by simp [hU]; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
    exact hident s hs
  have hρ0 : 0 < ρ.re := by rw [hρ]; norm_num
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hρ
    norm_num at hρ
  have hgMa : AnalyticAt ℂ gM ρ := hM.entire.analyticAt ρ
  have hgba : AnalyticAt ℂ gb ρ := hb.entire.analyticAt ρ
  have hΦo : analyticOrderAt Φ ρ = analyticOrderAt (xi AM mM gM) ρ := by
    rw [order_xi_eq hM hρ0]
    exact order_mul_pow_sub hgMa hρ1 mb
  have hΨo : analyticOrderAt Ψ ρ = analyticOrderAt (xi Ab mb gb) ρ := by
    rw [order_xi_eq hb hρ0]
    exact order_mul_pow_sub hgba hρ1 mM
  have hΦt : analyticOrderAt Φ ρ ≠ ⊤ := by
    rw [hΦo]
    exact Selberg.ZeroCount.xi_order_ne_top hM hME ρ
  have hΨt : analyticOrderAt Ψ ρ ≠ ⊤ := by
    rw [hΨo]
    exact Selberg.ZeroCount.xi_order_ne_top hb hbE ρ
  have hΦa : AnalyticAt ℂ Φ ρ := hgMa.mul (by fun_prop)
  have hΨa : AnalyticAt ℂ Ψ ρ := hgba.mul (by fun_prop)
  have hray : ∀ ε : ℝ, 0 < ε → Φ (ρ + ((ε : ℝ) : ℂ)) = Ψ (ρ + ((ε : ℝ) : ℂ)) * cexp (D (ρ + ((ε : ℝ) : ℂ))) ∧
      1 / 2 ≤ (ρ + ((ε : ℝ) : ℂ)).re := by
    intro ε hε
    have hm : ρ + (ε : ℂ) ∈ U := by
      simp only [hU, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, hρ]
      linarith
    exact ⟨hEq hm, le_of_lt hm⟩
  have b1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖Φ (ρ + ((ε : ℝ) : ℂ))‖ ≤ Real.exp K * ‖Ψ (ρ + ((ε : ℝ) : ℂ))‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨e, hs⟩ := hray ε hε
    rw [e, norm_mul (Ψ _), Complex.norm_exp, mul_comm]
    have := (abs_le.1 (hDre _ hs)).2
    gcongr
  have b2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖Ψ (ρ + ((ε : ℝ) : ℂ))‖ ≤ Real.exp K * ‖Φ (ρ + ((ε : ℝ) : ℂ))‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨e, hs⟩ := hray ε hε
    rw [e, norm_mul (Ψ _), Complex.norm_exp]
    have := (abs_le.1 (hDre _ hs)).1
    have h1 : 1 ≤ Real.exp K * Real.exp (D (ρ + ((ε : ℝ) : ℂ))).re := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have := norm_nonneg (Ψ (ρ + ↑ε))
    nlinarith
  have o1 := ord_le_of_bdd hΦa hΨa hΦt hΨt b1
  have o2 := ord_le_of_bdd hΨa hΦa hΨt hΦt b2
  have : analyticOrderNatAt Φ ρ = analyticOrderNatAt Ψ ρ := le_antisymm o2 o1
  simp only [analyticOrderNatAt] at this ⊢
  rw [← hΦo, ← hΨo]
  exact this

end Selberg.Explicit
