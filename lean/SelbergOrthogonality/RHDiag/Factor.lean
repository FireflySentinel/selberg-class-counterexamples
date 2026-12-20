module

public import SelbergOrthogonality.RHDiag.Fejer
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

noncomputable section

open Finset Metric Filter Topology Set

namespace Selberg

theorem rhd_borelCaratheodory_closedBall {f : ℂ → ℂ} {c : ℂ} {M R r : ℝ} (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R)) (hfc : f c = 0)
    (hre : ∀ z ∈ ball c R, (f z).re ≤ M)
    (hr : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hmaps : Set.MapsTo (fun w : ℂ ↦ w + c) (ball 0 R) (ball c R) := by
    intro w hw
    simpa [dist_eq_norm] using hw
  have hF : DifferentiableOn ℂ (fun w : ℂ ↦ f (w + c)) (ball 0 R) :=
    hf.comp (by fun_prop) hmaps
  have hx : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
  have hzc : z - c ∈ ball (0 : ℂ) R := by
    simpa using hx.trans_lt hrR
  have key := Complex.borelCaratheodory (f := fun w : ℂ ↦ f (w + c)) hM hF
    (fun w hw ↦ hre _ (hmaps hw)) hR hzc
  simp only [sub_add_cancel, zero_add, hfc, norm_zero, zero_mul, zero_div, add_zero] at key
  refine key.trans ?_
  have hd : 0 < R - r := by linarith
  have hx0 : 0 ≤ ‖z - c‖ := norm_nonneg _
  gcongr

theorem rhd_norm_logDeriv_le {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ B : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hf : DifferentiableOn ℂ f (ball c r₂))
    (hne : ∀ z ∈ ball c r₂, f z ≠ 0) (hB : ∀ z ∈ ball c r₂, ‖f z‖ ≤ B) {z : ℂ}
    (hz : z ∈ closedBall c r₁) :
    ‖deriv f z / f z‖ ≤ 8 * r₂ / (r₂ - r₁) ^ 2 * Real.log (B / ‖f c‖) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hcB : c ∈ ball c r₂ := mem_ball_self hr₂
  have hfc : 0 < ‖f c‖ := norm_pos_iff.2 (hne c hcB)
  have hE : 0 ≤ Real.log (B / ‖f c‖) :=
    Real.log_nonneg ((one_le_div hfc).2 (hB c hcB))
  set d : ℝ := (r₂ - r₁) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hfd : DifferentiableOn ℂ (fun s ↦ deriv f s / f s) (ball c r₂) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hgc, hgd⟩ := hfd.isExactOn_ball.with_val_at c (Complex.log (f c))
  have hFd : ∀ s ∈ ball c r₂, HasDerivAt (fun s ↦ f s * Complex.exp (-g s)) 0 s := by
    intro s hs
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ Complex.exp (-g x))
        (Complex.exp (-g s) * -(deriv f s / f s)) s := (hgd s hs).neg.cexp
    have h3 := h1.mul h2
    have h0 := hne s hs
    refine h3.congr_deriv ?_
    have e : f s * (Complex.exp (-g s) * -(deriv f s / f s))
        = -(deriv f s * Complex.exp (-g s)) := by
      field_simp
    rw [e]; ring
  have hexp : ∀ s ∈ ball c r₂, Complex.exp (g s) = f s := by
    intro s hs
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r₂).isPreconnected
      (fun x hx ↦ (hFd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hFd x hx).deriv) hs hcB
    have hc1 : f c * Complex.exp (-g c) = 1 := by
      rw [hgc, Complex.exp_neg, Complex.exp_log (hne c hcB), mul_inv_cancel₀ (hne c hcB)]
    rw [hc1] at hconst
    have : f s * Complex.exp (-g s) * Complex.exp (g s) = Complex.exp (g s) := by
      rw [hconst, one_mul]
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hgre : ∀ s ∈ ball c r₂, (g s).re = Real.log ‖f s‖ := by
    intro s hs
    rw [← hexp s hs, Complex.norm_exp, Real.log_exp]
  have hgdiff : DifferentiableOn ℂ g (ball c r₂) := fun s hs ↦
    (hgd s hs).differentiableAt.differentiableWithinAt
  set h : ℂ → ℂ := fun s ↦ g s - g c with hh
  have hhdiff : DifferentiableOn ℂ h (ball c r₂) := hgdiff.sub_const _
  have hhc : h c = 0 := by simp [hh]
  have hzc : dist z c ≤ r₁ := mem_closedBall.1 hz
  have hzB : z ∈ ball c r₂ := mem_ball.2 (hzc.trans_lt h12)
  have hderiv : deriv h z = deriv f z / f z := ((hgd z hzB).sub_const (g c)).deriv
  have hsub : closedBall z d ⊆ closedBall c (r₁ + d) := by
    intro w hw
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w z c]
  have hsub' : closedBall c (r₁ + d) ⊆ ball c r₂ := closedBall_subset_ball (by rw [hd]; linarith)
  have key : ∀ M : ℝ, Real.log (B / ‖f c‖) < M →
      ‖deriv f z / f z‖ ≤ 8 * r₂ / (r₂ - r₁) ^ 2 * M := by
    intro M hM
    have hMpos : 0 < M := hE.trans_lt hM
    have hre : ∀ s ∈ ball c r₂, (h s).re ≤ M := by
      intro s hs
      have hfs : 0 < ‖f s‖ := norm_pos_iff.2 (hne s hs)
      simp only [hh, Complex.sub_re]
      rw [hgre s hs, hgre c hcB, ← Real.log_div hfs.ne' hfc.ne']
      refine (Real.log_le_log (div_pos hfs hfc) ?_).trans hM.le
      gcongr
      exact hB s hs
    have hbc : ∀ w ∈ closedBall c (r₁ + d), ‖h w‖ ≤ 2 * M * (r₁ + d) / d := by
      intro w hw
      have := rhd_borelCaratheodory_closedBall hMpos hhdiff hhc hre
        (by positivity : (0 : ℝ) ≤ r₁ + d) (by rw [hd]; linarith) hw
      have e : r₂ - (r₁ + d) = d := by rw [hd]; ring
      rwa [e] at this
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd0
      (hhdiff.diffContOnCl_ball (hsub.trans hsub'))
      (fun w hw ↦ hbc w (hsub (sphere_subset_closedBall hw)))
    rw [hderiv] at hcauchy
    refine hcauchy.trans ?_
    have e : 2 * M * (r₁ + d) / d / d = 8 * (r₁ + d) / (r₂ - r₁) ^ 2 * M := by
      rw [hd]; field_simp; ring
    rw [e]
    have : 0 < (r₂ - r₁) ^ 2 := by nlinarith
    gcongr
    rw [hd]; linarith
  have hK : 0 < 8 * r₂ / (r₂ - r₁) ^ 2 := by
    have : 0 < (r₂ - r₁) ^ 2 := by nlinarith
    positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have := key (Real.log (B / ‖f c‖) + ε / (8 * r₂ / (r₂ - r₁) ^ 2))
    (lt_add_of_pos_right _ (div_pos hε hK))
  rwa [mul_add, mul_div_cancel₀ _ hK.ne'] at this

theorem rhd_not_eventually_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z₀ : ℂ} (hz₀ : g z₀ ≠ 0)
    (z : ℂ) : ¬ ∀ᶠ w in 𝓝 z, g w = 0 := by
  intro h
  have ha : AnalyticOnNhd ℂ g Set.univ := fun w _ => hg.analyticAt w
  exact hz₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h (Set.mem_univ z₀))

theorem rhd_finite_zeros {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} (hc : g c ≠ 0) (r : ℝ) :
    (closedBall c r ∩ {z | g z = 0}).Finite := by
  have hloc : ∀ z, ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := by
    intro z
    rcases (hg.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (rhd_not_eventually_zero hg hc z)
    · exact h
  apply IsCompact.finite
  · exact (isCompact_closedBall c r).inter_right (isClosed_eq hg.continuous continuous_const)
  · rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro x _
    rw [inf_principal_eq_bot]
    exact (hloc x).mono fun w hw hws => hw hws.2

theorem rhd_peel {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ : ℂ} (hρ : f ρ = 0) {z₀ : ℂ}
    (hz₀ : f z₀ ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H ρ ≠ 0 ∧
      ∀ s, f s = (s - ρ) ^ n * H s := by
  have hfa : AnalyticAt ℂ f ρ := hf.analyticAt ρ
  have hne : analyticOrderAt f ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    exact rhd_not_eventually_zero hf hz₀ ρ htop
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨h, hha, hh0, hfe⟩ := hfa.analyticOrderAt_eq_natCast.mp hn.symm
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      have := hfe.self_of_nhds
      rw [h0, pow_zero, one_smul, hρ] at this
      exact hh0 this.symm
    · exact h0
  set H : ℂ → ℂ := Function.update (fun s => f s / (s - ρ) ^ n) ρ (h ρ) with hH
  refine ⟨n, hn1, H, ?_, by simp [hH, hh0], ?_⟩
  · intro s
    by_cases hs : s = ρ
    · subst hs
      have heq : H =ᶠ[𝓝 s] h := by
        filter_upwards [hfe] with w hw
        by_cases hw' : w = s
        · subst hw'
          simp [hH]
        · rw [hH, Function.update_of_ne hw', hw, smul_eq_mul]
          have : (w - s) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw')
          field_simp
      exact hha.differentiableAt.congr_of_eventuallyEq heq
    · have heq : H =ᶠ[𝓝 s] (fun w => f w / (w - ρ) ^ n) := by
        filter_upwards [eventually_ne_nhds hs] with w hw
        rw [hH, Function.update_of_ne hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      exact (hf s).div ((differentiableAt_id.sub_const ρ).pow n)
        (pow_ne_zero n (sub_ne_zero.mpr hs))
  · intro s
    by_cases hs : s = ρ
    · subst hs
      rw [hρ, sub_self, zero_pow (by omega), zero_mul]
    · rw [hH, Function.update_of_ne hs]
      have : (s - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
      field_simp

theorem rhd_factor {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z₀ : ℂ} (hz₀ : g z₀ ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, g ρ = 0) :
    ∃ n : ℂ → ℕ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ ρ ∈ Z, 1 ≤ n ρ ∧ G ρ ≠ 0) ∧
      ∀ s, g s = (∏ ρ ∈ Z, (s - ρ) ^ n ρ) * G s := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, g, hg, by simp, by simp⟩
  | insert ρ Z hρZ ih =>
    obtain ⟨n, G, hG, hGZ, hgG⟩ := ih (fun x hx => hZ x (mem_insert_of_mem hx))
    have hP : (∏ x ∈ Z, (ρ - x) ^ n x) ≠ 0 :=
      prod_ne_zero_iff.mpr fun x hx =>
        pow_ne_zero _ (sub_ne_zero.mpr (fun h => hρZ (by rw [h]; exact hx)))
    have hGρ : G ρ = 0 := by
      have := hgG ρ
      rw [hZ ρ (mem_insert_self ρ Z)] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hP
    have hGz : G z₀ ≠ 0 := by
      intro h0
      apply hz₀
      rw [hgG z₀, h0, mul_zero]
    obtain ⟨k, hk, H, hH, hHρ, hGH⟩ := rhd_peel hG hGρ hGz
    refine ⟨Function.update n ρ k, H, hH, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp [hk, hHρ]
      · have hxρ : x ≠ ρ := fun h => hρZ (by rw [← h]; exact hx)
        refine ⟨by rw [Function.update_of_ne hxρ]; exact (hGZ x hx).1, ?_⟩
        intro h0
        apply (hGZ x hx).2
        rw [hGH x, h0, mul_zero]
    · intro s
      have hpr : ∏ x ∈ Z, (s - x) ^ (Function.update n ρ k x) = ∏ x ∈ Z, (s - x) ^ (n x) :=
        prod_congr rfl (fun x hx => by
          rw [Function.update_of_ne (fun h => hρZ (by rw [← h]; exact hx))])
      rw [prod_insert hρZ, Function.update_self, hpr, hgG s, hGH s]
      ring

theorem fejerMean_neg_logDeriv_re_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} (hc : g c ≠ 0)
    {B : ℝ} (hB : ∀ s ∈ closedBall c 6, ‖g s‖ ≤ B)
    (hz : ∀ ρ ∈ closedBall c (5 / 2), g ρ = 0 → 3 / 2 ≤ ‖c - ρ‖) (m : ℕ) :
    (fejerMean m (fun s => -(deriv g s / g s)) c).re ≤ 1300 * Real.log (B / ‖g c‖) := by
  classical
  set Λ := Real.log (B / ‖g c‖) with hΛ
  have hgc : 0 < ‖g c‖ := norm_pos_iff.mpr hc
  have hBc : ‖g c‖ ≤ B := hB c (mem_closedBall_self (by norm_num))
  have hBpos : 0 < B := hgc.trans_le hBc
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg ((one_le_div hgc).mpr hBc)
  have hfin := rhd_finite_zeros hg hc (5 / 2)
  set Z := hfin.toFinset with hZdef
  have hZmem : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall c (5 / 2) ∧ g ρ = 0 := fun ρ => by
    rw [hZdef, Set.Finite.mem_toFinset]
    rfl
  obtain ⟨n, G, hG, hGZ, hgG⟩ := rhd_factor hg hc Z (fun ρ hρ => ((hZmem ρ).mp hρ).2)
  have hρc : ∀ ρ ∈ Z, dist ρ c ≤ 5 / 2 := fun ρ hρ => mem_closedBall.mp ((hZmem ρ).mp hρ).1
  have hPlow : ∀ s ∈ sphere c 6,
      (7 / 2 : ℝ) ^ (∑ ρ ∈ Z, n ρ) ≤ ‖∏ ρ ∈ Z, (s - ρ) ^ n ρ‖ := by
    intro s hs
    rw [norm_prod, ← prod_pow_eq_pow_sum]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro ρ hρ
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have h1 : dist s c = 6 := mem_sphere.mp hs
    have h2 := hρc ρ hρ
    rw [← dist_eq_norm]
    linarith [dist_triangle s ρ c]
  have hPc : ‖∏ ρ ∈ Z, (c - ρ) ^ n ρ‖ ≤ (5 / 2 : ℝ) ^ (∑ ρ ∈ Z, n ρ) := by
    rw [norm_prod, ← prod_pow_eq_pow_sum]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro ρ hρ
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← dist_eq_norm, dist_comm]
    exact hρc ρ hρ
  have h72 : (0 : ℝ) < (7 / 2) ^ (∑ ρ ∈ Z, n ρ) := by positivity
  have h52 : (0 : ℝ) < (5 / 2) ^ (∑ ρ ∈ Z, n ρ) := by positivity
  have hGsph : ∀ s ∈ sphere c 6, ‖G s‖ ≤ B / (7 / 2) ^ (∑ ρ ∈ Z, n ρ) := by
    intro s hs
    have hP := hPlow s hs
    have hPpos : 0 < ‖∏ ρ ∈ Z, (s - ρ) ^ n ρ‖ := h72.trans_le hP
    have hgs : ‖g s‖ ≤ B := hB s (sphere_subset_closedBall hs)
    rw [hgG s, norm_mul] at hgs
    rw [le_div_iff₀ h72]
    calc ‖G s‖ * (7 / 2) ^ (∑ ρ ∈ Z, n ρ) ≤ ‖G s‖ * ‖∏ ρ ∈ Z, (s - ρ) ^ n ρ‖ :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ ≤ B := by linarith
  have hGball : ∀ z ∈ closedBall c 6, ‖G z‖ ≤ B / (7 / 2) ^ (∑ ρ ∈ Z, n ρ) := by
    intro z hz'
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl
    · rw [frontier_ball c (show (6 : ℝ) ≠ 0 by norm_num)]
      exact hGsph
    · rw [closure_ball c (show (6 : ℝ) ≠ 0 by norm_num)]
      exact hz'
  have hGc : ‖g c‖ / (5 / 2) ^ (∑ ρ ∈ Z, n ρ) ≤ ‖G c‖ := by
    rw [div_le_iff₀ h52]
    have := hgG c
    rw [this, norm_mul]
    calc ‖∏ ρ ∈ Z, (c - ρ) ^ n ρ‖ * ‖G c‖ ≤ (5 / 2) ^ (∑ ρ ∈ Z, n ρ) * ‖G c‖ :=
          mul_le_mul_of_nonneg_right hPc (norm_nonneg _)
      _ = ‖G c‖ * (5 / 2) ^ (∑ ρ ∈ Z, n ρ) := mul_comm _ _
  have hGcB := hGc.trans (hGball c (mem_closedBall_self (by norm_num)))
  have hcount : (7 / 5 : ℝ) ^ (∑ ρ ∈ Z, n ρ) ≤ B / ‖g c‖ := by
    rw [div_le_div_iff₀ h52 h72] at hGcB
    have e : (7 / 5 : ℝ) ^ (∑ ρ ∈ Z, n ρ) =
        (7 / 2) ^ (∑ ρ ∈ Z, n ρ) / (5 / 2) ^ (∑ ρ ∈ Z, n ρ) := by
      rw [← div_pow]; congr 1; norm_num
    rw [e, div_le_div_iff₀ h52 hgc]
    linarith
  have hNlog : ((∑ ρ ∈ Z, n ρ : ℕ) : ℝ) * Real.log (7 / 5) ≤ Λ := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hcount
  have hlog75 : (2 / 7 : ℝ) ≤ Real.log (7 / 5) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 7 / 5 by norm_num)
    norm_num at this ⊢
    linarith
  have hN : ((∑ ρ ∈ Z, n ρ : ℕ) : ℝ) ≤ 7 / 2 * Λ := by
    have h0 : (0 : ℝ) ≤ ((∑ ρ ∈ Z, n ρ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hGne : ∀ z ∈ closedBall c (5 / 2), G z ≠ 0 := by
    intro z hz'
    by_cases hgz : g z = 0
    · exact (hGZ z ((hZmem z).mpr ⟨hz', hgz⟩)).2
    · intro h0
      apply hgz
      rw [hgG z, h0, mul_zero]
  have hGc0 : 0 < ‖G c‖ := norm_pos_iff.mpr (hGne c (mem_closedBall_self (by norm_num)))
  have hlogG : Real.log ((B / (7 / 2) ^ (∑ ρ ∈ Z, n ρ)) / ‖G c‖) ≤ Λ := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hGc0 hgc]
    have h1 : ‖g c‖ ≤ ‖G c‖ * (5 / 2) ^ (∑ ρ ∈ Z, n ρ) := (div_le_iff₀ h52).mp hGc
    have h2 : (5 / 2 : ℝ) ^ (∑ ρ ∈ Z, n ρ) ≤ (7 / 2) ^ (∑ ρ ∈ Z, n ρ) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc B / (7 / 2) ^ (∑ ρ ∈ Z, n ρ) * ‖g c‖
        ≤ B / (7 / 2) ^ (∑ ρ ∈ Z, n ρ) * (‖G c‖ * (5 / 2) ^ (∑ ρ ∈ Z, n ρ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * ‖G c‖ * ((5 / 2) ^ (∑ ρ ∈ Z, n ρ) / (7 / 2) ^ (∑ ρ ∈ Z, n ρ)) := by ring
      _ ≤ B * ‖G c‖ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one h72]
          exact h2
      _ = B * ‖G c‖ := mul_one _
  have hLD : ∀ z ∈ closedBall c (9 / 4), ‖deriv G z / G z‖ ≤ 320 * Λ := by
    intro z hz'
    have := rhd_norm_logDeriv_le (f := G) (c := c) (r₁ := 9 / 4) (r₂ := 5 / 2)
      (B := B / (7 / 2) ^ (∑ ρ ∈ Z, n ρ)) (by norm_num) (by norm_num) hG.differentiableOn
      (fun z hz => hGne z (ball_subset_closedBall hz))
      (fun z hz => hGball z (closedBall_subset_closedBall (by norm_num)
        (ball_subset_closedBall hz))) hz'
    refine this.trans ?_
    have e : (8 * (5 / 2 : ℝ) / (5 / 2 - 9 / 4) ^ 2) = 320 := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left hlogG (by norm_num)
  have hDG : ∀ z ∈ closedBall c (5 / 2), AnalyticAt ℂ (fun s => deriv G s / G s) z := by
    intro z hz'
    exact ((hG.analyticAt z).deriv).div (hG.analyticAt z) (hGne z hz')
  have hFG : ‖fejerMean m (fun s => deriv G s / G s) c‖ ≤ 4 * (320 * Λ) := by
    apply norm_fejerMean_le m
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball c (show (2 : ℝ) ≠ 0 by norm_num)]
      intro z hz'
      exact (hDG z (closedBall_subset_closedBall (by norm_num) hz')).differentiableAt
        |>.differentiableWithinAt
    · intro z hz'
      apply hLD z
      rw [mem_closedBall, mem_sphere.mp hz']
      norm_num
  have hcZ : ∀ ρ ∈ Z, c ≠ ρ := by
    intro ρ hρ h
    apply hc
    rw [h]
    exact ((hZmem ρ).mp hρ).2
  have hev : (fun s => -(deriv g s / g s)) =ᶠ[𝓝 c]
      (fun s => (∑ ρ ∈ Z, (-(n ρ : ℂ)) * (s - ρ)⁻¹) + -(deriv G s / G s)) := by
    filter_upwards [hg.continuous.continuousAt.eventually_ne hc] with s hs
    have hgfun : g = fun s => (∏ ρ ∈ Z, (s - ρ) ^ n ρ) * G s := funext hgG
    have hPs : (∏ ρ ∈ Z, (s - ρ) ^ n ρ) ≠ 0 := by
      intro h0; apply hs; rw [hgG s, h0, zero_mul]
    have hGs : G s ≠ 0 := by
      intro h0; apply hs; rw [hgG s, h0, mul_zero]
    have hsρ : ∀ ρ ∈ Z, s - ρ ≠ 0 := by
      intro ρ hρ h0
      apply hPs
      exact prod_eq_zero hρ (by rw [h0, zero_pow (by have := (hGZ ρ hρ).1; omega)])
    have hlog : deriv g s / g s =
        (∑ ρ ∈ Z, (n ρ : ℂ) * (s - ρ)⁻¹) + deriv G s / G s := by
      rw [hgfun, ← logDeriv_apply, logDeriv_fun_mul s hPs hGs
        (by fun_prop) (hG s), logDeriv_fun_prod]
      · congr 1
        apply sum_congr rfl
        intro ρ hρ
        rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
        simp [div_eq_mul_inv]
      · intro ρ hρ
        exact pow_ne_zero _ (hsρ ρ hρ)
      · intro ρ hρ
        fun_prop
    rw [hlog, neg_add, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro ρ hρ
    ring
  have hcd1 : ContDiffAt ℂ ⊤ (fun s => ∑ ρ ∈ Z, (-(n ρ : ℂ)) * (s - ρ)⁻¹) c := by
    apply ContDiffAt.sum
    intro ρ hρ
    exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv
      (sub_ne_zero.mpr (hcZ ρ hρ)))
  have hcd2 : ContDiffAt ℂ ⊤ (fun s => -(deriv G s / G s)) c :=
    (hDG c (mem_closedBall_self (by norm_num))).neg.contDiffAt
  rw [fejerMean_congr m hev, fejerMean_add m hcd1 hcd2, fejerMean_neg,
    fejerMean_sum m Z (f := fun ρ s => (-(n ρ : ℂ)) * (s - ρ)⁻¹) (fun ρ hρ => contDiffAt_const.mul
      ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr (hcZ ρ hρ))))]
  have hterm : ∀ ρ ∈ Z, (fejerMean m (fun s => (-(n ρ : ℂ)) * (s - ρ)⁻¹) c).re ≤
      (n ρ : ℝ) / 3 := by
    intro ρ hρ
    rw [fejerMean_const_mul, fejerMean_inv_sub m (hcZ ρ hρ)]
    have hw : ‖(3 / 2 : ℂ) / (c - ρ)‖ ≤ 1 := by
      rw [norm_div]
      have h1 := hz ρ ((hZmem ρ).mp hρ).1 ((hZmem ρ).mp hρ).2
      rw [div_le_one (by linarith)]
      norm_num
      linarith
    have hre := fejerPoly_re_ge m hw
    have e : (-(n ρ : ℂ)) * ((2 / 3 : ℂ) * fejerPoly m ((3 / 2 : ℂ) / (c - ρ))) =
        ((-(n ρ : ℝ) * (2 / 3) : ℝ) : ℂ) * fejerPoly m ((3 / 2 : ℂ) / (c - ρ)) := by
      push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    have hn0 : (0 : ℝ) ≤ n ρ := Nat.cast_nonneg _
    nlinarith
  rw [Complex.add_re, Complex.re_sum, Complex.neg_re]
  have hsum : ∑ ρ ∈ Z, (fejerMean m (fun s => (-(n ρ : ℂ)) * (s - ρ)⁻¹) c).re ≤
      ((∑ ρ ∈ Z, n ρ : ℕ) : ℝ) / 3 := by
    rw [Nat.cast_sum, sum_div]
    exact sum_le_sum hterm
  have hre2 : -(fejerMean m (fun s => deriv G s / G s) c).re ≤ 4 * (320 * Λ) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hFG)
  linarith
