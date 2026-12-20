module

public import SelbergOrthogonality.Positive.WeakJ
public import SelbergOrthogonality.Positive.GFtest
public import SelbergOrthogonality.Positive.R0Rho

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Polynomial
open scoped Topology ComplexConjugate

namespace Selberg.Positive

section Conv

variable {Z N : ℝ} {f f' : ℝ → ℝ}

theorem TestFn.nat_zero (hf : TestFn Z N f f') (hZ : 0 < Z) {n : ℕ} (hn : 4 * Z < n ∨ n = 0) :
    f n = 0 := by
  rcases hn with h | rfl
  · exact hf.supp _ (Or.inr h)
  · exact hf.supp _ (Or.inl (by simpa using hZ))

theorem conv_test {A B : ArithmeticFunction ℂ} (hAim : ∀ n, (A n).im = 0)
    (hBim : ∀ n, (B n).im = 0) (hf : TestFn Z N f f') (hZ : 0 < Z) :
    Summable (fun n : ℕ => (B n).re * ∑' m : ℕ, (A m).re * f (m * n)) ∧
      ∑' n : ℕ, ((A * B) n).re * f n = ∑' n : ℕ, (B n).re * ∑' m : ℕ, (A m).re * f (m * n) := by
  set F : ℕ → ℂ := fun n => ((f n : ℝ) : ℂ) with hFdef
  have hG : Summable (fun p : ℕ × ℕ => A p.1 * B p.2 * F (p.1 * p.2)) := by
    refine summable_of_ne_finset_zero
      (s := Finset.range (⌊4 * Z⌋₊ + 1) ×ˢ Finset.range (⌊4 * Z⌋₊ + 1)) fun p hp => ?_
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rcases Nat.eq_zero_or_pos (p.1 * p.2) with h0 | hpos
    · simp only [hFdef, h0, hf.nat_zero hZ (Or.inr rfl), Complex.ofReal_zero, mul_zero]
    have h1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
    have h2 : 1 ≤ p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
    have hle : ⌊4 * Z⌋₊ + 1 ≤ p.1 * p.2 := by
      rcases hp with h | h
      · exact h.trans (Nat.le_mul_of_pos_right _ h2)
      · exact h.trans (Nat.le_mul_of_pos_left _ h1)
    have hlt : 4 * Z < ((p.1 * p.2 : ℕ) : ℝ) := by
      calc 4 * Z < ((⌊4 * Z⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
        _ ≤ _ := by exact_mod_cast hle
    simp only [hFdef, hf.nat_zero hZ (Or.inl hlt), Complex.ofReal_zero, mul_zero]
  obtain ⟨hsC, hHC⟩ := conv_tsum A B F hG
  have hcast : ∀ n : ℕ, (((B n).re * ∑' m : ℕ, (A m).re * f (m * n) : ℝ) : ℂ) =
      B n * ∑' m : ℕ, A m * F (m * n) := by
    intro n
    rw [Complex.ofReal_mul, re_cast (hBim n), Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun m => ?_
    rw [Complex.ofReal_mul, re_cast (hAim m)]
    simp only [hFdef, Nat.cast_mul]
  have hSs : Summable (fun n : ℕ => (B n).re * ∑' m : ℕ, (A m).re * f (m * n)) := by
    rw [← Complex.summable_ofReal]
    exact hsC.congr fun n => (hcast n).symm
  refine ⟨hSs, ?_⟩
  have hre := ((Complex.hasSum_iff _ _).mp hHC).1
  have e1 : ∀ n : ℕ, ((A * B) n * F n).re = ((A * B) n).re * f n := fun n => by
    simp only [hFdef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [e1] at hre
  rw [hre.tsum_eq, ← tsum_congr hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem int_rho_test {k : ℕ} {Rp : ℝ[X]} (hRp : Rp.degree < k) {ρA : ℝ → ℝ}
    (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t)) (hf : TestFn Z N f f') (hZ : 0 < Z)
    {n : ℕ} (hn : 0 < n) :
    ∫ m in Ioi 0, ρA m * f (m * n) = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
      (hasseDeriv j Rp).eval (-Real.log n) * ∫ x in Ioi 0, Real.log x ^ j * f x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : ∀ j : ℕ, IntegrableOn (fun x => Real.log x ^ j * f x) (Ioi 0) := fun j =>
    test_integrableOn hf hZ ((Real.continuousOn_log.mono
      fun x hx => Set.mem_compl_singleton_iff.mpr (mem_Ioi.mp hx).ne').pow j)
  have h := integral_comp_mul_left_Ioi (fun x => ρA (x / n) * f x) 0 hn0
  simp only [mul_zero, smul_eq_mul] at h
  have e1 : ∫ m in Ioi 0, ρA m * f (m * n) = ∫ x in Ioi 0, ρA (n * x / n) * f (n * x) := by
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    simp only
    rw [mul_div_cancel_left₀ _ hn0.ne', mul_comm (n : ℝ) m]
  rw [e1, h]
  congr 1
  have e2 : ∀ x ∈ Ioi (0 : ℝ), ρA (x / n) * f x = ∑ j ∈ Finset.range k,
      (hasseDeriv j Rp).eval (-Real.log n) * (Real.log x ^ j * f x) := by
    intro x hx
    rw [hρ _ (div_pos hx hn0), Real.log_div (mem_Ioi.mp hx).ne' hn0.ne', sub_eq_add_neg,
      eval_taylor_sum hRp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2,
    integral_finsetSum _ fun j _ => (hI j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem tsum_int_rho {B : ArithmeticFunction ℂ} {k : ℕ} {Rp : ℝ[X]} (hRp : Rp.degree < k)
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) {ρA : ℝ → ℝ}
    (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t)) (hf : TestFn Z N f f') (hZ : 0 < Z) :
    Summable (fun n : ℕ => (B n).re * ∫ m in Ioi 0, ρA m * f (m * n)) ∧
      ∑' n : ℕ, (B n).re * ∫ m in Ioi 0, ρA m * f (m * n) =
        ∫ x in Ioi 0, rhoF Rp B x * f x := by
  have hI : ∀ j : ℕ, IntegrableOn (fun x => Real.log x ^ j * f x) (Ioi 0) := fun j =>
    test_integrableOn hf hZ ((Real.continuousOn_log.mono
      fun x hx => Set.mem_compl_singleton_iff.mpr (mem_Ioi.mp hx).ne').pow j)
  set I : ℕ → ℝ := fun j => ∫ x in Ioi 0, Real.log x ^ j * f x with hIdef
  have e : ∀ n : ℕ, (B n).re * ∫ m in Ioi 0, ρA m * f (m * n) =
      ∑ j ∈ Finset.range k, (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) * I j := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [int_rho_test hRp hρ hf hZ hn, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hIdef, div_eq_mul_inv]; ring
  have hs : ∀ j ∈ Finset.range k, Summable (fun n : ℕ =>
      (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) * I j) := fun j _ =>
    (summable_neglog B hS2 _).mul_right _
  refine ⟨(summable_sum hs).congr fun n => (e n).symm, ?_⟩
  rw [tsum_congr e, Summable.tsum_finsetSum hs]
  have e3 : ∀ x, rhoF Rp B x * f x =
      ∑ j ∈ Finset.range k, eF Rp B j * (Real.log x ^ j * f x) := fun x => by
    rw [rhoF_poly hRp hS2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e3]
  rw [integral_finsetSum _ fun j _ => (hI j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_right, integral_const_mul]
  rfl

theorem muInt_conv {A B : ArithmeticFunction ℂ} (hAim : ∀ n, (A n).im = 0)
    (hBim : ∀ n, (B n).im = 0) {k : ℕ} {Rp : ℝ[X]} (hRp : Rp.degree < k)
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) {ρA : ℝ → ℝ}
    (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t)) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (hf : TestFn Z N f f') (hZ : 0 < Z) :
    muInt (fun m => ((A * B) m).re) (fun x => rhoF Rp B x + g x) f =
      ∑' n : ℕ, (B n).re * SB (NearOne.cRe A) ρA f n - ∫ x in Ioi 0, g x * f x := by
  obtain ⟨hs1, e1⟩ := conv_test hAim hBim hf hZ
  obtain ⟨hs2, e2⟩ := tsum_int_rho hRp hS2 hρ hf hZ
  have hSB : ∀ n : ℕ, (B n).re * SB (NearOne.cRe A) ρA f n =
      (B n).re * ∑' m : ℕ, (A m).re * f (m * n) -
        (B n).re * ∫ m in Ioi 0, ρA m * f (m * n) := fun n => by
    rw [SB, mul_sub]
    rfl
  rw [tsum_congr hSB, hs1.tsum_sub hs2, ← e1, e2]
  unfold muInt
  have e4 : (fun x => (rhoF Rp B x + g x) * f x) = fun x => rhoF Rp B x * f x + g x * f x :=
    funext fun x => add_mul _ _ _
  rw [e4, integral_add (test_integrableOn hf hZ (rhoF_continuousOn hRp hS2))
    (test_integrableOn hf hZ hg)]
  ring

theorem hconv_of {A B : ArithmeticFunction ℂ} (hAim : ∀ n, (A n).im = 0)
    (hBim : ∀ n, (B n).im = 0) {k : ℕ} {Rp : ℝ[X]} (hRp : Rp.degree < k)
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) {ρA : ℝ → ℝ}
    (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t)) {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ}
    (hQ : 0 < Q) (hτ0 : 0 ≤ τ) (V : Sp τ →L[ℝ] ℝ)
    (hV : ∀ (f : ℝ → ℝ) (hf : SpOK τ f), V (Sp.mk f hf) = ∫ x in Ioi 0, Vfun d Q τ x * f x)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∀ Z N : ℝ, L₀ ≤ Z → ∀ f f' : ℝ → ℝ, TestFn Z N f f' → ∀ hfS : SpOK τ f,
      muInt (fun m => ((A * B) m).re) (fun x => rhoF Rp B x + Vfun d Q τ x) f =
        ∑' n : ℕ, (B n).re * SB (NearOne.cRe A) ρA f n - V (Sp.mk f hfS) := by
  intro Z N hZ f f' hf hfS
  rw [hV f hfS]
  exact muInt_conv hAim hBim hRp hS2 hρ (Vfun_continuousOn hd hQ hτ0) hf (hL₀.trans_le hZ)

end Conv

section Inverse

variable {Z N : ℝ} {f f' : ℝ → ℝ}

theorem weighted_bound {M : ℝ} (hZ : 0 < Z) {h : ℝ → ℂ}
    (h0 : ∀ v, 0 < v → v < Z ∨ 4 * Z < v → h v = 0)
    (hM : ∀ v, Z ≤ v → v ≤ 4 * Z → ‖h v‖ ≤ M) :
    ∀ v, 0 < v → ‖h v‖ ≤ max M 0 / min 1 ((4 * Z) ^ (-(3 / 2 : ℝ))) *
      min (v ^ (-(0 : ℝ))) (v ^ (-(3 / 2 : ℝ))) := by
  have hm0 : 0 < min 1 ((4 * Z) ^ (-(3 / 2 : ℝ))) :=
    lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)
  intro v hv
  have hmv : 0 ≤ min (v ^ (-(0 : ℝ))) (v ^ (-(3 / 2 : ℝ))) := le_min (by positivity) (by positivity)
  have hC : 0 ≤ max M 0 / min 1 ((4 * Z) ^ (-(3 / 2 : ℝ))) :=
    div_nonneg (le_max_right _ _) hm0.le
  by_cases hI : Z ≤ v ∧ v ≤ 4 * Z
  · have h1 : min 1 ((4 * Z) ^ (-(3 / 2 : ℝ))) ≤ min (v ^ (-(0 : ℝ))) (v ^ (-(3 / 2 : ℝ))) := by
      rw [neg_zero, Real.rpow_zero]
      exact min_le_min le_rfl (Real.rpow_le_rpow_of_nonpos hv hI.2 (by norm_num))
    calc ‖h v‖ ≤ max M 0 := (hM v hI.1 hI.2).trans (le_max_left _ _)
      _ = max M 0 / min 1 ((4 * Z) ^ (-(3 / 2 : ℝ))) * min 1 ((4 * Z) ^ (-(3 / 2 : ℝ))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC
  · have hout : v < Z ∨ 4 * Z < v := by
      by_contra hc
      exact hI ⟨not_lt.mp fun h => hc (Or.inl h), not_lt.mp fun h => hc (Or.inr h)⟩
    rw [h0 v hv hout, norm_zero]
    exact mul_nonneg hC hmv

theorem TestFn.weighted (hf : TestFn Z N f f') (hZ : 0 < Z) :
    ∃ C C' : ℝ, NearOne.Weighted (fun x => (f x : ℂ)) 0 (3 / 2) C ∧
      NearOne.Weighted (NearOne.xD fun x => (f x : ℂ)) 0 (3 / 2) C' := by
  set F : ℝ → ℂ := fun x => (f x : ℂ) with hFdef
  set D : ℝ → ℝ := deriv f with hDdef
  have hD1 : ContDiffOn ℝ 1 D (Ioi 0) := hf.cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hDc : ContinuousOn D (Ioi 0) := hD1.continuousOn
  have hD2c : ContinuousOn (deriv D) (Ioi 0) := hD1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hDd : ∀ v, 0 < v → HasDerivAt D (deriv D v) v := fun v hv =>
    ((hD1.differentiableOn (by norm_num) v hv).differentiableAt (Ioi_mem_nhds hv)).hasDerivAt
  have hfD : ∀ v, 0 < v → f' v = D v := fun v hv => (hf.hasDeriv v hv).deriv.symm
  have hF : ∀ v, 0 < v → HasDerivAt F ((D v : ℝ) : ℂ) v := fun v hv => by
    rw [← hfD v hv]
    exact (hf.hasDeriv v hv).ofReal_comp
  have hdF : ∀ v, 0 < v → deriv F v = ((D v : ℝ) : ℂ) := fun v hv => (hF v hv).deriv
  have hxF : ∀ v, 0 < v → NearOne.xD F v = ((v * D v : ℝ) : ℂ) := fun v hv => by
    rw [NearOne.xD, hdF v hv]
    push_cast
    ring
  have hxFev : ∀ v, 0 < v → NearOne.xD F =ᶠ[𝓝 v] fun x => ((x * D x : ℝ) : ℂ) := fun v hv => by
    filter_upwards [Ioi_mem_nhds hv] with x hx using hxF x hx
  have hG : ∀ v, 0 < v →
      HasDerivAt (NearOne.xD F) (((D v + v * deriv D v : ℝ)) : ℂ) v := fun v hv => by
    have h1 : HasDerivAt (fun x : ℝ => x * D x) (1 * D v + v * deriv D v) v :=
      (hasDerivAt_id' v).mul (hDd v hv)
    rw [one_mul] at h1
    exact h1.ofReal_comp.congr_of_eventuallyEq (hxFev v hv)
  have hDz : ∀ v, v < Z ∨ 4 * Z < v → D =ᶠ[𝓝 v] fun _ => (0 : ℝ) := fun v hv => by
    have := (hf.eventually_zero hv).deriv
    simpa [hDdef] using this
  have hz1 : ∀ v, 0 < v → v < Z ∨ 4 * Z < v → F v = 0 := fun v _ hv => by
    simp only [hFdef, hf.supp v hv, Complex.ofReal_zero]
  have hz2 : ∀ v, 0 < v → v < Z ∨ 4 * Z < v → NearOne.xD F v = 0 := fun v hv0 hv => by
    rw [hxF v hv0, (hDz v hv).eq_of_nhds, mul_zero, Complex.ofReal_zero]
  have hxxF : ∀ v, 0 < v → NearOne.xD (NearOne.xD F) v =
      ((v * (D v + v * deriv D v) : ℝ) : ℂ) := fun v hv => by
    rw [NearOne.xD, (hG v hv).deriv]
    push_cast
    ring
  have hz3 : ∀ v, 0 < v → v < Z ∨ 4 * Z < v → NearOne.xD (NearOne.xD F) v = 0 :=
    fun v hv0 hv => by
      rw [hxxF v hv0, (hDz v hv).eq_of_nhds, (hDz v hv).deriv_eq, deriv_const]
      simp
  have hb1 : ∀ v, Z ≤ v → v ≤ 4 * Z → ‖F v‖ ≤ N := fun v hv _ => by
    rw [hFdef, Complex.norm_real, Real.norm_eq_abs]
    exact hf.abs_le (lt_of_lt_of_le hZ hv)
  have hb2 : ∀ v, Z ≤ v → v ≤ 4 * Z → ‖NearOne.xD F v‖ ≤ N := fun v hv _ => by
    have hv0 := lt_of_lt_of_le hZ hv
    rw [hxF v hv0, Complex.norm_real, Real.norm_eq_abs, ← hfD v hv0]
    linarith [hf.bound v hv0, abs_nonneg (f v)]
  have hKc : ContinuousOn (fun v => v * (D v + v * deriv D v)) (Icc Z (4 * Z)) :=
    (continuousOn_id.mul (hDc.add (continuousOn_id.mul hD2c))).mono
      fun v hv => lt_of_lt_of_le hZ hv.1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
  have hb3 : ∀ v, Z ≤ v → v ≤ 4 * Z → ‖NearOne.xD (NearOne.xD F) v‖ ≤ M2 := fun v hv hv' => by
    rw [hxxF v (lt_of_lt_of_le hZ hv), Complex.norm_real]
    exact hM2 v ⟨hv, hv'⟩
  have hdc : ContinuousOn (deriv F) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hDc).congr fun v hv => hdF v hv
  have hdc2 : ContinuousOn (deriv (NearOne.xD F)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hDc.add (continuousOn_id.mul hD2c))).congr fun v hv => (hG v hv).deriv
  refine ⟨_, _, ⟨fun v hv => (hF v hv).differentiableAt, hdc,
    weighted_bound hZ hz1 hb1, weighted_bound hZ hz2 hb2⟩,
    ⟨fun v hv => (hG v hv).differentiableAt, hdc2,
    weighted_bound hZ hz2 fun v hv hv' => (hb2 v hv hv').trans (le_max_left N M2),
    weighted_bound hZ hz3 fun v hv hv' => (hb3 v hv hv').trans (le_max_right N M2)⟩⟩

theorem summable_test (hf : TestFn Z N f f') (c : ℕ → ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => c n * f (n * y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊4 * Z / y⌋₊ + 1)) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  have h1 : 4 * Z / y < n :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
  rw [hf.supp _ (Or.inr ((div_lt_iff₀ hy).mp h1)), mul_zero]

theorem integrable_test (hf : TestFn Z N f f') (hZ : 0 < Z) {ρ : ℝ → ℝ}
    (hρc : ContinuousOn ρ (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    Integrable (fun m => ρ m * f (m * y)) (volume.restrict (Ioi 0)) := by
  refine integrableOn_of_supp (div_pos hZ hy)
    (hρc.mul ((hf.continuous hZ).comp_continuousOn (continuousOn_id.mul continuousOn_const)))
    fun m hm => ?_
  rw [hf.supp _ ?_, mul_zero]
  rcases hm with h | h
  · exact Or.inl ((lt_div_iff₀ hy).mp h)
  · refine Or.inr ?_
    rw [← mul_div_assoc, div_lt_iff₀ hy] at h
    exact h

theorem sInt_congr_pos {c : ℕ → ℝ} {ρ φ ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ m, 0 < m → φ m = ψ m) : sInt c ρ 0 T φ = sInt c ρ 0 T ψ := by
  unfold sInt
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 := (Finset.mem_Ioc.mp hk).1
    rw [Nat.floor_zero] at hk0
    rw [h k (by exact_mod_cast hk0)]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun m hm => ?_)
    rw [Set.uIoc_of_le hT] at hm
    rw [h m hm.1]

theorem SBSA_test (hRH : _root_.RiemannHypothesis) (d ℓ e k Nz : ℕ) {δ ε₁ R₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 5) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 100) (hR₀ : 0 ≤ R₀)
    {Zs : Finset ℂ} {α : ℕ → Fin d → ℂ} (h : NearOne.AHyp d ℓ k Nz δ R₀ Zs α)
    (hα : ∀ p, NearOne.ConjClosed (α p)) (hZc : ∀ z ∈ Zs, conj z ∈ Zs)
    (hρc : ContinuousOn (NearOne.ρRe (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α))
      (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) (Ioi 0))
    (hf : TestFn Z N f f') (hZ : 0 < Z) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T => sInt (NearOne.cRe (NearOne.Bcoef d ℓ e α))
      (NearOne.ρRe (NearOne.FB k Zs (NearOne.Dinv d ℓ e k Zs α))
        (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) 0 T
      (fun m => SB (NearOne.cRe (NearOne.Acoef d ℓ e α))
        (NearOne.ρRe (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α))
          (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) f (m * x))) atTop (𝓝 (f x)) := by
  obtain ⟨C, C', hW, hW'⟩ := hf.weighted hZ
  have hinv := fun y (hy : 0 < y) => NearOne.inverse_real hRH d ℓ e k Nz hδ hδ1 hε₁ hε₁' hR₀ h
    hα hZc hW hW' le_rfl (by norm_num) (by linarith) hy
  have hid : ∀ y, 0 < y → (NearOne.Sop (NearOne.Acoef d ℓ e α)
      (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α)) (NearOne.boxL δ (R₀ + 1))
      (NearOne.boxR ε₁ (R₀ + 1)) (fun y => (f y : ℂ)) y).re =
      SB (NearOne.cRe (NearOne.Acoef d ℓ e α))
        (NearOne.ρRe (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α))
          (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) f y := by
    intro y hy
    have h1 := (hinv y hy).1
    simp only [struncR_eq] at h1
    refine tendsto_nhds_unique h1 (sInt_tendsto_SB ?_ (summable_test hf _ hy)
      (integrable_test hf hZ hρc hy))
    simp [NearOne.cRe]
  have h2 := (hinv x hx).2
  simp only [struncR_eq] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact sInt_congr_pos hT fun m hm => hid (m * x) (mul_pos hm hx)

theorem hSBSA_of (hRH : _root_.RiemannHypothesis) (d ℓ e k Nz : ℕ) {δ ε₁ R₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 5) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 100) (hR₀ : 0 ≤ R₀)
    {Zs : Finset ℂ} {α : ℕ → Fin d → ℂ} (h : NearOne.AHyp d ℓ k Nz δ R₀ Zs α)
    (hα : ∀ p, NearOne.ConjClosed (α p)) (hZc : ∀ z ∈ Zs, conj z ∈ Zs) {Rp : ℝ[X]}
    (hρ : ∀ t : ℝ, 0 < t → NearOne.ρRe (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α))
      (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1)) t = Rp.eval (Real.log t))
    {L₀ X : ℝ} (hL₀ : 0 < L₀) (hX : 0 ≤ X) :
    ∀ Z N : ℝ, L₀ ≤ Z → ∀ f f' : ℝ → ℝ, TestFn Z N f f' → ∀ x, X < x →
      Tendsto (fun T => sInt (NearOne.cRe (NearOne.Bcoef d ℓ e α))
        (NearOne.ρRe (NearOne.FB k Zs (NearOne.Dinv d ℓ e k Zs α))
          (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) 0 T
        (fun m => SB (NearOne.cRe (NearOne.Acoef d ℓ e α))
          (NearOne.ρRe (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α))
            (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) f (m * x))) atTop
        (𝓝 (f x)) := by
  intro Z N hZ f f' hf x hx
  have hρc : ContinuousOn (NearOne.ρRe (NearOne.FA k Zs (NearOne.Dcoef d ℓ e k Zs α))
      (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) (Ioi 0) :=
    (Rp.continuous.comp_continuousOn (Real.continuousOn_log.mono
      fun t ht => Set.mem_compl_singleton_iff.mpr (mem_Ioi.mp ht).ne')).congr
      fun t ht => hρ t ht
  exact SBSA_test hRH d ℓ e k Nz hδ hδ1 hε₁ hε₁' hR₀ h hα hZc hρc hf (hL₀.trans_le hZ)
    (hX.trans_lt hx)

end Inverse

end Selberg.Positive
