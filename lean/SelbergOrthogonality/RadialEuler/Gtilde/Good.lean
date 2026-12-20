module

public import SelbergOrthogonality.RadialEuler.Densities

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Selberg.RadialEuler.GtildeAux

variable {D : ℝ}

def GoodDens (D : ℝ) (u : ℝ → ℝ) (L : ℂ → ℂ) : Prop :=
  ContinuousOn u (Ici 0) ∧ (∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → |u r| ≤ M) ∧ SymmetricDens D u ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D u t) (Ioi 0) ∧
        mellinTheta D (thetaDens D u) s = L s

def mellinKer (D σ t : ℝ) : ℝ := if t ≤ 1 then t ^ (D * σ - 1) else t ^ (D * σ - 1 - D)

theorem omegaD_nonneg (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ omegaD D r := by
  unfold omegaD
  have := Real.Gamma_pos_of_pos hD
  positivity

theorem thetaIntegrand_integrableOn (hD : 0 < D) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    {M : ℝ} (hM : ∀ r, 0 ≤ r → |u r| ≤ M) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => Real.exp (-(Real.pi * t * r ^ 2)) * u r * omegaD D r) (Ioi 0) := by
  have hb : 0 < Real.pi * t := by positivity
  have hg := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2 * D - 1) (by linarith)
  refine (hg.const_mul (M * (2 * Real.pi ^ D / Real.Gamma D))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hu' : ContinuousOn u (Ioi 0) := hu.mono Ioi_subset_Ici_self
    have hr : ContinuousOn (fun r : ℝ => r ^ (2 * D - 1)) (Ioi 0) := fun r hr =>
      (Real.continuousAt_rpow_const r _ (Or.inl (ne_of_gt hr))).continuousWithinAt
    have he : Continuous fun r : ℝ => Real.exp (-(Real.pi * t * r ^ 2)) := by fun_prop
    unfold omegaD
    exact (he.continuousOn.mul hu').mul (continuousOn_const.mul hr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have hω := omegaD_nonneg hD hr0
    have he := Real.exp_pos (-(Real.pi * t * r ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg hω]
    have h1 : Real.exp (-(Real.pi * t * r ^ 2)) * |u r| * omegaD D r ≤
        Real.exp (-(Real.pi * t * r ^ 2)) * M * omegaD D r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM r hr0) he.le) hω
    refine h1.trans (le_of_eq ?_)
    unfold omegaD
    rw [show -(Real.pi * t * r ^ 2) = -(Real.pi * t) * r ^ 2 by ring]
    ring

theorem thetaDens_add (hD : 0 < D) {u v : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |u r| ≤ M) (hv : ContinuousOn v (Ici 0)) {M' : ℝ}
    (hM' : ∀ r, 0 ≤ r → |v r| ≤ M') {t : ℝ} (ht : 0 < t) :
    thetaDens D (fun r => u r + v r) t = thetaDens D u t + thetaDens D v t := by
  unfold thetaDens
  rw [← integral_add (thetaIntegrand_integrableOn hD hu hM ht)
    (thetaIntegrand_integrableOn hD hv hM' ht)]
  congr 1
  ext r
  ring

theorem thetaDens_const_mul (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    thetaDens D (fun r => c * u r) t = c * thetaDens D u t := by
  unfold thetaDens
  rw [← integral_const_mul]
  congr 1
  ext r
  ring

theorem GoodDens.zero : GoodDens D (fun _ => 0) (fun _ => 0) := by
  have hθ : ∀ t, thetaDens D (fun _ => (0 : ℝ)) t = 0 := fun t => by simp [thetaDens]
  refine ⟨continuousOn_const, ⟨0, fun r _ => by simp⟩, fun t _ => by simp [hθ],
    fun s _ _ => ⟨?_, ?_⟩⟩
  · simp only [hθ, Complex.ofReal_zero, mul_zero]
    exact integrableOn_zero
  · simp [mellinTheta, hθ]

theorem GoodDens.add (hD : 0 < D) {u v : ℝ → ℝ} {L L' : ℂ → ℂ} (hu : GoodDens D u L)
    (hv : GoodDens D v L') : GoodDens D (fun r => u r + v r) (fun s => L s + L' s) := by
  obtain ⟨huc, ⟨M, hM⟩, hus, hum⟩ := hu
  obtain ⟨hvc, ⟨M', hM'⟩, hvs, hvm⟩ := hv
  have hθ : ∀ t, 0 < t →
      thetaDens D (fun r => u r + v r) t = thetaDens D u t + thetaDens D v t :=
    fun t ht => thetaDens_add hD huc hM hvc hM' ht
  refine ⟨huc.add hvc,
    ⟨M + M', fun r hr => (abs_add_le _ _).trans (add_le_add (hM r hr) (hM' r hr))⟩, ?_, ?_⟩
  · intro t ht
    rw [hθ t ht, hθ t⁻¹ (inv_pos.mpr ht), hus t ht, hvs t ht]
    ring
  · intro s h0 h1
    obtain ⟨hi1, he1⟩ := hum s h0 h1
    obtain ⟨hi2, he2⟩ := hvm s h0 h1
    have heq : EqOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D u t +
        (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D v t)
        (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (fun r => u r + v r) t)
        (Ioi 0) := by
      intro t ht
      simp only
      rw [hθ t ht]
      push_cast
      ring
    refine ⟨(hi1.add hi2).congr_fun heq measurableSet_Ioi, ?_⟩
    show _ = L s + L' s
    rw [← he1, ← he2]
    unfold mellinTheta
    rw [← integral_add hi1 hi2]
    exact (setIntegral_congr_fun measurableSet_Ioi heq).symm

theorem GoodDens.const_mul (c : ℝ) {u : ℝ → ℝ} {L : ℂ → ℂ} (hu : GoodDens D u L) :
    GoodDens D (fun r => c * u r) (fun s => (c : ℂ) * L s) := by
  obtain ⟨huc, ⟨M, hM⟩, hus, hum⟩ := hu
  refine ⟨continuousOn_const.mul huc, ⟨|c| * M, fun r hr => ?_⟩, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM r hr) (abs_nonneg c)
  · intro t ht
    rw [thetaDens_const_mul, thetaDens_const_mul, hus t ht]
    ring
  · intro s h0 h1
    obtain ⟨hi, he⟩ := hum s h0 h1
    have heq : (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (fun r => c * u r) t) =
        fun t : ℝ => (c : ℂ) * ((t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D u t) := by
      ext t
      rw [thetaDens_const_mul]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hi.const_mul _
    · show _ = (c : ℂ) * L s
      rw [← he]
      unfold mellinTheta
      rw [heq, integral_const_mul]

theorem GoodDens.sum (hD : 0 < D) {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {L : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, GoodDens D (f i) (L i)) :
    GoodDens D (fun r => ∑ i ∈ s, f i r) (fun z => ∑ i ∈ s, L i z) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact GoodDens.zero
  | @insert a s ha ih =>
    intro h
    simp only [Finset.sum_insert ha]
    exact GoodDens.add hD (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem GoodDens.ite (p : Prop) [Decidable p] {u : ℝ → ℝ} {L : ℂ → ℂ} (hu : GoodDens D u L) :
    GoodDens D (fun r => if p then u r else 0) (fun z => if p then L z else 0) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact hu
  · simp only [hp, ↓reduceIte]
    exact GoodDens.zero

theorem thetaDens_abs_le (hD : 0 < D) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |u r| ≤ M) (hs : SymmetricDens D u) {t : ℝ} (ht : 0 < t) :
    |thetaDens D u t| ≤ M * (if t ≤ 1 then 1 else t ^ (-D)) := by
  split_ifs with h1
  · rw [hs t ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    have hb := thetaDens_bound hD hu hM (inv_pos.mpr ht)
    have hp : 0 < t ^ (-D) := Real.rpow_pos_of_pos ht _
    calc t ^ (-D) * |thetaDens D u t⁻¹| ≤ t ^ (-D) * (M * t⁻¹ ^ (-D)) :=
          mul_le_mul_of_nonneg_left hb hp.le
      _ = M * (t ^ (-D) * (t ^ (-D))⁻¹) := by rw [Real.inv_rpow ht.le]; ring
      _ = M * 1 := by rw [mul_inv_cancel₀ hp.ne']
  · exact thetaDens_bound hD hu hM ht

theorem mellinKer_integrableOn (hD : 0 < D) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (mellinKer D σ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have : IntegrableOn (fun t : ℝ => t ^ (D * σ - 1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by nlinarith [mul_pos hD h0])
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp [mellinKer, ht.2]
  · have : IntegrableOn (fun t : ℝ => t ^ (D * σ - 1 - D)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by nlinarith [mul_pos hD (sub_pos.mpr h1)]) zero_lt_one
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [mellinKer, not_le.mpr (show (1 : ℝ) < t from ht)]

theorem mellinIntegrand_norm_le (hD : 0 < D) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |u r| ≤ M) (hs : SymmetricDens D u) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ ((D : ℂ) * s - 1) * (thetaDens D u t : ℂ)‖ ≤ M * mellinKer D s.re t := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs]
  have hre : ((D : ℂ) * s - 1).re = D * s.re - 1 := by simp
  rw [hre]
  have hb := thetaDens_abs_le hD hu hM hs ht
  have hp : 0 ≤ t ^ (D * s.re - 1) := Real.rpow_nonneg ht.le _
  unfold mellinKer
  split_ifs at hb ⊢ with h1
  · calc t ^ (D * s.re - 1) * |thetaDens D u t| ≤ t ^ (D * s.re - 1) * (M * 1) :=
          mul_le_mul_of_nonneg_left hb hp
      _ = M * t ^ (D * s.re - 1) := by ring
  · calc t ^ (D * s.re - 1) * |thetaDens D u t| ≤ t ^ (D * s.re - 1) * (M * t ^ (-D)) :=
          mul_le_mul_of_nonneg_left hb hp
      _ = M * (t ^ (D * s.re - 1) * t ^ (-D)) := by ring
      _ = M * t ^ (D * s.re - 1 - D) := by
          rw [← Real.rpow_add ht, show D * s.re - 1 + -D = D * s.re - 1 - D by ring]

theorem GoodDens.tsum (hD : 0 < D) {u : ℕ → ℝ → ℝ} {L : ℕ → ℂ → ℂ} {M : ℕ → ℝ}
    (hu : ∀ k, GoodDens D (u k) (L k)) (hM : ∀ k r, 0 ≤ r → |u k r| ≤ M k)
    (hMs : Summable M) : GoodDens D (fun r => ∑' k, u k r) (fun z => ∑' k, L k z) := by
  have hc : ∀ k, ContinuousOn (u k) (Ici 0) := fun k => (hu k).1
  have hsym : ∀ k, SymmetricDens D (u k) := fun k => (hu k).2.2.1
  have hθ : ∀ t, 0 < t →
      thetaDens D (fun r => ∑' k, u k r) t = ∑' k, thetaDens D (u k) t := by
    intro t ht
    have h1 := thetaIntegrand_integrableOn hD (u := fun _ => 1) continuousOn_const
      (M := 1) (fun _ _ => by simp) ht
    have hint : ∀ k, Integrable (fun r => Real.exp (-(Real.pi * t * r ^ 2)) * u k r * omegaD D r)
        (volume.restrict (Ioi 0)) := fun k => thetaIntegrand_integrableOn hD (hc k) (hM k) ht
    have hsum : Summable fun k =>
        ∫ r in Ioi 0, ‖Real.exp (-(Real.pi * t * r ^ 2)) * u k r * omegaD D r‖ := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun r => norm_nonneg _)
        (fun k => ?_)
        (hMs.mul_right (∫ r in Ioi 0, Real.exp (-(Real.pi * t * r ^ 2)) * 1 * omegaD D r))
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint k).norm (h1.const_mul (M k)) measurableSet_Ioi
        (fun r hr => ?_)
      have hr0 : 0 ≤ r := le_of_lt hr
      have hω := omegaD_nonneg hD hr0
      have he := Real.exp_pos (-(Real.pi * t * r ^ 2))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg hω]
      have h2 : Real.exp (-(Real.pi * t * r ^ 2)) * |u k r| * omegaD D r ≤
          Real.exp (-(Real.pi * t * r ^ 2)) * M k * omegaD D r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM k r hr0) he.le) hω
      linarith [show M k * (Real.exp (-(Real.pi * t * r ^ 2)) * 1 * omegaD D r) =
        Real.exp (-(Real.pi * t * r ^ 2)) * M k * omegaD D r by ring]
    have key := integral_tsum_of_summable_integral_norm hint hsum
    unfold thetaDens
    rw [key]
    congr 1
    ext r
    rw [tsum_mul_right, tsum_mul_left]
  have hsymm : SymmetricDens D (fun r => ∑' k, u k r) := by
    intro t ht
    rw [hθ t ht, hθ t⁻¹ (inv_pos.mpr ht), ← tsum_mul_left]
    exact tsum_congr fun k => hsym k t ht
  refine ⟨continuousOn_tsum hc hMs (fun k r hr => by rw [Real.norm_eq_abs]; exact hM k r hr),
    ⟨∑' k, M k, fun r hr => ?_⟩, hsymm, ?_⟩
  · have := tsum_of_norm_bounded hMs.hasSum
      (fun k => (by rw [Real.norm_eq_abs]; exact hM k r hr : ‖u k r‖ ≤ M k))
    rwa [Real.norm_eq_abs] at this
  · intro s h0 h1
    have hGi : ∀ k, Integrable (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t)
        (volume.restrict (Ioi 0)) := fun k => ((hu k).2.2.2 s h0 h1).1
    have hker := mellinKer_integrableOn hD h0 h1
    have hGb : ∀ k, ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
        ‖(t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t‖ ≤ M k * mellinKer D s.re t :=
      fun k t ht => mellinIntegrand_norm_le hD (hc k) (hM k) (hsym k) s ht
    have hGs : Summable fun k =>
        ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t‖ := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
        (fun k => ?_) (hMs.mul_right (∫ t in Ioi 0, mellinKer D s.re t))
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hGi k).norm (hker.const_mul (M k)) measurableSet_Ioi (hGb k)
    have heq : EqOn
        (fun t : ℝ => ∑' k, (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t)
        (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (fun r => ∑' k, u k r) t)
        (Ioi 0) := by
      intro t ht
      simp only
      rw [hθ t ht, Complex.ofReal_tsum, tsum_mul_left]
    have hsumm : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
        Summable fun k => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t :=
      fun t ht => Summable.of_norm_bounded (hMs.mul_right (mellinKer D s.re t))
        (fun k => hGb k t ht)
    have hint : IntegrableOn
        (fun t : ℝ => ∑' k, (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t) (Ioi 0) := by
      refine Integrable.mono' (hker.const_mul (∑' k, M k)) ?_ ?_
      · refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun n (t : ℝ) => ∑ k ∈ Finset.range n,
            (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (u k) t) (fun n => ?_) ?_
        · exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hGi k).1
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hsumm t ht).hasSum.tendsto_sum_nat
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have := tsum_of_norm_bounded (hMs.mul_right (mellinKer D s.re t)).hasSum
          (fun k => hGb k t ht)
        rwa [tsum_mul_right] at this
    refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
    unfold mellinTheta
    rw [← setIntegral_congr_fun measurableSet_Ioi heq,
      ← integral_tsum_of_summable_integral_norm hGi hGs]
    exact tsum_congr fun k => ((hu k).2.2.2 s h0 h1).2

theorem GoodDens.congr_L {u : ℝ → ℝ} {L L' : ℂ → ℂ} (hu : GoodDens D u L) (h : ∀ s, L s = L' s) :
    GoodDens D u L' := by
  have : L = L' := funext h
  subst this
  exact hu

theorem goodDens_hDens {cW ϑ : ℝ} (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) : GoodDens D (hDens D cW ϑ y) (fun s => mainH D cW ϑ s * (pY y s + pY (-y) s)) := by
  refine ⟨hDens_continuousOn hD hcW hϑ0 hϑ1 y, ?_, hDens_symmetric hD hcW hϑ0 hϑ1 y,
    fun _ h0 h1 => hDens_mellin hD hcW hϑ0 hϑ1 y h0 h1⟩
  obtain ⟨C, hC⟩ := hDens_weighted hD hcW hϑ0 hϑ1 (ξ := 1) one_pos le_rfl
  refine ⟨C, fun r hr => ?_⟩
  have h := hC y r hr
  rw [Real.rpow_one, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one] at h
  nlinarith [abs_nonneg (hDens D cW ϑ y r)]

theorem goodDens_gDens {cW ϑ : ℝ} (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    GoodDens D (gDens D cW ϑ) (mainH D cW ϑ) :=
  ⟨gDens_continuousOn hD hcW hϑ0 hϑ1, gDens_bound hD hcW hϑ0 hϑ1, gDens_symmetric hD hcW hϑ0 hϑ1,
    fun _ h0 h1 => gDens_mellin hD hcW hϑ0 hϑ1 h0 h1⟩

end Selberg.RadialEuler.GtildeAux
