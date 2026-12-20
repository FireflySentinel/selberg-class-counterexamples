module

public import SelbergOrthogonality.Positive.MInv
public import SelbergOrthogonality.NearOne.InverseOps

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Metric
open scoped ComplexConjugate Topology

namespace Selberg.Positive

def GRk (d k : ℕ) (s : ℂ) : ℂ := (-s) ^ k * GR d s

theorem norm_line_le {σ b : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ b) (t : ℝ) :
    ‖line σ t‖ ≤ (1 + b) * (1 + |t|) := by
  have h1 : ‖line σ t‖ ≤ σ + |t| := by
    unfold line
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hσ0]
  have hb : 0 ≤ b := hσ0.trans hσ
  nlinarith [abs_nonneg t]

theorem GRk_lineDecay {d : ℕ} (hd : 3 ≤ d) (k : ℕ) : LineDecay (GRk d k) := by
  refine ⟨?_, fun a b ha hab hb => ?_⟩
  · exact ((differentiable_id.neg.pow k).differentiableOn).mul (GR_mtg hd).diff
  obtain ⟨c0, C0, -, hC0, hG⟩ := (GR_mtg hd).bounds ha hab hb
  obtain ⟨Cd, hCd, hdk⟩ := exp_decay_le (a := π * ((d : ℝ) / 2) / 2)
    (p := (d : ℝ) / 2 * b + -((d : ℝ) / 2) + k) (by positivity)
  have hb0 : 0 ≤ b := ha.le.trans hab
  refine ⟨(1 + b) ^ k * C0 * Cd, by positivity, fun σ hσ t => ?_⟩
  have h1 := (hG σ hσ t).2
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hl := norm_line_le (ha.le.trans hσ.1) hσ.2 t
  have h2 : (1 + |t|) ^ k * (1 + |t|) ^ ((d : ℝ) / 2 * σ + -((d : ℝ) / 2)) ≤
      (1 + |t|) ^ ((d : ℝ) / 2 * b + -((d : ℝ) / 2) + k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by nlinarith [hσ.2])
  have h3 := hdk t
  rw [show π * ((d : ℝ) / 2) / 2 * |t| = π * ((d : ℝ) / 2) * |t| / 2 by ring] at h3
  unfold GRk
  rw [norm_mul, norm_pow, norm_neg]
  calc ‖line σ t‖ ^ k * ‖GR d (line σ t)‖
      ≤ ((1 + b) * (1 + |t|)) ^ k * (C0 * ((1 + |t|) ^ ((d : ℝ) / 2 * σ + -((d : ℝ) / 2)) *
          Real.exp (-(π * ((d : ℝ) / 2) * |t| / 2)))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl k) h1 (norm_nonneg _) (by positivity)
    _ = (1 + b) ^ k * C0 * (((1 + |t|) ^ k * (1 + |t|) ^ ((d : ℝ) / 2 * σ + -((d : ℝ) / 2))) *
          Real.exp (-(π * ((d : ℝ) / 2) * |t| / 2))) := by rw [mul_pow]; ring
    _ ≤ (1 + b) ^ k * C0 * ((1 + |t|) ^ ((d : ℝ) / 2 * b + -((d : ℝ) / 2) + k) *
          Real.exp (-(π * ((d : ℝ) / 2) * |t| / 2))) := by gcongr
    _ ≤ (1 + b) ^ k * C0 * (Cd * (1 + |t|) ^ (-2 : ℝ)) := by gcongr
    _ = _ := by ring

def PhiK (d k : ℕ) (x : ℝ) : ℂ := mellinInv 1 (GRk d k) x

theorem mellinInv_neg (σ : ℝ) (F : ℂ → ℂ) (x : ℝ) :
    mellinInv σ (fun s => -F s) x = -mellinInv σ F x := by
  simp only [mellinInv, smul_neg, integral_neg]

theorem PhiK_hasDerivAt {d : ℕ} (hd : 3 ≤ d) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (PhiK d k) ((x : ℂ)⁻¹ * PhiK d (k + 1) x) x := by
  have hD := GRk_lineDecay hd k
  have hD1 := GRk_lineDecay hd (k + 1)
  have e : (fun s => s * GRk d k s) = fun s => -GRk d (k + 1) s := by
    funext s; unfold GRk; ring
  have hF' : Integrable fun t : ℝ => line 1 t * GRk d k (line 1 t) := by
    refine (hD1.integrable one_pos (by norm_num)).neg.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.neg_apply]
    unfold GRk
    ring
  have h := mellinInv_hasDerivAt one_pos (hD.integrable one_pos (by norm_num)) hF' hx
  rw [e, mellinInv_neg] at h
  refine h.congr_deriv ?_
  rw [neg_mul_neg]
  rfl

theorem PhiK_continuousOn {d : ℕ} (hd : 3 ≤ d) (k : ℕ) : ContinuousOn (PhiK d k) (Ioi 0) :=
  (GRk_lineDecay hd k).continuousOn

theorem PhiK_bound {d : ℕ} (hd : 3 ≤ d) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖PhiK d k x‖ ≤ C * x ^ (-σ) :=
  (GRk_lineDecay hd k).bound hσ hσ'

theorem PhiK_zero (d : ℕ) (x : ℝ) : PhiK d 0 x = PhiC d x := by
  have : GRk d 0 = GR d := funext fun s => by simp [GRk]
  rw [PhiK, this, PhiC]

def gk (d : ℕ) (Q w : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  PhiK d k (x * (w / Q)) - ((w⁻¹ : ℝ) : ℂ) * PhiK d k (x * (w⁻¹ / Q))

theorem PhiK_comp_hasDerivAt {d : ℕ} (hd : 3 ≤ d) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y => PhiK d k (y * a)) ((x : ℂ)⁻¹ * PhiK d (k + 1) (x * a)) x := by
  have h1 := PhiK_hasDerivAt hd k (mul_pos hx ha)
  have h2 : HasDerivAt (fun y : ℝ => y * a) a x := by
    simpa using (hasDerivAt_id x).mul_const a
  have h3 := h1.scomp x h2
  refine h3.congr_deriv ?_
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

theorem gk_hasDerivAt {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) (k : ℕ) {x : ℝ}
    (hx : 0 < x) : HasDerivAt (gk d Q w k) ((x : ℂ)⁻¹ * gk d Q w (k + 1) x) x := by
  have h1 := PhiK_comp_hasDerivAt hd k (a := w / Q) (by positivity) hx
  have h2 := PhiK_comp_hasDerivAt hd k (a := w⁻¹ / Q) (by positivity) hx
  have h3 := h1.sub (h2.const_mul ((w⁻¹ : ℝ) : ℂ))
  refine h3.congr_deriv ?_
  unfold gk
  ring

theorem gk_continuousOn {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) (k : ℕ) :
    ContinuousOn (gk d Q w k) (Ioi 0) := by
  have hc : ∀ a : ℝ, 0 < a → ContinuousOn (fun y => PhiK d k (y * a)) (Ioi 0) := by
    intro a ha
    exact (PhiK_continuousOn hd k).comp (continuous_id.mul continuous_const).continuousOn
      fun y hy => mul_pos hy ha
  exact (hc _ (by positivity)).sub (continuousOn_const.mul (hc _ (by positivity)))

theorem gk_bound {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) (k : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 < v → ‖gk d Q w k v‖ ≤ C * v ^ (-σ) := by
  obtain ⟨K, hK, hb⟩ := PhiK_bound hd k hσ hσ'
  have ha : 0 < w / Q := by positivity
  have hb' : 0 < w⁻¹ / Q := by positivity
  refine ⟨K * (w / Q) ^ (-σ) + w⁻¹ * (K * (w⁻¹ / Q) ^ (-σ)), by positivity, fun v hv => ?_⟩
  unfold gk
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e1 := hb _ (mul_pos hv ha)
  have e2 := hb _ (mul_pos hv hb')
  rw [Real.mul_rpow hv.le ha.le] at e1
  rw [Real.mul_rpow hv.le hb'.le] at e2
  have hw0 : 0 ≤ w⁻¹ := by positivity
  calc ‖PhiK d k (v * (w / Q))‖ + w⁻¹ * ‖PhiK d k (v * (w⁻¹ / Q))‖
      ≤ K * (v ^ (-σ) * (w / Q) ^ (-σ)) + w⁻¹ * (K * (v ^ (-σ) * (w⁻¹ / Q) ^ (-σ))) := by
        gcongr
    _ = _ := by ring

theorem weighted_gk {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) (k : ℕ)
    {h : ℝ → ℂ} (heq : ∀ v, 0 < v → h v = gk d Q w k v) {γ β : ℝ} (hγ : 0 < γ)
    (hγ' : γ ≤ 3 / 2) (hβ : 0 < β) (hβ' : β ≤ 3 / 2) :
    ∃ C : ℝ, NearOne.Weighted h γ β C ∧ ∀ v, 0 < v → NearOne.xD h v = gk d Q w (k + 1) v := by
  have hev : ∀ v : ℝ, 0 < v → h =ᶠ[𝓝 v] gk d Q w k := fun v hv =>
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (show v ∈ Ioi (0 : ℝ) from hv))
      fun y hy => heq y hy
  have hder : ∀ v : ℝ, 0 < v → HasDerivAt h ((v : ℂ)⁻¹ * gk d Q w (k + 1) v) v := fun v hv =>
    (gk_hasDerivAt hd hQ hw k hv).congr_of_eventuallyEq (hev v hv)
  have hxD : ∀ v : ℝ, 0 < v → NearOne.xD h v = gk d Q w (k + 1) v := by
    intro v hv
    rw [NearOne.xD, (hder v hv).deriv]
    have : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    field_simp
  obtain ⟨C1, hC1, b1⟩ := gk_bound hd hQ hw k hγ hγ'
  obtain ⟨C2, hC2, b2⟩ := gk_bound hd hQ hw k hβ hβ'
  obtain ⟨C3, hC3, b3⟩ := gk_bound hd hQ hw (k + 1) hγ hγ'
  obtain ⟨C4, hC4, b4⟩ := gk_bound hd hQ hw (k + 1) hβ hβ'
  refine ⟨C1 + C2 + (C3 + C4), ⟨fun v hv => (hder v hv).differentiableAt, ?_, fun v hv => ?_,
    fun v hv => ?_⟩, hxD⟩
  · have hc : ContinuousOn (fun v : ℝ => (v : ℂ)⁻¹ * gk d Q w (k + 1) v) (Ioi 0) :=
      (Complex.continuous_ofReal.continuousOn.inv₀ fun v hv =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt hv)).mul (gk_continuousOn hd hQ hw (k + 1))
    exact hc.congr fun v hv => (hder v hv).deriv
  · rw [heq v hv]
    have := NearOne.two_bounds_min (b1 v hv) (b2 v hv) hC1 hC2 (by positivity) (by positivity)
    have hm : 0 ≤ min (v ^ (-γ)) (v ^ (-β)) := le_min (by positivity) (by positivity)
    nlinarith
  · rw [hxD v hv]
    have := NearOne.two_bounds_min (b3 v hv) (b4 v hv) hC3 hC4 (by positivity) (by positivity)
    have hm : 0 ≤ min (v ^ (-γ)) (v ^ (-β)) := le_min (by positivity) (by positivity)
    nlinarith

def ftest (d : ℕ) (Q w : ℝ) (x : ℝ) : ℝ := Phi d (x * (w / Q)) - w⁻¹ * Phi d (x * (w⁻¹ / Q))

theorem ftest_eq {d : ℕ} {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {v : ℝ} (hv : 0 < v) :
    (ftest d Q w v : ℂ) = gk d Q w 0 v := by
  unfold ftest gk
  push_cast
  rw [Phi_ofReal d (by positivity), Phi_ofReal d (by positivity), PhiK_zero, PhiK_zero]

theorem ftest_weighted {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {γ β : ℝ}
    (hγ : 0 < γ) (hγ' : γ ≤ 3 / 2) (hβ : 0 < β) (hβ' : β ≤ 3 / 2) :
    ∃ C C' : ℝ, NearOne.Weighted (fun x => (ftest d Q w x : ℂ)) γ β C ∧
      NearOne.Weighted (NearOne.xD fun x => (ftest d Q w x : ℂ)) γ β C' := by
  obtain ⟨C, h1, hx1⟩ := weighted_gk hd hQ hw 0 (fun v hv => ftest_eq hQ hw hv) hγ hγ' hβ hβ'
  obtain ⟨C', h2, -⟩ := weighted_gk hd hQ hw 1 hx1 hγ hγ' hβ hβ'
  exact ⟨C, C', h1, h2⟩

end Selberg.Positive
