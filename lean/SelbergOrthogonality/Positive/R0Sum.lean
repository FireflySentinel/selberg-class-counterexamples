module

public import SelbergOrthogonality.Positive.R0Mellin
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Complex

namespace Selberg.Positive

theorem integrable_tsum_of_summable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) : Integrable (fun a => ∑' i, F i a) μ := by
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hF i).1.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hF _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, Summable fun i => F i a := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i => (hF i).1.enorm) hfin]
      with a ha
    exact (tsum_enorm_ne_top_iff_summable_norm.1 ha.ne).of_norm
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N a => ∑ i ∈ Finset.range N, F i a) (fun N => ?_) ?_, ?_⟩
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF i).1
  · filter_upwards [hae] with a ha
    exact ha.hasSum.tendsto_sum_nat
  · show ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ < ⊤
    calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
          lintegral_mono fun a => enorm_tsum_le_tsum_enorm
      _ < ⊤ := lt_top_iff_ne_top.2 hfin

theorem weight_piece0 {L₀ : ℝ} (hL₀ : 0 < L₀) : Weight (2 * L₀) (piece0 L₀) :=
  ⟨continuous_cutoff_div L₀, fun x _ => by
    rw [piece0, abs_of_nonneg (cutoff_nonneg _)]; exact cutoff_le_one _,
   fun _ hx => piece0_eq_zero hL₀ hx.le⟩

theorem weight_piece {L₀ : ℝ} (hL₀ : 0 < L₀) (j : ℕ) :
    Weight (4 * (L₀ * 2 ^ j)) (piece L₀ j) :=
  ⟨continuous_piece L₀ j, fun x hx => by
    rw [abs_of_nonneg (piece_nonneg hL₀ j hx.le)]; exact piece_le_one L₀ j x,
   fun _ hx => (piece_eq_zero hL₀ j (Or.inr hx)).1⟩

theorem weight_cut {L₀ : ℝ} (hL₀ : 0 < L₀) (N : ℕ) :
    Weight (2 * (L₀ * 2 ^ N)) (fun x => cutoff (x / (L₀ * 2 ^ N))) :=
  ⟨continuous_cutoff_div _, fun x _ => by
    rw [abs_of_nonneg (cutoff_nonneg _)]; exact cutoff_le_one _,
   fun x hx => cutoff_of_ge (by rw [le_div_iff₀ (by positivity)]; linarith)⟩

theorem muInt_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : Summable fun n : ℕ => c n * f n) (hg : Summable fun n : ℕ => c n * g n)
    (hfi : IntegrableOn (fun x => ρ x * f x) (Ioi 0))
    (hgi : IntegrableOn (fun x => ρ x * g x) (Ioi 0)) :
    muInt c ρ (fun x => f x + g x) = muInt c ρ f + muInt c ρ g := by
  simp only [muInt, mul_add]
  rw [hf.tsum_add hg, integral_add hfi hgi]
  ring

theorem muInt_sum {c : ℕ → ℝ} {ρ : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (S : Finset ℕ)
    (hs : ∀ j ∈ S, Summable fun n : ℕ => c n * f j n)
    (hi : ∀ j ∈ S, IntegrableOn (fun x => ρ x * f j x) (Ioi 0)) :
    muInt c ρ (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, muInt c ρ (f j) := by
  simp only [muInt, Finset.mul_sum]
  rw [Summable.tsum_finsetSum hs, integral_finsetSum S hi, Finset.sum_sub_distrib]

theorem geom_rpow {L₀ e : ℝ} (hL₀ : 0 < L₀) (he : e < 0) :
    HasSum (fun j : ℕ => (L₀ * 2 ^ j) ^ e) (L₀ ^ e * (1 - (2 : ℝ) ^ e)⁻¹) := by
  have h2 : (2 : ℝ) ^ e < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have h0 : 0 ≤ (2 : ℝ) ^ e := by positivity
  have hf : (fun j : ℕ => (L₀ * 2 ^ j) ^ e) = fun j : ℕ => L₀ ^ e * ((2 : ℝ) ^ e) ^ j := by
    funext j
    rw [Real.mul_rpow hL₀.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm ((j : ℕ) : ℝ) e]
  rw [hf]
  exact (hasSum_geometric_of_lt_one h0 h2).mul_left _

namespace R0Data

variable {c : ℕ → ℝ} {ρ : ℝ → ℝ} {Φ Φ' : ℝ → ℝ} {σ₀ a₁ a₂ β ε K CΦ : ℝ}

theorem _root_.Selberg.Positive.summable_w {c : ℕ → ℝ} {Φ : ℝ → ℝ} {X : ℝ} {w : ℝ → ℝ}
    (hw : Weight X w) (Q y : ℝ) : Summable fun n : ℕ => c n * (w n * Φ (n * y / Q)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊X⌋₊ + 1)) fun n hn => ?_
  simp only [Finset.mem_range, not_lt] at hn
  have h1 := Nat.lt_floor_add_one X
  have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h2
  rw [hw.supp n (by linarith), zero_mul, mul_zero]

theorem integrable_w (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {X : ℝ} {w : ℝ → ℝ}
    (hw : Weight X w) {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) :
    IntegrableOn (fun x => ρ x * (w x * Φ (x * y / Q))) (Ioi 0) := by
  have h : IntegrableOn (fun x => w x * (ρ x * Φ (x * y / Q))) (Ioi 0) :=
    (D.integrable_ρΦ hy hQ).bdd_mul (c := 1) hw.cont.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs]; exact hw.le x hx)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only; ring

theorem thetaW_telescope (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) (N : ℕ) :
    thetaW c ρ Φ Q (fun x => cutoff (x / (L₀ * 2 ^ N))) y =
      thetaW c ρ Φ Q (piece0 L₀) y + ∑ j ∈ Finset.range N, thetaW c ρ Φ Q (piece L₀ j) y := by
  have e : (fun x => cutoff (x / (L₀ * 2 ^ N)) * Φ (x * y / Q)) =
      fun x => piece0 L₀ x * Φ (x * y / Q) +
        ∑ j ∈ Finset.range N, piece L₀ j x * Φ (x * y / Q) := by
    funext x
    rw [← piece_telescope L₀ x N, add_mul, Finset.sum_mul]
  have hs : ∀ j ∈ Finset.range N, Summable fun n : ℕ => c n * (piece L₀ j n * Φ (n * y / Q)) :=
    fun j _ => summable_w (weight_piece hL₀ j) Q y
  have hi : ∀ j ∈ Finset.range N, IntegrableOn (fun x => ρ x * (piece L₀ j x * Φ (x * y / Q)))
      (Ioi 0) := fun j _ => D.integrable_w (weight_piece hL₀ j) hQ hy
  simp only [thetaW]
  rw [e, muInt_add (f := fun x => piece0 L₀ x * Φ (x * y / Q))
    (g := fun x => ∑ j ∈ Finset.range N, piece L₀ j x * Φ (x * y / Q))
    (summable_w (weight_piece0 hL₀) Q y) ?_ (D.integrable_w (weight_piece0 hL₀) hQ hy) ?_,
    muInt_sum (f := fun j x => piece L₀ j x * Φ (x * y / Q)) _ hs hi]
  · simp only [Finset.mul_sum]
    exact summable_sum hs
  · simp only [Finset.mul_sum]
    exact integrable_finsetSum _ hi

theorem tendsto_thetaW_cut (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ : ℝ} (hL₀ : 0 < L₀)
    {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) :
    Tendsto (fun N : ℕ => thetaW c ρ Φ Q (fun x => cutoff (x / (L₀ * 2 ^ N))) y) atTop
      (𝓝 (muInt c ρ (fun x => Φ (x * y / Q)))) := by
  simp only [thetaW, muInt]
  refine Tendsto.sub ?_ ?_
  · refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => |c n * Φ (n * y / Q)|)
      (D.summable_cΦ hy hQ) (fun n => ?_) (Eventually.of_forall fun N n => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually_one hL₀ (n : ℝ)] with N hN
      rw [hN, one_mul]
    · rw [Real.norm_eq_abs, mul_left_comm, abs_mul (cutoff _)]
      have h1 := cutoff_nonneg ((n : ℝ) / (L₀ * 2 ^ N))
      have h2 := cutoff_le_one ((n : ℝ) / (L₀ * 2 ^ N))
      rw [abs_of_nonneg h1]
      exact mul_le_of_le_one_left (abs_nonneg _) h2
  · refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x * Φ (x * y / Q)‖)
      (fun N => (D.integrable_w (weight_cut hL₀ N) hQ hy).1) (D.integrable_ρΦ hy hQ).norm
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm, abs_mul (cutoff _)]
      have h1 := cutoff_nonneg (x / (L₀ * 2 ^ N))
      have h2 := cutoff_le_one (x / (L₀ * 2 ^ N))
      rw [abs_of_nonneg h1]
      exact mul_le_of_le_one_left (abs_nonneg _) h2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually_one hL₀ x] with N hN
      rw [hN, one_mul]

theorem thetaW_piece_bound (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ CW κ : ℝ}
    (hW : WeakBound c ρ L₀ CW κ) (hL₀ : 0 < L₀) (j : ℕ) {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) :
    |thetaW c ρ Φ Q (piece L₀ j) y| ≤
      CW * ((1 + 2 * cutoffM) * (CΦ * min ((L₀ * 2 ^ j / Q * y) ^ (-a₁))
        ((L₀ * 2 ^ j / Q * y) ^ (-a₂)))) * (L₀ * 2 ^ j) ^ (1 - κ) := by
  set Z := L₀ * 2 ^ j with hZdef
  have hZ : 0 < Z := by positivity
  have hLZ : L₀ ≤ Z := le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))
  have hg : ∀ x, 0 < x → HasDerivAt (fun x => Φ (x * y / Q)) (Φ' (x * y / Q) * (y / Q)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x * y / Q) (1 * y / Q) x :=
      ((hasDerivAt_id x).mul_const y).div_const Q
    have h2 := (D.Φd (x * y / Q) (by positivity)).comp x h1
    exact h2.congr_deriv (by ring)
  have hmaps : MapsTo (fun x : ℝ => x * y / Q) (Ioi 0) (Ioi 0) := fun x hx => by
    simp only [mem_Ioi] at hx ⊢; positivity
  have hgc : ContinuousOn (fun x => Φ (x * y / Q)) (Ioi 0) := D.Φc.comp (by fun_prop) hmaps
  have hgc' : ContinuousOn (fun x => Φ' (x * y / Q) * (y / Q)) (Ioi 0) :=
    (D.Φ'c.comp (by fun_prop) hmaps).mul continuousOn_const
  have hB : ∀ x, Z ≤ x → x ≤ 4 * Z →
      |Φ (x * y / Q)| + |x * (Φ' (x * y / Q) * (y / Q))| ≤
        CΦ * min ((Z / Q * y) ^ (-a₁)) ((Z / Q * y) ^ (-a₂)) := by
    intro x hx _
    have hx0 : 0 < x := lt_of_lt_of_le hZ hx
    have hu : 0 < x * y / Q := by positivity
    have hle : Z / Q * y ≤ x * y / Q := by
      rw [div_mul_eq_mul_div]; gcongr
    have e : x * (Φ' (x * y / Q) * (y / Q)) = (x * y / Q) * Φ' (x * y / Q) := by ring
    rw [e, mul_min_of_nonneg _ _ D.CΦ0]
    refine le_min ?_ ?_
    · refine (D.Φb1 _ hu).trans (mul_le_mul_of_nonneg_left ?_ D.CΦ0)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith [D.a1])
    · refine (D.Φb2 _ hu).trans (mul_le_mul_of_nonneg_left ?_ D.CΦ0)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith [D.a2, D.ε0])
  have hg2 : ContDiffOn ℝ 2 (fun x => Φ (x * y / Q)) (Ioi 0) :=
    D.Φ2.comp (((contDiff_id.mul contDiff_const).div_const Q).contDiffOn) hmaps
  have hT := testFn_piece_mul hL₀ j hg hgc hgc' hg2 hB
  exact hW Z _ hLZ _ _ hT

end R0Data

end Selberg.Positive
