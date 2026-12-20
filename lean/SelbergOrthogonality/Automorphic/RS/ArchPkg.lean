module

public import SelbergOrthogonality.Automorphic.RS.KirAssemble
public import SelbergOrthogonality.Automorphic.RS.WhitArchTate2

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ComplexConjugate ENNReal SchwartzMap ComplexOrder ContDiff InnerProductSpace

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Arch Selberg.Automorphic.Measure Selberg.Automorphic.Cusp

variable {n : ℕ}

theorem exists_smooth_GL_bump {U : Set (GL (Fin n) ℝ)} (hU : IsOpen U) {g : GL (Fin n) ℝ} (hg : g ∈ U) :
    ∃ f : GL (Fin n) ℝ → ℝ, Smooth (fun x => (f x : ℂ)) ∧ Continuous f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x) ∧ 0 < f g := by
  let e : GL (Fin n) ℝ → Arch.Mat n := fun h => toMat (h : Matrix (Fin n) (Fin n) ℝ)
  have he : IsOpenEmbedding e := isOpenEmbedding_val_GL n
  have hO : IsOpen (e '' U) := he.isOpenMap U hU
  obtain ⟨W, hWo, hWg, hWU, hWc⟩ := exists_open_between_and_isCompact_closure
    (K := {e g}) isCompact_singleton hO (Set.singleton_subset_iff.mpr ⟨g, hg, rfl⟩)
  obtain ⟨F, hFs, hFd, hFr⟩ := hWo.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  let f : GL (Fin n) ℝ → ℝ := F ∘ e
  have hfc : Continuous f := hFd.continuous.comp he.continuous
  have hK : IsCompact (e ⁻¹' closure W) := he.isInducing.isCompact_preimage_iff
    (hWU.trans (image_subset_range _ _)) |>.mpr hWc
  have hsub : tsupport f ⊆ e ⁻¹' closure W := by
    refine closure_minimal ?_ (isClosed_closure.preimage he.continuous)
    intro x hx
    exact subset_closure (hFs ▸ hx)
  refine ⟨f, ?_, hfc, hK.of_isClosed_subset (isClosed_tsupport f) hsub, ?_, fun x => (hFr (mem_range_self _)).1, ?_⟩
  · unfold Smooth
    refine (Complex.ofRealCLM.contDiff.comp hFd).contDiffOn.congr fun M hM => ?_
    have hM' : IsUnit (Matrix.of M) := hM
    simp only [Arch.ext, hM', ↓reduceDIte, f, e, Function.comp_apply, IsUnit.unit_spec]
    rfl
  · intro x hx
    obtain ⟨z, hz, hezx⟩ := hWU (hsub hx)
    exact he.injective hezx ▸ hz
  · have hmem : e g ∈ Function.support F := hFs.symm ▸ hWg (mem_singleton _)
    have hFn : F (e g) ≠ 0 := hmem
    exact lt_of_le_of_ne (hFr (mem_range_self (e g))).1 hFn.symm

theorem exists_gard_kernel {U : Set (GL (Fin n) ℝ)} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ α : GL (Fin n) ℝ → ℂ, Smooth α ∧ Continuous α ∧ HasCompactSupport α ∧ tsupport α ⊆ U ∧
      (∫ g, α g ∂haarR n) = 1 ∧ (∫ g, ‖α g‖ ∂haarR n) = 1 := by
  obtain ⟨f, hfs, hfc, hfcomp, hfu, hf0, hf1⟩ := exists_smooth_GL_bump hU h1
  have hI : 0 < ∫ g, f g ∂haarR n := hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero hfcomp hf0 hf1.ne'
  let α : GL (Fin n) ℝ → ℂ := fun g => (((∫ x, f x ∂haarR n)⁻¹ : ℝ) : ℂ) * (f g : ℂ)
  have hαc : Continuous α := continuous_const.mul (Complex.continuous_ofReal.comp hfc)
  have hαp : HasCompactSupport α := (hfcomp.comp_left Complex.ofReal_zero).mul_left
  refine ⟨α, smooth_smul _ hfs, hαc, hαp, ?_, ?_, ?_⟩
  · refine (closure_mono (fun g hg => ?_)).trans hfu
    exact fun h0 => hg (by simp [α, h0])
  · rw [show (∫ g, α g ∂haarR n) = (((∫ x, f x ∂haarR n)⁻¹ : ℝ) : ℂ) * (∫ g, (f g : ℂ) ∂haarR n) from
      integral_const_mul _ _, integral_complex_ofReal, ← Complex.ofReal_mul, inv_mul_cancel₀ hI.ne', Complex.ofReal_one]
  · have e : (fun g => ‖α g‖) = fun g => (∫ x, f x ∂haarR n)⁻¹ * f g := by
      funext g
      simp only [α, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 g), Real.norm_of_nonneg (inv_nonneg.mpr hI.le)]
    rw [e, integral_const_mul, inv_mul_cancel₀ hI.ne']

theorem gard_kernel_word_close {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ}
    {τ : ℝ} (hK : KirHyp V W φ τ) {v : KirH φ} (hv : SmoothVec hK v)
    (E : Finset (List (Matrix (Fin n) (Fin n) ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : GL (Fin n) ℝ → ℂ, ∃ hαs : Smooth α, ∃ hαc : HasCompactSupport α,
      ∀ w ∈ E, ‖dpiW hK w (gard hK (continuous_of_smooth hαs) hαc v) - dpiW hK w v‖ ≤ ε := by
  classical
  let U : Set (GL (Fin n) ℝ) := ⋂ w ∈ E, {g | ‖dpiW hK w (kirRepL hK g v) - dpiW hK w v‖ < ε}
  have hU : IsOpen U := isOpen_biInter_finset fun w _ =>
    isOpen_lt ((hv.2 w).sub continuous_const).norm continuous_const
  have h1 : 1 ∈ U := by simp [U, kirRepL_one, hε]
  obtain ⟨α, hαs, hα, hαc, hαU, hαI, hαN⟩ := exists_gard_kernel hU h1
  refine ⟨α, hαs, hαc, fun w hw => ?_⟩
  rw [dpiW_gard hK (continuous_of_smooth hαs) hαc hv]
  let F := fun g => dpiW hK w (kirRepL hK g v)
  have hF : Continuous F := hv.2 w
  have hint : Integrable α (haarR n) := hα.integrable_of_hasCompactSupport hαc
  have hiF : Integrable (fun g => α g • F g) (haarR n) :=
    (hα.smul hF).integrable_of_hasCompactSupport hαc.smul_right
  have e : ∫ g, α g • F g ∂haarR n - dpiW hK w v = ∫ g, α g • (F g - dpiW hK w v) ∂haarR n := by
    simp_rw [smul_sub]
    rw [integral_sub hiF (hint.smul_const _), integral_smul_const, hαI, one_smul]
  rw [e]
  have hb : ∀ g, ‖α g • (F g - dpiW hK w v)‖ ≤ ‖α g‖ * ε := by
    intro g
    rw [norm_smul]
    by_cases hg : g ∈ tsupport α
    · have hgu := hαU hg
      have := (mem_iInter₂.mp hgu) w hw
      exact mul_le_mul_of_nonneg_left this.le (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero, zero_mul, zero_mul]
  calc ‖∫ g, α g • (F g - dpiW hK w v) ∂haarR n‖ ≤ ∫ g, ‖α g‖ * ε ∂haarR n :=
    norm_integral_le_of_norm_le (hint.norm.mul_const ε) (Eventually.of_forall hb)
    _ = ε := by rw [integral_mul_const, hαN, one_mul]

theorem gard_approx_words {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ}
    {τ : ℝ} (hK : KirHyp V W φ τ) {v : KirH φ} (hv : SmoothVec hK v)
    (E : Finset (List (Matrix (Fin n) (Fin n) ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : GL (Fin n) ℝ → ℂ, ∃ hαs : Smooth α, ∃ hαc : HasCompactSupport α, ∃ ψ : TrSpan φ,
      ∀ w ∈ E, ‖dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ψ)) - dpiW hK w v‖ ≤ ε := by
  classical
  obtain ⟨α, hαs, hαc, hα⟩ := gard_kernel_word_close hK hv E (half_pos hε)
  have hex : ∀ w : List (Matrix (Fin n) (Fin n) ℝ), ∃ A : KirH φ →L[ℂ] KirH φ,
      ∀ u, dpiW hK w (gard hK (continuous_of_smooth hαs) hαc u) = A u := by
    intro w
    obtain ⟨β, hβs, hβc, s, _, he⟩ := word_gard hK (mem_trSpan_of_archSpan (self_mem_archSpan φ)) w hαs hαc
    exact ⟨s • gard hK (continuous_of_smooth hβs) hβc, he⟩
  choose A hA using hex
  let U : Set (KirH φ) := ⋂ w ∈ E, {u | ‖A w u - A w v‖ < ε / 2}
  have hU : IsOpen U := isOpen_biInter_finset fun w _ =>
    isOpen_lt (((A w).continuous.sub continuous_const).norm) continuous_const
  have hUv : v ∈ U := by simp [U, hε]
  obtain ⟨ψ, hψ⟩ := (kirE_denseRange hK).exists_mem_open hU ⟨v, hUv⟩
  refine ⟨α, hαs, hαc, ψ, fun w hw => ?_⟩
  have hclose : ‖A w (kirE hK ψ) - A w v‖ < ε / 2 := (mem_iInter₂.mp hψ) w hw
  calc ‖dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ψ)) - dpiW hK w v‖
      ≤ ‖A w (kirE hK ψ) - A w v‖ + ‖A w v - dpiW hK w v‖ := by
        rw [hA]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hclose.le (by rw [← hA]; exact hα _ hw)
    _ = ε := by ring

theorem gard_approx_seq {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ) {v : KirH φ} (hv : SmoothVec hK v) :
    ∃ α : ℕ → GL (Fin (r + 2)) ℝ → ℂ, ∃ hαs : ∀ j, Smooth (α j),
      ∃ hαc : ∀ j, HasCompactSupport (α j), ∃ ψ : ℕ → TrSpan φ,
      ∀ L w, w ∈ eW (r + 1) L →
        Tendsto (fun j => dpiW hK w (gard hK (continuous_of_smooth (hαs j)) (hαc j) (kirE hK (ψ j))))
          atTop (𝓝 (dpiW hK w v)) := by
  classical
  have h : ∀ j : ℕ, ∃ α : GL (Fin (r + 2)) ℝ → ℂ, ∃ hαs : Smooth α, ∃ hαc : HasCompactSupport α,
      ∃ ψ : TrSpan φ, ∀ w ∈ eW (r + 1) j,
      ‖dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ψ)) - dpiW hK w v‖ ≤
        ((j : ℝ) + 1)⁻¹ := fun j => gard_approx_words hK hv (eW (r + 1) j) (by positivity)
  choose α hαs hαc ψ hclose using h
  refine ⟨α, hαs, hαc, ψ, fun L w hw => ?_⟩
  have hzero : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0))
    refine (ht.comp (tendsto_add_atTop_nat 1)).congr fun j => ?_
    change (((j + 1 : ℕ) : ℝ)⁻¹) = ((j : ℝ) + 1)⁻¹
    norm_cast
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := (hzero.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max J L, fun j hj => ?_⟩
  rw [dist_eq_norm]
  exact (hclose j w (eW_mono ((le_max_right _ _).trans hj) hw)).trans_lt
    (hJ j ((le_max_left _ _).trans hj))

theorem lieWord_mem_trSpan {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ}
    {τ : ℝ} (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) : lieWord w ψ ∈ TrSpan φ := by
  induction w with
  | nil => exact hψ
  | cons X w ih => exact hK.lieDeriv_mem ih X

theorem Rw_whit_trSpan {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ}
    {τ : ℝ} (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    Rw w (fun y => whit ψ (y, 1)) = fun y => whit (lieWord w ψ) (y, 1) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    rw [Rw_cons, ih]
    exact (whit_lieDeriv (hK.realSmooth (lieWord_mem_trSpan hK hψ w))
      (hK.whitOK (lieWord_mem_trSpan hK hψ w)) 1 X).symm

theorem casimir_eq_lieWord_sum (ψ : AdelicGL n → ℂ) (k : ℕ) :
    casimir k ψ = ∑ i : Fin k → Fin n, lieWord (Arch.casWord k i) ψ := by
  have hf (w : List (Matrix (Fin n) (Fin n) ℝ)) :
      (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id ψ = lieWord w ψ := by
    induction w with
    | nil => rfl
    | cons X w ih => simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih, lieWord]
  unfold casimir
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Arch.casWord, List.map_ofFn, Function.comp_def] using hf (Arch.casWord k i)

theorem kClass_of_gard {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)} {φ : AdelicGL (r + 2) → ℂ}
    {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {c : ℕ → ℂ} (hc : ∀ ψ ∈ TrSpan φ, ∀ k, 1 ≤ k → k ≤ r + 2 → casimir k ψ = c k • ψ)
    {α : GL (Fin (r + 2)) ℝ → ℂ} (hαs : Smooth α) (hαc : HasCompactSupport α)
    {ψ : AdelicGL (r + 2) → ℂ} (hψ : ψ ∈ TrSpan φ) :
    KClass (-(2 * Real.pi * Complex.I)) c (fun g => whit (gardF α ψ) (g, 1)) := by
  have ha := continuous_of_smooth hαs
  have hw := gardF_whitOK hK ha hαc hψ
  have h : ∀ w, WhitOK (lieWord w (gardF α ψ)) := by
    intro w
    obtain ⟨β, hβs, hβc, s, e, _⟩ := word_gard hK hψ w hαs hαc
    rw [e]
    exact (gardF_whitOK hK (continuous_of_smooth hβs) hβc hψ).smul s
  refine ⟨smooth_whit (isSmoothAuto_gardF hK ha hαc hαs hψ).realSmooth hw 1, whit_Whit hw 1, ?_,
    fun w => kirN_gardF_bdd hK hL hκ hK0 hαs hαc hψ w⟩
  intro k hk1 hkn
  have e : casR k (fun g => whit (gardF α ψ) (g, 1)) = fun g => whit (casimir k (gardF α ψ)) (g, 1) := by
    funext g
    rw [casR, Finset.sum_apply, casimir_eq_lieWord_sum, whit_sum _ fun i _ => ?_]
    · exact sum_congr rfl fun i _ => congrFun (Rw_whit_gardF hK hαs hαc hψ 1 (Arch.casWord k i)) g
    · exact h _
  rw [e, casimir_gardF hK ha hαc hψ hc hk1 hkn]
  funext g
  exact whit_smul hw (c k) _

theorem kClass_of_trSpan {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)} {φ : AdelicGL (r + 2) → ℂ}
    {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {c : ℕ → ℂ} (hc : ∀ ψ ∈ TrSpan φ, ∀ k, 1 ≤ k → k ≤ r + 2 → casimir k ψ = c k • ψ)
    {ψ : AdelicGL (r + 2) → ℂ} (hψ : ψ ∈ TrSpan φ) :
    KClass (-(2 * Real.pi * Complex.I)) c (fun g => whit ψ (g, 1)) := by
  have hw := hK.whitOK hψ
  refine ⟨smooth_whit (hK.realSmooth hψ) hw 1, whit_Whit hw 1, ?_, ?_⟩
  · intro k hk1 hkn
    have e : casR k (fun g => whit ψ (g, 1)) = fun g => whit (casimir k ψ) (g, 1) := by
      funext g
      rw [casR, Finset.sum_apply, casimir_eq_lieWord_sum, whit_sum _ fun i _ =>
        hK.whitOK (lieWord_mem_trSpan hK hψ (Arch.casWord k i))]
      exact sum_congr rfl fun i _ => congrFun (Rw_whit_trSpan hK hψ (Arch.casWord k i)) g
    rw [e, hc ψ hψ k hk1 hkn]
    funext g
    exact whit_smul hw (c k) _
  · intro w
    let ψw := lieWord w ψ
    have hψw : ψw ∈ TrSpan φ := lieWord_mem_trSpan hK hψ w
    refine ⟨ENNReal.ofReal (Real.sqrt κ * ‖kirE hK ⟨ψw, hψw⟩‖), ENNReal.ofReal_ne_top, fun g => ?_⟩
    have he : rTr g (Rw w (fun g => whit ψ (g, 1))) = fun y => whit (rightReal g ψw) (y, 1) := by
      rw [Rw_whit_trSpan hK hψ w, whit_rightReal (hK.whitOK hψw) g 1]
    rw [he, kirN]
    let u : TrSpan φ := ⟨rightReal g ψw, rightReal_mem_trSpan hψw g⟩
    change eLpNorm (fun p => kirF (u : AdelicGL (r + 2) → ℂ) (iwPt p)) 2 (μK r) ≤ _
    have hnorm := norm_kirT hK hL hκ hK0 (kirE hK u)
    rw [kirT_kirE, coe_kirT₀, Lp.norm_toLp] at hnorm
    have hnorm' : ‖kirE hK u‖ = ‖kirE hK ⟨ψw, hψw⟩‖ := norm_kirE_rtL hK g ⟨ψw, hψw⟩
    rw [hnorm'] at hnorm
    rw [← hnorm, ENNReal.ofReal_toReal (hL u u.2).eLpNorm_ne_top]

theorem kirN_sub_gard {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {α β : GL (Fin (r + 2)) ℝ → ℂ} (hαs : Smooth α) (hαc : HasCompactSupport α)
    (hβs : Smooth β) (hβc : HasCompactSupport β) {ψ χ : AdelicGL (r + 2) → ℂ}
    (hψ : ψ ∈ TrSpan φ) (hχ : χ ∈ TrSpan φ) (w : List (Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ)) :
    kirN (Rw w ((fun g => whit (gardF α ψ) (g, 1)) - (fun g => whit (gardF β χ) (g, 1)))) =
      ENNReal.ofReal (Real.sqrt κ * ‖dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ⟨ψ, hψ⟩)) -
        dpiW hK w (gard hK (continuous_of_smooth hβs) hβc (kirE hK ⟨χ, hχ⟩))‖) := by
  let G := fun g => whit (gardF α ψ) (g, 1)
  let F := fun g => whit (gardF β χ) (g, 1)
  have hGs : Smooth G := smooth_whit (isSmoothAuto_gardF hK (continuous_of_smooth hαs) hαc hαs hψ).realSmooth
    (gardF_whitOK hK (continuous_of_smooth hαs) hαc hψ) 1
  have hFs : Smooth F := smooth_whit (isSmoothAuto_gardF hK (continuous_of_smooth hβs) hβc hβs hχ).realSmooth
    (gardF_whitOK hK (continuous_of_smooth hβs) hβc hχ) 1
  obtain ⟨hm, hM⟩ := kirT_lieWord_gardF hK hL hκ hK0 hαs hαc hψ w
  obtain ⟨hn, hN⟩ := kirT_lieWord_gardF hK hL hκ hK0 hβs hβc hχ w
  change kirN (Rw w (G - F)) = _
  rw [Arch.Rw_sub hGs hFs, show Rw w G = fun g => whit (lieWord w (gardF α ψ)) (g, 1) from
    Rw_whit_gardF hK hαs hαc hψ 1 w,
    show Rw w F = fun g => whit (lieWord w (gardF β χ)) (g, 1) from Rw_whit_gardF hK hβs hβc hχ 1 w]
  let u := dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ⟨ψ, hψ⟩))
  let v := dpiW hK w (gard hK (continuous_of_smooth hβs) hβc (kirE hK ⟨χ, hχ⟩))
  have he := norm_kirT hK hL hκ hK0 (u - v)
  rw [map_sub, show kirT hK hL hκ hK0 u = _ from hM, show kirT hK hL hκ hK0 v = _ from hN,
    ← MemLp.toLp_sub hm hn, Lp.norm_toLp] at he
  change eLpNorm (fun p => kirF (lieWord w (gardF α ψ)) (iwPt p) - kirF (lieWord w (gardF β χ)) (iwPt p)) 2 (μK r) = _
  rw [← he, ENNReal.ofReal_toReal (hm.sub hn).eLpNorm_ne_top]
  rfl

theorem kirillov_test_nonzero {r : ℕ} {ε : ℂ} (he : ε.re = 0)
    {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W) (hWh : Whit ε W)
    {q₀ : (Fin (r + 1) → ℝ) × Ksub (r + 1)} (hne : W (iwPt q₀) ≠ 0) :
    ∃ f : GL (Fin (r + 1)) ℝ → ℂ, KirR.CcW ε f ∧
      (∀ q, 0 ≤ (W (iwPt q) * conj (f (iwPt q))).re) ∧
      0 < (W (iwPt q₀) * conj (f (iwPt q₀))).re := by
  obtain ⟨b, hbs, hbc, hbcpt, _, hb0, hbq⟩ := exists_smooth_GL_bump (U := Set.univ) isOpen_univ
    (g := iwPt q₀) (mem_univ _)
  let Ψ : GL (Fin (r + 1)) ℝ → ℂ := fun g => (b g : ℂ) * conj (W g)
  have hΨ : KirS.CcG Ψ := KirS.ccG_mul ⟨hbs, hbcpt.comp_left Complex.ofReal_zero⟩ (KirS.smooth_conj hW)
  let f : GL (Fin (r + 1)) ℝ → ℂ := fun g => conj (KirS.flat Ψ (KirS.θε ε) g)
  have hprod : ∀ q : (Fin (r + 1) → ℝ) × Ksub (r + 1), W (iwPt q) * conj (f (iwPt q)) =
      ((∫ u : OffIdx (r + 1) → ℝ, b (nU u * iwPt q)) * ‖W (iwPt q)‖ ^ 2 : ℝ) := by
    intro q
    have e : ∀ u : OffIdx (r + 1) → ℝ, Ψ (nU u * iwPt q) * KirS.θε ε u =
        (b (nU u * iwPt q) : ℂ) * conj (W (iwPt q)) := by
      intro u
      rw [show Ψ (nU u * iwPt q) = (b (nU u * iwPt q) : ℂ) * conj (W (nU u * iwPt q)) from rfl,
        hWh _ _ (KirR.isUnipR_nMatU u), map_mul]
      have hmul := KirS.conj_θε_mul he u
      rw [KirS.θε] at hmul
      simp only [KirR.coe_nU, KirS.θε]
      linear_combination ((b (nU u * iwPt q) : ℂ) * conj (W (iwPt q))) * hmul
    rw [show conj (f (iwPt q)) = KirS.flat Ψ (KirS.θε ε) (iwPt q) by simp [f], KirS.flat]
    simp_rw [e]
    rw [integral_mul_const, integral_complex_ofReal, ← mul_assoc, mul_comm (W (iwPt q)), mul_assoc,
      Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  refine ⟨f, KirS.ccW_flat he hΨ, ?_, ?_⟩
  · intro q
    rw [hprod, Complex.ofReal_re]
    exact mul_nonneg (integral_nonneg fun u => hb0 _) (sq_nonneg _)
  · rw [hprod, Complex.ofReal_re]
    refine mul_pos ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
    have hqc : Continuous fun u : OffIdx (r + 1) → ℝ => b (nU u * iwPt q₀) :=
      hbc.comp (continuous_nU.mul continuous_const)
    have hqcomp : HasCompactSupport fun u : OffIdx (r + 1) → ℝ => b (nU u * iwPt q₀) := by
      have hKt : IsCompact ((fun g : GL (Fin (r + 1)) ℝ => offC ((g * (iwPt q₀)⁻¹ : GL (Fin (r + 1)) ℝ) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) '' tsupport b) := by
        refine hbcpt.image ?_
        exact continuous_pi fun q => ((Units.continuous_val.comp
          (continuous_id.mul continuous_const)).matrix_elem _ _)
      refine HasCompactSupport.intro hKt fun u hu => ?_
      by_contra hn
      apply hu
      refine ⟨nU u * iwPt q₀, subset_tsupport _ hn, ?_⟩
      simp only [mul_inv_cancel_right, KirR.coe_nU, offC_nMatU]
    exact hqc.integral_pos_of_hasCompactSupport_nonneg_nonzero hqcomp (fun _ => hb0 _)
      (x := 0) (by simpa [KirD.nU_zero] using hbq.ne')

theorem HGood_cauchy_uniform {r : ℕ} {ε : ℂ} {c c' : ℕ → ℂ} {A : ℝ} {P : Polynomial ℂ}
    {H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ}
    (hH : HGood ε c c' A P H) {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : KClass ε c W)
    {W' : ℕ → GL (Fin (r + 1)) ℝ → ℂ} (hW' : ∀ j, KClass ε c' (W' j))
    (hclose : ∀ L w, w ∈ eW r L → ∀ δ > (0 : ℝ), ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      kirN (Rw w (W' i - W' j)) ≤ ENNReal.ofReal δ)
    {Cs : Set ℂ} (hCs : IsCompact Cs) (hCsD : Cs ⊆ {s | A < s.re}) :
    ∀ δ > (0 : ℝ), ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J, ∀ s ∈ Cs,
      ‖H s W (W' i) - H s W (W' j)‖ ≤ δ := by
  classical
  obtain ⟨L, C, hC0, hb⟩ := hH.bd Cs hCs hCsD
  let K := C * ∑ w ∈ eW r L, kirN (Rw w W)
  have hK0 : K ≠ ⊤ := ENNReal.mul_ne_top hC0 (sum_kirN_ne_top hW.kc.fin L)
  intro δ hδ
  let η := δ / ((K.toReal + 1) * ((eW r L).card + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  have hE : ∀ w ∈ eW r L, ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J, kirN (Rw w (W' i - W' j)) ≤ ENNReal.ofReal η :=
    fun w hw => hclose L w hw η hη
  have hEv : ∀ w ∈ eW r L, ∀ᶠ ij : ℕ × ℕ in atTop,
      kirN (Rw w (W' ij.1 - W' ij.2)) ≤ ENNReal.ofReal η := by
    intro w hw
    obtain ⟨J, hJ⟩ := hE w hw
    exact (eventually_ge_atTop (J, J)).mono fun ij h => hJ _ h.1 _ h.2
  have hEv' := (eW r L).eventually_all.mpr hEv
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hEv'
  refine ⟨max J.1 J.2, fun i hi j hj s hs => ?_⟩
  have hJ' := hJ (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
  have hdiff := hb W (W' i - W' j) hW ((hW' i).sub (hW' j)) s hs
  rw [hH.subR _ _ _ _ hW (hW' i) (hW' j)] at hdiff
  have hsum : ∑ w ∈ eW r L, kirN (Rw w (W' i - W' j)) ≤
      ((eW r L).card : ℝ≥0∞) * ENNReal.ofReal η := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hJ'
  have hbound := hdiff.trans (mul_le_mul_right hsum K)
  have hfin : K * ((eW r L).card : ℝ≥0∞) * ENNReal.ofReal η ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK0 (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
  have hreal := norm_le_toReal_of_enorm_le hfin (by simpa only [mul_assoc] using hbound)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hη.le] at hreal
  refine hreal.trans ?_
  dsimp [η]
  have hden : 0 < (K.toReal + 1) * ((eW r L).card + 1 : ℝ) := by positivity
  rw [mul_div_assoc', div_le_iff₀ hden]
  nlinarith [ENNReal.toReal_nonneg (a := K), Nat.cast_nonneg (α := ℝ) (eW r L).card]

theorem HGood_limit {r : ℕ} {ε : ℂ} {c c' : ℕ → ℂ} {A : ℝ} {P : Polynomial ℂ}
    {H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ}
    (hH : HGood ε c c' A P H) {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : KClass ε c W)
    {W' : ℕ → GL (Fin (r + 1)) ℝ → ℂ} (hW' : ∀ j, KClass ε c' (W' j))
    (hclose : ∀ L w, w ∈ eW r L → ∀ δ > (0 : ℝ), ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      kirN (Rw w (W' i - W' j)) ≤ ENNReal.ofReal δ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | A < s.re} ∧
      ∀ Cs : Set ℂ, IsCompact Cs → Cs ⊆ {s | A < s.re} →
        TendstoUniformlyOn (fun j s => H s W (W' j)) G atTop Cs := by
  classical
  let D : Set ℂ := {s | A < s.re}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hpt : ∀ s ∈ D, ∃ Gs : ℂ, Tendsto (fun j => H s W (W' j)) atTop (𝓝 Gs) := by
    intro s hs
    have hc : CauchySeq (fun j => H s W (W' j)) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨J, hJ⟩ := HGood_cauchy_uniform hH hW hW' hclose isCompact_singleton
        (Set.singleton_subset_iff.mpr hs) (δ / 2) (half_pos hδ)
      refine ⟨J, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      exact (hJ i hi j hj s (mem_singleton _)).trans_lt (half_lt_self hδ)
    exact cauchySeq_tendsto_of_complete hc
  let G : ℂ → ℂ := fun s => if hs : s ∈ D then (hpt s hs).choose else 0
  have hg : ∀ s ∈ D, Tendsto (fun j => H s W (W' j)) atTop (𝓝 (G s)) := fun s hs => by
    simpa only [G, hs, dite_true] using (hpt s hs).choose_spec
  have hU : ∀ Cs : Set ℂ, IsCompact Cs → Cs ⊆ D → TendstoUniformlyOn (fun j s => H s W (W' j)) G atTop Cs := by
    intro Cs hCs hCsD
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨J, hJ⟩ := HGood_cauchy_uniform hH hW hW' hclose hCs hCsD (δ / 2) (half_pos hδ)
    filter_upwards [eventually_ge_atTop J] with j hj s hs
    have hD : Tendsto (fun i => ‖H s W (W' i) - H s W (W' j)‖) atTop
        (𝓝 ‖G s - H s W (W' j)‖) := ((hg s (hCsD hs)).sub tendsto_const_nhds).norm
    have hb := le_of_tendsto hD ((eventually_ge_atTop J).mono fun i hi => hJ i hi j hj s hs)
    rw [dist_eq_norm]
    exact hb.trans_lt (half_lt_self hδ)
  refine ⟨G, ?_, hU⟩
  have hlu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).mpr (fun Cs hs hc => hU Cs hc hs)
  exact (hlu.differentiableOn (Eventually.of_forall fun j => hH.hol _ _ hW (hW' j)) hDo).analyticOnNhd hDo

def weightedKir {r : ℕ} (W : GL (Fin (r + 2)) ℝ → ℂ) (s : ℂ)
    (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) : ℂ :=
  W (Arch.blkGL (r + 1) 1 (iwPt p)) * Complex.exp ((s - 1) * (∑ i, p.1 i : ℝ))

theorem weightedKir_memLp {r : ℕ} {ε : ℂ} {c : ℕ → ℂ} {W : GL (Fin (r + 2)) ℝ → ℂ}
    (hε0 : ε ≠ 0) (hW : KClass ε c W) {s : ℂ} (hs : 1 < s.re) : MemLp (weightedKir W s) 2 (μK r) := by
  have hc : Continuous (weightedKir W s) := (hW.smooth.continuous.comp
    ((continuous_blkGL _ 1).comp (continuous_iwPt _))).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_sumY _))))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ⟨(hc.norm.pow 2).aestronglyMeasurable, ?_⟩
  let b : Fin (r + 1) → ℝ := fun l => 2 * (s.re - 1) * nl l
  have hb : ∀ l, 0 ≤ b l := fun l => by
    dsimp [b]
    exact mul_nonneg (by linarith) (zero_le_one.trans (one_le_nl l))
  have h := lint_lt_top hε0 hW.smooth hW.whit hW.smooth hW.kc.fin hW.kc.fin [] [] b hb
  have he : ∀ p : (Fin (r + 1) → ℝ) × Ksub (r + 1), ‖‖weightedKir W s p‖ ^ 2‖ₑ =
      ‖rk [] W p‖ₑ * ‖rk [] W p‖ₑ * ENNReal.ofReal (Real.exp (∑ l, b l * αy p.1 l)) := by
    intro p
    simp only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), weightedKir, norm_mul, Complex.norm_exp, rk_nil]
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, sq]
    congr 1
    simp only [b, mul_assoc, ← Finset.mul_sum, ← sum_eq_nl, Complex.mul_re, Complex.sub_re,
      Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Nat.cast_ofNat]
  exact (lintegral_congr he).trans_lt h

theorem iwInt_weightedKir {r : ℕ} (W : GL (Fin (r + 2)) ℝ → ℂ) (f : GL (Fin (r + 1)) ℝ → ℂ)
    (s : ℂ) : iwInt (r + 1) (fun h => W (Arch.blkGL (r + 1) 1 h) * conj (f h)) (s - 1) =
      ∫ p, weightedKir W s p * conj (f (iwPt p)) ∂μK r := by
  have hm : Measurable fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) => ENNReal.ofReal (Real.exp (-rhoB p.1)) :=
    Arch.KirD.measurable_dens r
  rw [μK, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  unfold iwInt
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [weightedKir, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
    Complex.ofReal_exp, ← mul_assoc]
  rw [sub_eq_add_neg, Complex.exp_add]
  push_cast
  ring

theorem rsF_tendsto_gard {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    (hne : ∃ g : GL (Fin (r + 2)) ℝ, whit φ (g, 1) ≠ 0)
    {F : GL (Fin (r + 2)) ℝ → ℂ} {ε : ℂ} (hε : ε ≠ 0) {c : ℕ → ℂ} (hF : KClass ε c F)
    {f : GL (Fin (r + 1)) ℝ → ℂ} (hf : KirR.CcW (-(2 * Real.pi * Complex.I)) f)
    {α : ℕ → GL (Fin (r + 2)) ℝ → ℂ} (hαs : ∀ j, Smooth (α j)) (hαc : ∀ j, HasCompactSupport (α j))
    (ψ : ℕ → TrSpan φ)
    (hconv : Tendsto (fun j => gard hK (continuous_of_smooth (hαs j)) (hαc j) (kirE hK (ψ j))) atTop
        (𝓝 ((kirTe hK hL hκ hK0 hne).symm (KirR.toLpK hf)))) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun j => Arch.rsF s F (fun g => whit (gardF (α j) (ψ j)) (g, 1)) 1) atTop
      (𝓝 (iwInt (r + 1) (fun h => F (Arch.blkGL (r + 1) 1 h) * conj (f h)) (s - 1))) := by
  let Q := weightedKir_memLp hε hF hs
  choose hm he using fun j => kirT_gard_kirE hK hL hκ hK0 (continuous_of_smooth (hαs j)) (hαc j) (ψ j)
  have hT := (kirT hK hL hκ hK0).continuous.tendsto _ |>.comp hconv
  rw [kirT_kirTe_symm] at hT
  have hTp : Tendsto (fun j => (hm j).toLp _) atTop (𝓝 (KirR.toLpK hf)) :=
    hT.congr fun j => he j
  have hIp : Tendsto (fun j => ⟪(hm j).toLp _, Q.toLp _⟫_ℂ) atTop (𝓝 ⟪KirR.toLpK hf, Q.toLp _⟫_ℂ) :=
    hTp.inner (tendsto_const_nhds (x := Q.toLp _))
  have e : ∀ j, ⟪(hm j).toLp _, Q.toLp _⟫_ℂ =
      Arch.rsF s F (fun g => whit (gardF (α j) (ψ j)) (g, 1)) 1 := by
    intro j
    rw [L2.inner_def, Arch.rsF]
    simp only [mul_one]
    rw [iwInt_weightedKir]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hm j), MemLp.coeFn_toLp Q] with p hp hq
    rw [RCLike.inner_apply', hp, hq, mul_comm]
    rfl
  have e' : ⟪KirR.toLpK hf, Q.toLp _⟫_ℂ =
      iwInt (r + 1) (fun h => F (Arch.blkGL (r + 1) 1 h) * conj (f h)) (s - 1) := by
    rw [KirR.toLpK, L2.inner_def, iwInt_weightedKir]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (KirR.memLp_ccw hf), MemLp.coeFn_toLp Q] with p hp hq
    rw [RCLike.inner_apply', hp, hq, mul_comm]
  rw [e'] at hIp
  exact hIp.congr e

theorem exists_tate_bump {χ : ℝ → ℂ} (hχ : ContinuousOn χ {z | z ≠ 0}) (hχ1 : χ 1 = 1) :
    ∃ φ₀ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧ HasCompactSupport φ₀ ∧ (0 : ℝ) ∉ tsupport φ₀ ∧
      (∀ z, 0 ≤ φ₀ z) ∧ (∀ z, φ₀ z ≠ 0 → 0 < z) ∧ ∀ n : ℕ, ∀ t : ℝ, tate n χ φ₀ t ≠ 0 := by
  have hca : ContinuousAt χ 1 := hχ.continuousAt (isOpen_ne.mem_nhds one_ne_zero)
  have hev : ∀ᶠ z in nhds (1 : ℝ), 0 < (χ z).re :=
    hca.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by rw [Set.mem_ofPred_eq, hχ1, Complex.one_re]; exact one_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  let f : ContDiffBump (1 : ℝ) := ⟨δ' / 2, δ', half_pos hδ'0, half_lt_self hδ'0⟩
  have h0 : (0 : ℝ) ∉ tsupport f := by
    rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
    have : δ' ≤ 1 / 2 := min_le_right _ _
    norm_num
    linarith
  have hχ0 : ∀ z, f z ≠ 0 → 0 < (χ z).re := fun z hz => by
    have hzs : z ∈ Function.support f := hz
    rw [f.support_eq, Metric.mem_ball] at hzs
    exact hball (lt_of_lt_of_le hzs (min_le_left _ _))
  have hz₀ : 0 < f 1 := f.pos_of_mem_ball (Metric.mem_ball_self hδ'0)
  have hfpos : ∀ z, f z ≠ 0 → 0 < z := fun z hz => by
    have hzs : z ∈ Function.support f := hz
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq] at hzs
    have h1 : δ' ≤ 1 / 2 := min_le_right _ _
    have h2 := (abs_lt.mp hzs).1
    linarith
  refine ⟨f, f.contDiff, f.hasCompactSupport, h0, fun z => f.nonneg, hfpos, fun n t e => ?_⟩
  have h := tate_re_pos n hχ f.continuous f.hasCompactSupport h0 (fun z => f.nonneg) hχ0 hz₀ t
  rw [e] at h
  exact (lt_irrefl _ h)

theorem exists_normalized_eta {r : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : (Fin r → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ (∀ y, 0 ≤ η y) ∧
      tsupport η ⊆ Metric.closedBall 0 δ ∧ (∫ y, (η y : ℂ)) = 1 ∧ (∫⁻ y, ‖η y‖ₑ) = 1 := by
  obtain ⟨f, hfs, hf0, hft, hfi⟩ := exists_bump_eta (r := r) hδ
  let k := (∫ y, f y)⁻¹
  let η := fun y => k * f y
  have hfc : HasCompactSupport f := (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport f) hft
  have hηs : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.mul hfs
  have hηc : HasCompactSupport η := hfc.mul_left
  have hη0 : ∀ y, 0 ≤ η y := fun y => mul_nonneg (inv_nonneg.mpr hfi.le) (hf0 y)
  have hηt : tsupport η ⊆ Metric.closedBall 0 δ := (tsupport_mul_subset_right (f := fun _ => k) (g := f)).trans hft
  have hi : ∫ y, η y = 1 := by rw [show η = fun y => k * f y from rfl, integral_const_mul, inv_mul_cancel₀ hfi.ne']
  refine ⟨η, hηs, hηc, hη0, hηt, ?_, ?_⟩
  · rw [integral_complex_ofReal, hi, Complex.ofReal_one]
  · rw [← ofReal_integral_norm_eq_lintegral_enorm (hηs.continuous.integrable_of_hasCompactSupport hηc)]
    simp_rw [Real.norm_of_nonneg (hη0 _)]
    rw [hi, ENNReal.ofReal_one]

theorem integrable_rsArch_tate_of_inner {r : ℕ} {ε : ℂ} (hε : starRingEnd ℂ ε = -ε) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hWc : Continuous W) (hW'c : Continuous W') (hW : Whit ε W) (hW' : Whit ε W')
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦc : Continuous Φ) {χ : ℝ → ℂ}
    (hχ : ContinuousOn χ {z | z ≠ 0})
    {φ₀ : ℝ → ℝ} (hφ : Continuous φ₀) (hφc : HasCompactSupport φ₀) (h0 : (0 : ℝ) ∉ tsupport φ₀)
    (hcen : ∀ z : ℝ, φ₀ z ≠ 0 → ∀ g g' : GL (Fin (r + 1)) ℝ,
      (g' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = z • (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →
        W g' * starRingEnd ℂ (W' g') = χ z * (W g * starRingEnd ℂ (W' g)))
    {η : (Fin r → ℝ) → ℝ} (hη : Continuous η)
    (hΦ : ∀ z : ℝ, z ≠ 0 → ∀ y : Fin r → ℝ,
      Φ (WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j) = φ₀ z * η y)
    (s : ℂ) (hf2i : Integrable (fun x : (Fin r → ℝ) × ((Fin r → ℝ) × Ksub r) =>
      (η x.1 : ℂ) * rsG W W' x.1 x.2 *
      Complex.exp ((s - 1) * (∑ i, x.2.1 i : ℝ) - (rhoB x.2.1 : ℝ)))
      ((volume : Measure (Fin r → ℝ)).prod (iwMeas r))) :
    Integrable (fun p => W (iwPt p) * starRingEnd ℂ (W' (iwPt p)) *
      Φ (lastRowE (iwPt p)) * Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ)))
      (iwMeas (r + 1)) := by
  set F : GL (Fin (r + 1)) ℝ → ℂ := fun g => W g * starRingEnd ℂ (W' g) * Φ (lastRowE g)
    with hFdef
  have hL : Continuous fun g : GL (Fin (r + 1)) ℝ => lastRowE g :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (r + 1) => ℝ)).comp
      (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last r) j)
  have hFc : Continuous F :=
    (hWc.mul (Complex.continuous_conj.comp hW'c)).mul (hΦc.comp hL)
  have hFu : ∀ u g : GL (Fin (r + 1)) ℝ, UnipU u → F (u * g) = F g := fun u g hu =>
    rsF_unipU hε hW hW' Φ u g hu
  set σ := s.re with hσ
  set H : GL (Fin (r + 1)) ℝ → ℝ≥0∞ := fun g => ENNReal.ofReal (‖F g‖ *
    Real.exp (σ * Real.log |((g : GL (Fin (r + 1)) ℝ) : Measure.Mat (r + 1)).det|))
    with hHdef
  have hHm : Measurable H := ENNReal.measurable_ofReal.comp (hFc.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul ((Continuous.matrix_det
      Units.continuous_val).abs.log fun g => abs_ne_zero.mpr (Arch.det_ne_zero_GL g))))).measurable
  have hHu : ∀ u g : GL (Fin (r + 1)) ℝ, UnipU u → H (u * g) = H g := fun u g hu => by
    simp only [hHdef, hFu u g hu, Units.val_mul, Matrix.det_mul, det_eq_one_of_unipU hu, one_mul]
  have hcont : Continuous fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) =>
      F (iwPt p) * Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ)) :=
    (hFc.comp (continuous_iwPt _)).mul (continuous_wgt (r + 1) s)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hpt : ∀ p : (Fin (r + 1) → ℝ) × Ksub (r + 1),
      ‖F (iwPt p) * Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))‖ₑ =
        ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) := fun p => by
    rw [← ofReal_norm, norm_mul, Complex.norm_exp, hHdef]
    dsimp only
    rw [abs_det_iwPt, Real.log_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hre : (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ) : ℂ).re = σ * ∑ i, p.1 i - rhoB p.1 := by
      simp [hσ]
    rw [hre, sub_eq_add_neg, Real.exp_add]
    ring
  set f1 : ℝ → ℂ := fun z =>
    tateF χ φ₀ z * Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) with hf1
  set f2 : (Fin r → ℝ) × ((Fin r → ℝ) × Ksub r) → ℂ := fun x =>
    (η x.1 : ℂ) * rsG W W' x.1 x.2 *
      Complex.exp ((s - 1) * (∑ i, x.2.1 i : ℝ) - (rhoB x.2.1 : ℝ)) with hf2
  obtain ⟨hTc, hTs, hTsupp⟩ := tateF_facts hχ hφ hφc h0
  have hTφ : tsupport (tateF χ φ₀) ⊆ tsupport φ₀ :=
    closure_minimal (fun z hz => hTsupp z hz) (isClosed_tsupport _)
  have hf1c : Continuous f1 := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := {z : ℝ | z ≠ 0}) ?_ isOpen_ne ?_
    · refine hTc.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (Real.continuousOn_log.comp continuous_abs.continuousOn
            fun z hz => abs_ne_zero.mpr hz)))))
    · intro z hz hz0
      exact h0 (hz0 ▸ hTφ (tsupport_mul_subset_left hz))
  have hf1i : Integrable f1 := hf1c.integrable_of_hasCompactSupport hTs.mul_right
  have hf2c : Continuous f2 :=
    ((Complex.continuous_ofReal.comp (hη.comp continuous_fst)).mul (continuous_rsG hWc hW'c)).mul
      ((continuous_wgt r (s - 1)).comp continuous_snd)
  have hpt2 : ∀ z : ℝ, z ≠ 0 → ∀ (y : Fin r → ℝ) (p : (Fin r → ℝ) × Ksub r),
      ENNReal.ofReal (|z|⁻¹) * (ENNReal.ofReal (Real.exp (-rhoB p.1)) *
        (ENNReal.ofReal (|((iwPt p : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) *
          H (tauG z y (iwPt p) 0))) = ‖f1 z‖ₑ * ‖f2 (y, p)‖ₑ := by
    intro z hz y p
    have hF0 : F (tauG z y (iwPt p) 0) = (χ z * ((φ₀ z : ℂ) * (η y : ℂ))) * rsG W W' y p := by
      simp only [hFdef, rsG]
      by_cases h0' : φ₀ z = 0
      · rw [lastRowE_tauG hz, hΦ z hz y, h0']
        simp
      · rw [hcen z h0' _ _ (val_tauG_zero hz y (iwPt p)), lastRowE_tauG hz, hΦ z hz y]
        ring
    have hd := Arch.det_ne_zero_GL (iwPt p)
    have hlog : Real.log |((tauG z y (iwPt p) 0 : GL (Fin (r + 1)) ℝ) : Measure.Mat (r + 1)).det| =
        ((r + 1 : ℕ) : ℝ) * Real.log |z| + ∑ i, p.1 i := by
      rw [val_tauG, det_tMat, nz_of_ne hz, det_ev, abs_mul, abs_pow,
        Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hz)) (abs_ne_zero.mpr hd), Real.log_pow,
        abs_det_iwPt, Real.log_exp]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      hHdef]
    dsimp only
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
    congr 1
    rw [hF0, hlog, abs_det_iwPt, hf1, hf2]
    dsimp only
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, tateF,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, mul_zero, sub_zero, ← hσ, abs_div, abs_abs]
    rw [mul_add, Real.exp_add, sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add,
      Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp
  have hE := lintegral_iwMeas_tate hHm hHu
  have hY : (∫⁻ zy : ℝ × (Fin r → ℝ), ENNReal.ofReal (|zy.1|⁻¹) *
      ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) *
        (ENNReal.ofReal (|((iwPt p : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) *
          H (tauG zy.1 zy.2 (iwPt p) 0)) ∂iwMeas r) < ⊤ := by
    calc _ = ∫⁻ zy : ℝ × (Fin r → ℝ), ‖f1 zy.1‖ₑ * ∫⁻ p, ‖f2 (zy.2, p)‖ₑ ∂iwMeas r := by
          refine lintegral_congr_ae (ae_fst_ne_zero.mono fun zy hz => ?_)
          dsimp only
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ enorm_ne_top]
          exact lintegral_congr fun p => hpt2 zy.1 hz zy.2 p
      _ = (∫⁻ z, ‖f1 z‖ₑ) * ∫⁻ x, ‖f2 x‖ₑ ∂((volume : Measure (Fin r → ℝ)).prod (iwMeas r)) := by
          rw [Measure.volume_eq_prod ℝ (Fin r → ℝ),
            lintegral_prod_mul hf1c.enorm.measurable.aemeasurable
              (hf2c.enorm.measurable.lintegral_prod_right').aemeasurable,
            lintegral_prod _ hf2c.enorm.measurable.aemeasurable]
      _ < ⊤ := ENNReal.mul_lt_top hf1i.2 hf2i.2
  have hfin : ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) ∂iwMeas (r + 1) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (by rw [hE]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hY.ne)
      iwC_coe_ne_zero
  exact (lintegral_congr hpt).trans_lt hfin

theorem Ew_zero_eq {r : ℕ} (s : ℂ) (y : Fin r → ℝ) :
    Ew s 0 y = Complex.exp ((s - 1) * (∑ i, y i : ℝ) - (rhoB y : ℝ)) := by
  rw [Ew]
  have e : ∑ i, wS s i * (y i : ℂ) = (s - 1) * ((∑ i, y i : ℝ) : ℂ) - ((rhoB y : ℝ) : ℂ) := by
    rw [rhoB_lin]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wS, w0]
    push_cast
    ring
  have ht : tmono (0 : Fin r → ℕ) (Fin.snoc (α := fun _ => ℝ) y 0) = 1 := by
    simp [tmono, rootForm]
  rw [e, ht, mul_one]

theorem integrable_rsG_of_kClass {r : ℕ} {ε : ℂ} (hε0 : ε ≠ 0) {c c' : ℕ → ℂ}
    {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : KClass ε c W) (hW' : KClass ε c' W')
    {η : (Fin r → ℝ) → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun x : (Fin r → ℝ) × ((Fin r → ℝ) × Ksub r) =>
      (η x.1 : ℂ) * rsG W W' x.1 x.2 *
      Complex.exp ((s - 1) * (∑ i, x.2.1 i : ℝ) - (rhoB x.2.1 : ℝ)))
      ((volume : Measure (Fin r → ℝ)).prod (iwMeas r)) := by
  let f := fun x : (Fin r → ℝ) × ((Fin r → ℝ) × Ksub r) => (η x.1 : ℂ) * rsG W W' x.1 x.2 *
      Complex.exp ((s - 1) * (∑ i, x.2.1 i : ℝ) - (rhoB x.2.1 : ℝ))
  have hfc : Continuous f := ((Complex.continuous_ofReal.comp (hη.comp continuous_fst)).mul
    (continuous_rsG hW.smooth.continuous hW'.smooth.continuous)).mul ((continuous_wgt r (s - 1)).comp continuous_snd)
  refine ⟨hfc.aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖f x‖ₑ ∂((volume : Measure (Fin r → ℝ)).prod (iwMeas r)) < ⊤
  rw [lintegral_prod _ hfc.enorm.measurable.aemeasurable]
  let b := bW s.re (0 : Fin r → ℕ)
  have hb : ∀ l, 0 ≤ b l := fun l => by
    simp only [b, bW, Pi.zero_apply, Nat.cast_zero, add_zero]
    exact mul_nonneg (sub_nonneg.mpr hs.le) (zero_le_one.trans (one_le_nl l))
  set N := ⌈∑ l, b l⌉₊
  have hbN : ∀ l, b l ≤ N := fun l =>
    (Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ l)).trans (Nat.le_ceil _)
  let L := N * r
  obtain ⟨R, hR⟩ := hηc.isCompact.isBounded.exists_norm_le
  let B := ((((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * R) ^ 2) ^ L
  let M := Cst (r := r) ε N [] [] * ((eW r L).card * (ENNReal.ofReal B * BT L W)) *
    ((eW r L).card * (ENNReal.ofReal B * BT L W'))
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (Cst_ne_top _ _ _ _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (BT_ne_top hW L)))) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BT_ne_top hW' L)))
  have hbd : ∀ y ∈ tsupport η,
      ∫⁻ q, ‖rsG W W' y q * Ew s 0 q.1‖ₑ ∂iwMeas r ≤ M := by
    intro y hy
    have e : ∀ q, rsG W W' y q = rk [] (rTr (uBar y) W) q * conj (rk [] (rTr (uBar y) W') q) := by
      intro q
      simp only [rsG, rk_nil, rTr]
    simp_rw [e]
    rw [lint_eq [] [] (hW.tr _).smooth (hW'.tr _).smooth s 0]
    refine (est hε0 (hW.tr _).smooth (hW.tr _).whit (hW'.tr _).smooth [] [] N b hb hbN
      (L := L) (by simp [L]) (by simp)).trans ?_
    have hbet : ENNReal.ofReal (bet (uBar y) ^ L) ≤ ENNReal.ofReal B :=
      ENNReal.ofReal_le_ofReal (bet_uBar_pow_le (hR y hy) L)
    exact mul_le_mul' (mul_le_mul' le_rfl ((sum_kirN_le_BT L _).trans ((BT_rTr_le hW.smooth L _).trans
      (mul_le_mul_right (mul_le_mul_left hbet _) _)))) ((sum_kirN_le_BT L _).trans ((BT_rTr_le hW'.smooth L _).trans
        (mul_le_mul_right (mul_le_mul_left hbet _) _)))
  calc (∫⁻ y, ∫⁻ q, ‖f (y, q)‖ₑ ∂iwMeas r) ≤ ∫⁻ y, ‖η y‖ₑ * M := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ tsupport η
        · have e : ∀ q : (Fin r → ℝ) × Ksub r, ‖f (y, q)‖ₑ = ‖η y‖ₑ * ‖rsG W W' y q * Ew s 0 q.1‖ₑ := by
            intro q
            simp only [f, ← Ew_zero_eq, mul_assoc, ← ofReal_norm, norm_mul, Complex.norm_real]
            rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
          simp_rw [e]
          rw [lintegral_const_mul' _ _ enorm_ne_top]
          exact mul_le_mul_right (hbd y hy) _
        · simp [f, image_eq_zero_of_notMem_tsupport hy]
      _ < ⊤ := by
        rw [lintegral_mul_const' _ _ hM]
        exact ENNReal.mul_lt_top (hη.integrable_of_hasCompactSupport hηc).2 hM.lt_top

theorem HGood_eta_limit {r : ℕ} {ε : ℂ} {c c' : ℕ → ℂ} {A : ℝ} {P : Polynomial ℂ}
    {H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ}
    (hH : HGood ε c c' A P H) {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : KClass ε c W)
    {W' : ℕ → GL (Fin (r + 1)) ℝ → ℂ} (hW' : ∀ j, KClass ε c' (W' j))
    (hBT : ∀ L, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ j in atTop, BT L (W' j) ≤ B)
    {η : ℕ → (Fin r → ℝ) → ℝ} (hη : ∀ j, Continuous (η j))
    (hηsub : ∀ j, tsupport (η j) ⊆ Metric.closedBall 0 (((j : ℝ) + 1)⁻¹))
    (hηI : ∀ j, (∫ y, (η j y : ℂ)) = 1) (hηN : ∀ j, (∫⁻ y, ‖η j y‖ₑ) = 1)
    {G : ℂ → ℂ} {Cs : Set ℂ} (hCs : IsCompact Cs) (hCsD : Cs ⊆ {s | A < s.re})
    (hU : TendstoUniformlyOn (fun j s => H s W (W' j)) G atTop Cs) :
    TendstoUniformlyOn (fun j s => etaH H (η j) s W (W' j)) G atTop Cs := by
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  obtain ⟨L, C, hC, h⟩ := hH.etaH_approx hCs hCsD
  obtain ⟨B, hB, hBe⟩ := hBT L
  let M := C * BT L W * B
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (BT_ne_top hW L)) hB
  intro δ hδ
  have hδj : Tendsto (fun j : ℕ => (((j : ℝ) + 1)⁻¹) * M.toReal) atTop (𝓝 0) := by
    simpa only [zero_mul, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const M.toReal
  filter_upwards [hU (δ / 2) (half_pos hδ), hBe, hδj.eventually (gt_mem_nhds (half_pos hδ))] with j hj hbj hsj s hs
  have hδ1 : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hE := h W (W' j) hW (hW' j) (η j) (hη j) _ hδ1 (hηsub j) s hs
  rw [hηI j, hηN j, one_mul, mul_one] at hE
  have hE' : ‖etaH H (η j) s W (W' j) - H s W (W' j)‖ₑ ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * M := by
    refine hE.trans ?_
    rw [show C * ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * BT L W * BT L (W' j) =
      ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * (C * BT L W * BT L (W' j)) by ac_rfl]
    exact mul_le_mul_right (mul_le_mul_right hbj _) _
  have hn := norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hE'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hn
  have he : dist (etaH H (η j) s W (W' j)) (H s W (W' j)) < δ / 2 := by
    rw [dist_eq_norm]
    exact hn.trans_lt hsj
  rw [dist_comm] at he
  exact (dist_triangle _ (H s W (W' j)) _).trans_lt (by linarith [he, hj s hs])

theorem uniform_mul_fixed {G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {T : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hT : ContinuousOn T K) (hF : TendstoUniformlyOn F G atTop K) :
    TendstoUniformlyOn (fun j s => T s * F j s) (fun s => T s * G s) atTop K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hT
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro δ hδ
  filter_upwards [hF (δ / M) (div_pos hδ hM)] with j hj s hs
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have hd := hj s hs
  rw [dist_eq_norm] at hd
  calc ‖T s‖ * ‖G s - F j s‖ ≤ M * ‖G s - F j s‖ :=
        mul_le_mul_of_nonneg_right ((hB s hs).trans (le_max_left _ _)) (norm_nonneg _)
    _ < M * (δ / M) := mul_lt_mul_of_pos_left hd hM
    _ = δ := by field_simp

def ArchPkgOn (m : ℕ) (y a : ℝ) : Prop :=
  ∀ (V W V' W' : Submodule ℂ (AdelicGL (m + 2) → ℂ)) (φ₁ φ₂ : AdelicGL (m + 2) → ℂ) (τ τ' : ℝ)
    (N : ℕ) (β γ : ℕ → Fin (m + 2) → ℂ) (L J : Place → ℕ),
    KirHyp V W φ₁ τ → KirHyp V' W' φ₂ τ' →
    (∀ v : Place, N ≤ pr v → ExactAt φ₁ (pr v) (β (pr v))) →
    (∀ v : Place, N ≤ pr v → ExactAt φ₂ (pr v) (γ (pr v))) →
    (∀ v ∈ JPSS.smallS N, 1 ≤ J v ∧ J v ≤ L v) →
    BadCls (JPSS.smallS N) L J φ₁ → BadCls (JPSS.smallS N) L J φ₂ →
    (∃ g : GL (Fin (m + 2)) ℝ, whit φ₁ (g, 1) ≠ 0) → (∃ g : GL (Fin (m + 2)) ℝ, whit φ₂ (g, 1) ≠ 0) →
    (∀ ψ ∈ TrSpan φ₁, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK m)) →
    (∀ ψ ∈ TrSpan φ₂, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK m)) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ ψ₁ ∈ TrSpan φ₁, ∀ ψ₂ ∈ TrSpan φ₁,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK m =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (m + 2)) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ ψ₁ ∈ TrSpan φ₂, ∀ ψ₂ ∈ TrSpan φ₂,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK m =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (m + 2)) →
    ∃ Fm : ArchFam m y τ τ' φ₁ φ₂,
      (∀ t, Differentiable ℂ (Fm.P t)) ∧
      ∀ t i, AnalyticOnNhd ℂ (fun s => Fm.P t s * Fm.A t i s) {s : ℂ | a < s.re}

theorem archPkgOn (m : ℕ) {y a : ℝ} (hy : 0 < y) (ha : a ≤ 0) : ArchPkgOn m y a := by
  classical
  intro V W V' W' φ₁ φ₂ τ τ' N β γ L J hK₁ hK₂ hE₁ hE₂ hJ hcl₁ hcl₂ hne₁ hne₂ hL₁ hL₂ hcore₁ hcore₂
  obtain ⟨κ₁, hκ₁, hK0₁⟩ := hcore₁
  obtain ⟨κ₂, hκ₂, hK0₂⟩ := hcore₂
  let ε : ℂ := -(2 * Real.pi * Complex.I)
  have hε0 : ε ≠ 0 := neg_ne_zero.mpr Complex.two_pi_I_ne_zero
  have hεr : ε.re = 0 := by simp [ε, Complex.mul_re]
  let F : GL (Fin (m + 2)) ℝ → ℂ := fun g => whit φ₁ (g, 1)
  have hφ₁T := mem_trSpan_of_archSpan (self_mem_archSpan φ₁)
  obtain ⟨c₁, hc₁⟩ := hK₁.casimir_eq
  obtain ⟨c₂, hc₂⟩ := hK₂.casimir_eq
  have hF : KClass ε c₁ F := kClass_of_trSpan hK₁ hL₁ hκ₁ hK0₁ hc₁ hφ₁T
  have hq : ∃ q : (Fin (m + 1) → ℝ) × Ksub (m + 1), kirF φ₁ (iwPt q) ≠ 0 := by
    by_contra! h
    have hφ0 : φ₁ ≠ 0 := by
      obtain ⟨g, hg⟩ := hne₁
      intro e
      rw [e, whit_zero] at hg
      exact hg rfl
    have hA := hK₁.rep.1 φ₁ hK₁.mem
    have hip := ip_self_ne_zero (by omega) (RSGlobal.continuous_of_isAutomorphicForm hA) hA.rational
      hK₁.cent.realCentral (RSGlobal.admissible_cusp hK₁.rep (by omega) hK₁.mem
        (hK₁.cusp φ₁ hK₁.mem) hA.toSmoothAuto).integrable hφ0
    have he := hK0₁ φ₁ hφ₁T φ₁ hφ₁T
    simp only [h, zero_mul, integral_zero] at he
    exact hip ((mul_eq_zero.mp he.symm).resolve_left (Complex.ofReal_ne_zero.mpr hκ₁.ne'))
  obtain ⟨q, hq⟩ := hq
  have hF₀ : Smooth (fun g => F (Arch.blkGL (m + 1) 1 g)) := Arch.KirLie.smooth_comp_blkGL hF.smooth
  have hFw₀ : Whit ε (fun g => F (Arch.blkGL (m + 1) 1 g)) := by
    intro u g hu
    change F (Arch.blkGL (m + 1) 1 (u * g)) = _
    rw [map_mul, hF.whit _ _ (isUnipR_blk (k' := 0) ⟨hu.2, hu.1⟩)]
    change psiR (r := m + 1) ε (blkHom (m + 1) 1 u.val) * _ = _
    rw [psiR_blk (k' := 0)]
  obtain ⟨f, hf, hfre, hfq⟩ := kirillov_test_nonzero hεr hF₀ hFw₀ (show F (Arch.blkGL (m + 1) 1 (iwPt q)) ≠ 0 from hq)
  let R : ℂ → ℂ := fun s => iwInt (m + 1) (fun g => F (Arch.blkGL (m + 1) 1 g) * conj (f g)) (s - 1)
  obtain ⟨Bf, hBf⟩ := hf.2.2
  let Cq : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ => Icc (-Bf) Bf
  have hCq : IsCompact Cq := isCompact_univ_pi fun _ => isCompact_Icc
  have hRfun : Continuous (fun g => F (Arch.blkGL (m + 1) 1 g) * conj (f g)) :=
    hF₀.continuous.mul (Complex.continuous_conj.comp hf.1.continuous)
  have hRsup : ∀ p, F (Arch.blkGL (m + 1) 1 (iwPt p)) * conj (f (iwPt p)) ≠ 0 → p.1 ∈ Cq := by
    intro p hp i hi
    exact abs_le.mp (hBf p (by contrapose! hp; simp [hp]) i)
  have hRd : Differentiable ℂ R := (iwInt_entire hRfun hCq hRsup).comp (differentiable_id.sub_const 1)
  have hRn : ∀ t : ℝ, R t ≠ 0 := by
    intro t ht
    have hpos := iwInt_re_pos hRfun hfre hCq hRsup hfq (t - 1)
    change iwInt (m + 1) _ ((t : ℂ) - 1) = 0 at ht
    rw [Complex.ofReal_sub, Complex.ofReal_one, ht, Complex.zero_re] at hpos
    exact (lt_irrefl 0 hpos)
  let v := (kirTe hK₂ hL₂ hκ₂ hK0₂ hne₂).symm (KirR.toLpK hf)
  have hv : SmoothVec hK₂ v := smoothVec_of_kirSmooth hK₂ hL₂ hκ₂ hK0₂ hne₂ ⟨f, hf, rfl⟩
  obtain ⟨α, hαs, hαc, ψ, hconv⟩ := gard_approx_seq hK₂ hv
  let U : ℕ → KirH φ₂ := fun j => gard hK₂ (continuous_of_smooth (hαs j)) (hαc j) (kirE hK₂ (ψ j))
  have hU : Tendsto U atTop (𝓝 v) := by
    have hm : ([] : Wl (m + 1)) ∈ eW (m + 1) 0 := by simp [eW, eWord]
    exact hconv 0 [] hm
  let F' : ℕ → GL (Fin (m + 2)) ℝ → ℂ := fun j g => whit (gardF (α j) (ψ j)) (g, 1)
  have hF' : ∀ j, KClass ε c₂ (F' j) := fun j => kClass_of_gard hK₂ hL₂ hκ₂ hK0₂ hc₂ (hαs j) (hαc j) (ψ j).2
  have hclose : ∀ L w, w ∈ eW (m + 1) L → ∀ δ > (0 : ℝ), ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      kirN (Rw w (F' i - F' j)) ≤ ENNReal.ofReal δ := by
    intro ℓ w hw δ hδ
    have hv := hconv ℓ w hw
    have hC : CauchySeq (fun j => dpiW hK₂ w (U j)) := hv.cauchySeq
    rw [Metric.cauchySeq_iff] at hC
    obtain ⟨J, hJ⟩ := hC (δ / Real.sqrt κ₂) (div_pos hδ (Real.sqrt_pos.mpr hκ₂))
    refine ⟨J, fun i hi j hj => ?_⟩
    rw [show kirN (Rw w (F' i - F' j)) = _ from
      kirN_sub_gard hK₂ hL₂ hκ₂ hK0₂ (hαs i) (hαc i) (hαs j) (hαc j) (ψ i).2 (ψ j).2 w]
    apply ENNReal.ofReal_le_ofReal
    have hb := hJ i hi j hj
    rw [dist_eq_norm] at hb
    change Real.sqrt κ₂ * ‖dpiW hK₂ w (U i) - dpiW hK₂ w (U j)‖ ≤ δ
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hκ₂)).mp hb.le
  have hBT : ∀ L, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ j in atTop, BT L (F' j) ≤ B := by
    intro ℓ
    let b : Wl (m + 1) → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.sqrt κ₂ * (‖dpiW hK₂ w v‖ + 1))
    refine ⟨∑ w ∈ eW (m + 1) ℓ, b w, ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top), ?_⟩
    have he : ∀ w ∈ eW (m + 1) ℓ, ∀ᶠ j in atTop, ∀ g, kirN (rTr g (Rw w (F' j))) ≤ b w := by
      intro w hw
      filter_upwards [(hconv ℓ w hw).norm.eventually (gt_mem_nhds (lt_add_one ‖dpiW hK₂ w v‖))] with j hj g
      change eLpNorm _ 2 (μK m) ≤ b w
      rw [kirN_gardF hK₂ hL₂ hκ₂ hK0₂ (hαs j) (hαc j) (ψ j).2 w g]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hj.le (Real.sqrt_nonneg _))
    filter_upwards [(eW (m + 1) ℓ).eventually_all.mpr he] with j hj
    exact iSup_le fun g => sum_le_sum fun w hw => hj w hw g
  obtain ⟨P, hP, H, hH⟩ := exists_HGood (r := m + 1) hε0 c₁ c₂ a
  let D₀ : Set ℂ := {s | a < s.re}
  have hD₀ : IsOpen D₀ := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨G, hG, hGU⟩ := HGood_limit hH hF hF' hclose
  have hPG : ∀ s ∈ D₀, G s = P.eval s * R s := by
    have hd : Differentiable ℂ (fun s => P.eval s * R s) := (Polynomial.differentiable P).mul hRd
    refine (hG.eqOn_of_preconnected_of_frequently_eq (fun z _ => hd.analyticAt z)
      (convex_halfSpace_re_gt a).isPreconnected (z₀ := 2) (by change a < (2 : ℂ).re; simp only [Complex.re_ofNat]; linarith) ?_)
    apply Filter.Eventually.frequently
    have h2 : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds h2] with s hs
    have hG' := hGU {s} isCompact_singleton (Set.singleton_subset_iff.mpr (show s ∈ D₀ from ha.trans_lt (zero_lt_one.trans hs)))
    have hg := hG'.tendsto_at (Set.mem_singleton s)
    have hR := rsF_tendsto_gard hK₂ hL₂ hκ₂ hK0₂ hne₂ hε0 hF hf hαs hαc ψ hU hs
    exact tendsto_nhds_unique hg ((hR.const_mul (P.eval s)).congr fun j => (hH.eq _ _ hF (hF' j) s hs).symm)
  let χ : ℝ → ℂ := fun z => ((|z| : ℝ) : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * Complex.I)
  have hχ : ContinuousOn χ {z | z ≠ 0} := continuousOn_absCpow _
  have hχ1 : χ 1 = 1 := by simp [χ]
  obtain ⟨φ₀, hφs, hφc, hφz, hφnonneg, hφpos, hφT⟩ := exists_tate_bump hχ hχ1
  choose η hηs hηc hηnonneg hηsub hηI hηN using fun j : ℕ => exists_normalized_eta (r := m + 1) (((j : ℝ) + 1)⁻¹) (by positivity)
  let Φ : ℕ → 𝓢(Eisenstein.Euc (m + 2), ℂ) := fun j =>
    (hasCompactSupport_tateFn hφc hφz (hηc j)).toSchwartzMap (contDiff_tateFn hφs hφz (hηs j))
  let T := tate (m + 2) χ φ₀
  have hTd : Differentiable ℂ T := tate_entire _ hχ hφs.continuous hφc hφz
  let G' := fun j s => T s * etaH H (η j) s F (F' j)
  have hG'h : ∀ j, AnalyticOnNhd ℂ (G' j) D₀ := fun j =>
    (hTd.differentiableOn.mul (hH.etaH_diff hF (hF' j) (hηs j).continuous (hηc j))).analyticOnNhd hD₀
  have hG'e : ∀ j s, 1 < s.re → G' j s = P.eval s * rsTate χ φ₀ (η j) F (F' j) s :=
    fun j s hs => hH.tate_etaH hF (hF' j) χ φ₀ (η j) hs
  choose A hAe hAreal using fun j => exists_A_of_G (P := P) (hG'e j)
  let K : ℂ → ℂ := fun s => (P ^ 2).eval s * (T s * R s)
  let δ := if τ = τ' then 1 else |τ - τ'| / (2 * (m + 2))
  have hδ : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · norm_num
    · positivity
  let D : Set ℂ := {s | 0 < s.re} ∩ ({s | -δ < s.im} ∩ {s | s.im < δ})
  have hD : IsOpen D := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hDD : D ⊆ D₀ := fun _ hs => ha.trans_lt hs.1
  have hDt : ∀ t : ℝ, y ≤ t → (t : ℂ) ∈ D := by
    intro t ht
    exact ⟨by simpa [D₀] using hy.trans_le ht, by simpa using neg_lt_zero.mpr hδ, by simpa using hδ⟩
  have hDshift : ∀ s ∈ D, s + ((τ - τ' : ℝ) : ℂ) * Complex.I / ((m + 1 + 1 : ℕ) : ℂ) = 1 → s = 1 := by
    intro s hs he
    by_cases ht : τ = τ'
    · simpa [ht] using he
    · exfalso
      have hi := congrArg Complex.im he
      rw [show ((m + 1 + 1 : ℕ) : ℂ) = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring] at hi
      simp only [Complex.add_im, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.one_im] at hi
      have hδ' : δ = |τ - τ'| / (2 * (m + 2)) := ite_eq_right ht
      have h : |s.im| < δ := abs_lt.mpr ⟨hs.2.1, hs.2.2⟩
      rw [hδ'] at h
      rw [show s.im = -((τ - τ') / (m + 2)) by linarith only [hi]] at h
      rw [abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 2)] at h
      have hn : 0 < |τ - τ'| := abs_pos.mpr (sub_ne_zero.mpr ht)
      have hd : 0 < (m : ℝ) + 2 := by positivity
      field_simp at h
      nlinarith
  have hP2d : Differentiable ℂ ((P ^ 2).eval) := Polynomial.differentiable _
  have hP₂nonzero : ∃ z : ℂ, (P ^ 2).eval z ≠ 0 := by
    by_contra! hz
    have hh : P ^ 2 = 0 := Polynomial.funext fun z => by simpa using hz z
    exact (pow_ne_zero 2 hP) hh
  obtain ⟨z, hz⟩ := hP₂nonzero
  have hP2h : AnalyticOnNhd ℂ ((P ^ 2).eval) Set.univ := fun w _ => hP2d.analyticAt w
  have hZ : analyticOrderAt ((P ^ 2).eval) z = 0 := (hP2d.analyticAt z).analyticOrderAt_eq_zero.mpr hz
  have hP2ord : ∀ t : ℝ, analyticOrderAt ((P ^ 2).eval) t ≠ ⊤ := fun t =>
    hP2h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z) (mem_univ _)
      (by rw [hZ]; exact ENat.zero_ne_top)
  refine ⟨{
    ι := ℕ, F := fun _ => atTop, neBot := fun _ => inferInstance, D := D, isOpen := hD,
    isPreconnected := ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt (-δ)).inter
      (convex_halfSpace_im_lt δ))).isPreconnected,
    mem := hDt, re_pos := fun s hs => hs.1, shift := hDshift,
    α := fun _ => α, ψ := fun _ j => ψ j, cont := fun _ j => (hαs j).continuous,
    supp := fun _ => hαc, smooth := fun _ => hαs, tr := fun _ j => (ψ j).2,
    Φ := fun _ => Φ, nonneg := fun _ _ => Eventually.of_forall fun j x => tateFn_nonneg hφnonneg (hηnonneg j) x,
    C := fun _ _ => ((iwC (haarB (m + 1)) : ℝ) : ℂ) / ((iwC (haarB (m + 2)) : ℝ) : ℂ),
    c := fun _ _ => 1, A := fun _ => A, P := fun _ => (P ^ 2).eval, H := fun _ => K,
    arch := ?_, C_ne := ?_, hP := fun _ _ s _ => hP2d.analyticAt s,
    hPt := fun t _ => hP2ord t, hPA := ?_, hlim := ?_, hH := ?_ }, fun _ => hP2d, ?_⟩
  · intro t ht
    refine Eventually.of_forall fun j σ hσ => ?_
    have hs : 1 < (σ : ℂ).re := by exact_mod_cast hσ
    rw [hAreal j σ hs]
    have hcent : ∀ z, φ₀ z ≠ 0 → ∀ g g' : GL (Fin (m + 2)) ℝ,
      (g' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) = z • (g : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) →
      F g' * conj (F' j g') = χ z * (F g * conj (F' j g)) := fun z hz g g' e =>
        whit_pair_central hK₁.cent (gardF_unitCentral hK₂ (hαs j).continuous (hαc j) (ψ j).2) 1 1 z (hφpos z hz) g g' e
    have hΦ : ∀ z : ℝ, z ≠ 0 → ∀ u : Fin (m + 1) → ℝ,
        Φ j (WithLp.toLp 2 fun i => z * Fin.snoc (α := fun _ => ℝ) u 1 i) = φ₀ z * η j u :=
      fun z hz u => tateFn_snoc φ₀ (η j) hz u
    have hint := integrable_rsArch_tate_of_inner conj_two_pi_I hF.smooth.continuous (hF' j).smooth.continuous
      hF.whit (hF' j).whit (Φ j).continuous hχ hφs.continuous hφc hφz hcent (hηs j).continuous hΦ σ
        (integrable_rsG_of_kClass hε0 hF (hF' j) (hηs j).continuous (hηc j) hs)
    exact eq_divC_mul (Complex.ofReal_ne_zero.mpr (by exact_mod_cast iwC_ne_zero (haarB (m + 2))))
      (rsArch_tate conj_two_pi_I hF.smooth.continuous (hF' j).smooth.continuous hF.whit (hF' j).whit
        (Φ j).continuous hcent hΦ σ hint)
  · exact fun _ _ => Eventually.of_forall fun _ => div_ne_zero
      (Complex.ofReal_ne_zero.mpr (by exact_mod_cast iwC_ne_zero (haarB (m + 1))))
      (Complex.ofReal_ne_zero.mpr (by exact_mod_cast iwC_ne_zero (haarB (m + 2))))
  · intro t ht
    refine Eventually.of_forall fun j => ?_
    rw [show (fun s => (P ^ 2).eval s * A j s) = fun s => P.eval s * G' j s from funext (hAe j)]
    exact ((Polynomial.differentiable P).differentiableOn.analyticOnNhd hD).mul ((hG'h j).mono hDD)
  · intro t ht
    obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.mp hD _ (hDt t ht)
    let U := Metric.closedBall (t : ℂ) (ρ / 2)
    have hUD : U ⊆ D₀ := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans (hρD.trans hDD)
    have hUc : IsCompact U := isCompact_closedBall _ _
    have he := HGood_eta_limit hH hF hF' hBT (fun j => (hηs j).continuous) hηsub hηI hηN hUc hUD (hGU U hUc hUD)
    have he' := uniform_mul_fixed hUc (((Polynomial.differentiable P).mul hTd).continuous.continuousOn) he
    refine ⟨U, Metric.closedBall_mem_nhds _ (half_pos hρ), ?_⟩
    rw [show (fun j s => 1 * ((P ^ 2).eval s * A j s)) = fun j s => (P.eval s * T s) * etaH H (η j) s F (F' j) by
      funext j s; rw [one_mul, hAe]; simp only [G']; ring]
    refine he'.congr_right fun s hs => ?_
    change P.eval s * T s * G s = K s
    rw [hPG s (hUD hs)]
    simp only [K, Polynomial.eval_pow]
    ring
  · intro t ht
    have h0 : (T (t : ℂ) * R t) ≠ 0 := mul_ne_zero (hφT _ _) (hRn t)
    change analyticOrderAt ((P ^ 2).eval * (T * R)) (t : ℂ) ≤ analyticOrderAt ((P ^ 2).eval) (t : ℂ)
    have hO : analyticOrderAt (T * R) (t : ℂ) = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h0)
    rw [analyticOrderAt_mul (hP2d.analyticAt _) ((hTd.mul hRd).analyticAt _), hO, add_zero]
  · intro t j
    dsimp only
    rw [show (fun s => (P ^ 2).eval s * A j s) = fun s => P.eval s * G' j s from funext (hAe j)]
    exact ((Polynomial.differentiable P).differentiableOn.analyticOnNhd hD₀).mul (hG'h j)

theorem archPkg (m : ℕ) {y : ℝ} (hy : 0 < y) : ArchPkg m y := by
  intro V W V' W' φ₁ φ₂ τ τ' N β γ L J hK₁ hK₂ hE₁ hE₂ hJ hcl₁ hcl₂ hne₁ hne₂ hL₁ hL₂ hcore₁ hcore₂
  obtain ⟨Fm, _, _⟩ := archPkgOn m hy (le_rfl : (0 : ℝ) ≤ 0)
    V W V' W' φ₁ φ₂ τ τ' N β γ L J hK₁ hK₂ hE₁ hE₂ hJ hcl₁ hcl₂ hne₁ hne₂ hL₁ hL₂ hcore₁ hcore₂
  exact ⟨Fm⟩

end Selberg.Automorphic.RS
