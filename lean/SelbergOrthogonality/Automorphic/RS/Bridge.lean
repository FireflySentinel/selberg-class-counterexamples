module

public import SelbergOrthogonality.Automorphic.RS.Polar
public import SelbergOrthogonality.Automorphic.Measure.Orbit
public import SelbergOrthogonality.Automorphic.RS.ConvFin

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal Selberg.Automorphic.Reduce
open Selberg.Automorphic.Eisenstein (Euc FinSB finPart ratToR)
open scoped ENNReal SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem adNorm_scal {t : ℝ} (ht : 0 < t) (x : AdelicGL n) :
    adNorm ((scal t x.1, x.2) : AdelicGL n) = t ^ n * adNorm x := by
  have e : ((scal t x.1, x.2) : AdelicGL n) = scA (Real.log t) x := by
    simp only [scA, Real.exp_log ht]
  rw [e, adNorm_scA, Real.exp_nat_mul, Real.exp_log ht]

theorem term_scal_one {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} {t : ℝ} (ht : 0 < t) (x : AdelicGL n) :
    term Φ Φf ((scal t x.1, x.2) : AdelicGL n) 1 (eLast n) = term Φ Φf x t (eLast n) := by
  simp only [term]
  rw [val_scal ht.ne', one_smul, Matrix.vecMul_smul, ← Matrix.smul_vecMul]

theorem measurable_term_one (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) :
    Measurable fun x : AdelicGL n => ‖term Φ Φf x 1 (eLast n)‖ := by
  simp only [norm_term_eq]
  exact ((continuous_phiLine Φ).measurable.comp (measurable_fst.prodMk measurable_const)).mul
    ((continuous_finPart Φf (eLast n)).measurable.comp measurable_snd).norm

theorem enorm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

theorem norm_cpow_I {t : ℝ} (ht : 0 < t) (δ : ℝ) : ‖(t : ℂ) ^ ((δ : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

theorem cpow_shift (hn : 0 < n) {t : ℝ} (ht : 0 < t) (σ δ : ℝ) :
    (t : ℂ) ^ ((n : ℂ) * ((σ : ℂ) + (δ : ℂ) * I / n) - 1) =
      (t : ℂ) ^ ((δ : ℂ) * I) * (((t ^ n) ^ σ * t⁻¹ : ℝ) : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (n : ℂ) * ((σ : ℂ) + (δ : ℂ) * I / n) - 1 =
      (δ : ℂ) * I + (((n : ℝ) * σ - 1 : ℝ) : ℂ) := by
    field_simp
    push_cast
    ring
  rw [e1, Complex.cpow_add _ _ (by exact_mod_cast ht.ne'), ← Complex.ofReal_cpow ht.le,
    Real.rpow_sub_one ht.ne', Real.rpow_natCast_mul ht.le, div_eq_mul_inv]

theorem lintegral_haarA_fs (hn : 0 < n) (H : Subgroup (GL (Fin n) ℚ)) {G : AdelicGL n → ℝ≥0∞}
    (hG : Measurable G) (hGs : ∀ t : ℝ, 0 < t → ∀ x : AdelicGL n, G (scal t x.1, x.2) = G x)
    (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ) :
    ∫⁻ x in fundH H, G x * ENNReal.ofReal ‖term Φ Φf x 1 (eLast n)‖ *
      ENNReal.ofReal (adNorm x ^ σ) ∂haarA n = ∫⁻ x in fundH H, G x * fs Φ Φf σ x ∂haar1 n := by
  rw [lintegral_fundH_haarA hn H (F := fun x => G x * ENNReal.ofReal ‖term Φ Φf x 1 (eLast n)‖ *
    ENNReal.ofReal (adNorm x ^ σ)) ((hG.mul (ENNReal.measurable_ofReal.comp
    (measurable_term_one Φ Φf))).mul (ENNReal.measurable_ofReal.comp
    (measurable_adNorm.pow_const σ)))]
  refine setLIntegral_congr_fun_ae (measurableSet_fundH H) ?_
  filter_upwards [ae_adNorm_haar1] with g hg _
  rw [← lintegral_term, ← lintegral_const_mul _ (f := fun t => ENNReal.ofReal
    (t ^ ((n : ℝ) * σ - 1) * ‖term Φ Φf g t (eLast n)‖)) (ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul (continuous_term Φ Φf g (eLast n)).norm.measurable))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hGs t ht, term_scal_one ht, adNorm_scal ht, hg, mul_one, mul_assoc, mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg ht.le n) σ),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 2
  rw [← Real.rpow_natCast_mul ht.le, Real.rpow_sub_one ht.ne']
  ring

theorem integral_haarA_fsC (hn : 0 < n) (H : Subgroup (GL (Fin n) ℚ)) {G : AdelicGL n → ℂ}
    (hG : Measurable G) {δ : ℝ}
    (hGs : ∀ t : ℝ, 0 < t → ∀ x : AdelicGL n,
      G (scal t x.1, x.2) = (t : ℂ) ^ ((δ : ℂ) * I) * G x)
    (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ)
    (hfin : ∫⁻ x in fundH H, ‖G x‖ₑ * fs Φ Φf σ x ∂haar1 n ≠ ⊤) :
    Integrable (fun x => G x * (‖term Φ Φf x 1 (eLast n)‖ : ℂ) * ((adNorm x ^ σ : ℝ) : ℂ))
      ((haarA n).restrict (fundH H)) ∧
    ∫ x in fundH H, G x * (‖term Φ Φf x 1 (eLast n)‖ : ℂ) * ((adNorm x ^ σ : ℝ) : ℂ) ∂haarA n =
      ∫ x in fundH H, G x * fsC Φ Φf ((σ : ℂ) + (δ : ℂ) * I / n) x ∂haar1 n := by
  set F : AdelicGL n → ℂ := fun x =>
    G x * (‖term Φ Φf x 1 (eLast n)‖ : ℂ) * ((adNorm x ^ σ : ℝ) : ℂ) with hFdef
  have hFm : Measurable F := (hG.mul (Complex.measurable_ofReal.comp
    (measurable_term_one Φ Φf))).mul (Complex.measurable_ofReal.comp
    (measurable_adNorm.pow_const σ))
  have hlin : ∫⁻ x in fundH H, ‖F x‖ₑ ∂haarA n =
      ∫⁻ x in fundH H, ‖G x‖ₑ * fs Φ Φf σ x ∂haar1 n := by
    have e : ∀ x, ‖F x‖ₑ = ‖G x‖ₑ * ENNReal.ofReal ‖term Φ Φf x 1 (eLast n)‖ *
        ENNReal.ofReal (adNorm x ^ σ) := fun x => by
      rw [hFdef, enorm_mul, enorm_mul, enorm_ofReal_nonneg (norm_nonneg _),
        enorm_ofReal_nonneg (Real.rpow_nonneg (adNorm_pos x).le σ)]
    simp only [e]
    refine lintegral_haarA_fs hn H hG.enorm (fun t ht x => ?_) Φ Φf σ
    rw [hGs t ht, enorm_mul, ← ofReal_norm, norm_cpow_I ht, ENNReal.ofReal_one, one_mul]
  have hint : IntegrableOn F (fundH H) (haarA n) :=
    ⟨hFm.aestronglyMeasurable, by
      show ∫⁻ x in fundH H, ‖F x‖ₑ ∂haarA n < ⊤
      rw [hlin]
      exact hfin.lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← integral_indicator (measurableSet_fundH H), integral_haarA hn
    ((integrable_indicator_iff (measurableSet_fundH H)).mpr hint),
    ← integral_indicator (measurableSet_fundH H)]
  refine integral_congr_ae ?_
  filter_upwards [ae_adNorm_haar1] with g hg
  by_cases hgm : g ∈ fundH H
  · have hmem : ∀ u, (fundH H).indicator F (scA u g) = F (scal (Real.exp u) g.1, g.2) :=
      fun u => indicator_of_mem ((scal_mem_fundH_iff H (Real.exp_pos u) g.1 g.2).mpr hgm) F
    simp only [hmem]
    rw [indicator_of_mem hgm]
    have e2 : ∫ u, F (scal (Real.exp u) g.1, g.2) =
        ∫ y in Ioi 0, (y⁻¹ : ℝ) • F (scal y g.1, g.2) := by
      refine Eq.trans ?_ (integral_comp_exp _)
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero u), one_smul]
    rw [e2, fsC, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hFdef]
    rw [hGs t ht, term_scal_one ht, adNorm_scal ht, hg, mul_one, cpow_shift hn ht σ δ,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  · have hnm : ∀ u, (fundH H).indicator F (scA u g) = 0 := fun u =>
      indicator_of_notMem (fun h => hgm ((scal_mem_fundH_iff H (Real.exp_pos u) g.1 g.2).mp h)) F
    simp only [hnm, integral_zero]
    rw [indicator_of_notMem hgm]

theorem stage_scal {M : ℕ} {f : GL (Fin n) ℝ → ℂ} {t : ℝ} {c : ℂ}
    (hf : ∀ y, f (scal t y) = c * f y) : ∀ d y, stage M f d (scal t y) = c * stage M f d y
  | 0, y => hf y
  | d + 1, y => by
    show colAvg M (n - 1 - d) (stage M f d) (scal t y) =
      c * colAvg M (n - 1 - d) (stage M f d) y
    unfold colAvg
    simp_rw [← scal_mul_left, stage_scal hf d, mul_assoc]
    exact torusAvg_const_mul c _

open Classical in
theorem whit_scal {φ : AdelicGL n → ℂ} {t : ℝ} {c : ℂ}
    (hcc : ∀ y h, φ (scal t y, h) = c * φ (y, h)) (g : AdelicGL n) :
    whit φ (scal t g.1, g.2) = c * whit φ g := by
  show (if h : ∃ M, 0 < M ∧ PerR M (fun y => φ (y, g.2)) then
      whitR (Classical.choose h) (fun y => φ (y, g.2)) (scal t g.1) else 0) =
    c * (if h : ∃ M, 0 < M ∧ PerR M (fun y => φ (y, g.2)) then
      whitR (Classical.choose h) (fun y => φ (y, g.2)) g.1 else 0)
  split_ifs with h
  · exact stage_scal (fun y => hcc y g.2) n g.1
  · rw [mul_zero]

theorem conj_cpow_I {t : ℝ} (ht : 0 < t) (τ : ℝ) :
    starRingEnd ℂ ((t : ℂ) ^ ((τ : ℂ) * I)) = (t : ℂ) ^ (((-τ : ℝ) : ℂ) * I) := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_conj,
    ← Complex.ofReal_log ht.le]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem whit_pair_scal {φ φ' : AdelicGL n → ℂ} {τ τ' : ℝ} (hτ : UnitCentral τ φ)
    (hτ' : UnitCentral τ' φ') (t : ℝ) (ht : 0 < t) (x : AdelicGL n) :
    whit φ (scal t x.1, x.2) * starRingEnd ℂ (whit φ' (scal t x.1, x.2)) =
      (t : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * I) * (whit φ x * starRingEnd ℂ (whit φ' x)) := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [whit_scal (fun y h => hτ t ht (y, h)) x, whit_scal (fun y h => hτ' t ht (y, h)) x, map_mul,
    conj_cpow_I ht]
  have e : (((τ - τ' : ℝ) : ℂ) * I) = (τ : ℂ) * I + ((-τ' : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.cpow_add _ _ h0]
  ring

theorem amgm_enorm (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

theorem admissible_of_le {μ : Measure (AdelicGL n)} {F G₁ G₂ : AdelicGL n → ℂ}
    (h₁ : Admissible μ G₁) (h₂ : Admissible μ G₂) (hF : AEStronglyMeasurable F μ) {a b : ℝ}
    (hle : ∀ g, ‖F g‖ ≤ a * ‖G₁ g‖ + b * ‖G₂ g‖) : Admissible μ F := by
  refine ⟨h₁.kf, hF, fun A => ?_⟩
  have hH : ∀ g : AdelicGL n, 0 ≤ realHeight g.1 ^ A := fun g =>
    pow_nonneg (by linarith [one_le_realHeight g.1]) A
  refine Integrable.mono' (((h₁.int A).const_mul a).add ((h₂.int A).const_mul b))
    (hF.norm.mul ((continuous_realHeight.comp continuous_fst).measurable.pow_const A).aestronglyMeasurable)
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hH g))]
  calc ‖F g‖ * realHeight g.1 ^ A ≤ (a * ‖G₁ g‖ + b * ‖G₂ g‖) * realHeight g.1 ^ A :=
        mul_le_mul_of_nonneg_right (hle g) (hH g)
    _ = a * (‖G₁ g‖ * realHeight g.1 ^ A) + b * (‖G₂ g‖ * realHeight g.1 ^ A) := by ring

theorem admissible_pair {φ φ' : AdelicGL n → ℂ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (hA1 : Admissible (rsMeasure n) fun g => φ g * starRingEnd ℂ (φ g))
    (hA2 : Admissible (rsMeasure n) fun g => φ' g * starRingEnd ℂ (φ' g)) :
    (∀ c : ℂ, Admissible (rsMeasure n)
      fun g => (φ + c • φ') g * starRingEnd ℂ ((φ + c • φ') g)) ∧
    Admissible (rsMeasure n) fun g => φ g * starRingEnd ℂ (φ' g) := by
  refine ⟨fun c => admissible_of_le hA1 hA2 ?_ (a := 2) (b := 2 * ‖c‖ ^ 2) fun g => ?_,
    admissible_of_le hA1 hA2 ?_ (a := 1) (b := 1) fun g => ?_⟩
  · have hψ : Continuous (φ + c • φ') := hφ.add (hφ'.const_smul c)
    exact (hψ.mul (Complex.continuous_conj.comp hψ)).aestronglyMeasurable
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_conj]
    have h1 : ‖φ g + c * φ' g‖ ≤ ‖φ g‖ + ‖c‖ * ‖φ' g‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    have h2 := mul_self_le_mul_self (norm_nonneg _) h1
    nlinarith [sq_nonneg (‖φ g‖ - ‖c‖ * ‖φ' g‖), norm_nonneg (φ g), norm_nonneg (φ' g),
      norm_nonneg c]
  · exact (hφ.mul (Complex.continuous_conj.comp hφ')).aestronglyMeasurable
  · simp only [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖φ g‖ - ‖φ' g‖), norm_nonneg (φ g), norm_nonneg (φ' g)]

theorem rsInt_eq_haarA (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {σ : ℝ} (hσ : 1 < σ) {φ φ' : AdelicGL n → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ') {τ τ' : ℝ}
    (hτ : UnitCentral τ φ) (hτ' : UnitCentral τ' φ')
    (hA1 : Admissible (rsMeasure n) fun g => φ g * starRingEnd ℂ (φ g))
    (hA2 : Admissible (rsMeasure n) fun g => φ' g * starRingEnd ℂ (φ' g)) :
    Integrable (fun x => whit φ x * starRingEnd ℂ (whit φ' x) *
      (‖term Φ Φf x 1 (eLast n)‖ : ℂ) * ((adNorm x ^ σ : ℝ) : ℂ))
      ((haarA n).restrict (fundH (Hj (n := n) 0))) ∧
    rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf
      ((σ : ℂ) + ((τ - τ' : ℝ) : ℂ) * I / n) =
      ∫ x in fundH (Hj (n := n) 0), whit φ x * starRingEnd ℂ (whit φ' x) *
        (‖term Φ Φf x 1 (eLast n)‖ : ℂ) * ((adNorm x ^ σ : ℝ) : ℂ) ∂haarA n := by
  have hre : 1 < ((σ : ℂ) + ((τ - τ' : ℝ) : ℂ) * I / n).re := by simpa using hσ
  obtain ⟨hA, hA'⟩ := admissible_pair (continuous_sA hφ (d := 0) (Nat.zero_le n))
    (continuous_sA hφ' (d := 0) (Nat.zero_le n)) hA1 hA2
  have hW := continuous_whit' hφ
  have hW' := continuous_whit' hφ'
  have hGm : Measurable fun x => whit φ x * starRingEnd ℂ (whit φ' x) :=
    (hW.mul (Complex.continuous_conj.comp hW')).measurable
  have f1 := (rsInt_eq_whit hn hΦ hΦf hσ hφ hc hA1).1
  have f2 := (rsInt_eq_whit hn hΦ hΦf hσ hφ' hc' hA2).1
  have hfin : ∫⁻ x in fundH (Hj (n := n) 0), ‖whit φ x * starRingEnd ℂ (whit φ' x)‖ₑ *
      fs Φ Φf σ x ∂haar1 n ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f1, f2⟩) ?_
    rw [← lintegral_add_left (f := fun x => ‖whit φ x‖ₑ ^ 2 * fs Φ Φf σ x)
      ((hW.measurable.enorm.pow_const 2).mul (measurable_fs Φ Φf σ))]
    refine lintegral_mono fun x => ?_
    rw [← add_mul, enorm_mul, ← ofReal_norm (starRingEnd ℂ _), Complex.norm_conj, ofReal_norm]
    gcongr
    exact amgm_enorm _ _
  obtain ⟨hI, hE⟩ := integral_haarA_fsC hn (Hj 0) hGm (whit_pair_scal hτ hτ') Φ Φf σ hfin
  refine ⟨hI, ?_⟩
  rw [hE]
  exact (rsInt_eq_whitC hn hΦ hΦf hre hφ hφ' hc hc' hA hA').2

end Selberg.Automorphic.RS
