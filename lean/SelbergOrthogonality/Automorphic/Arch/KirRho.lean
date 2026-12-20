module

public import SelbergOrthogonality.Automorphic.Arch.KirDense
public import SelbergOrthogonality.Automorphic.Arch.TateUnfold
public import SelbergOrthogonality.Automorphic.Arch.RSIwasawa
public import SelbergOrthogonality.Automorphic.Cusp.ConstantTerm
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Matrix
open scoped ENNReal NNReal

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

namespace KirR

variable {m : ℕ}

theorem coe_nU (u : OffIdx m → ℝ) :
    ((nU u : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = nMatU u := rfl

theorem nMatU_lower (u : OffIdx m → ℝ) (i j : Fin m) (h : j < i) : nMatU u i j = 0 := by
  simp only [nMatU, not_lt.mpr h.le, h.ne', dite_false, ite_false]

theorem iwPsi_eq (q : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ)) :
    iwPsi m q = nU q.2 * iwPt q.1 := rfl

theorem iwCoord_iwPt' (p : (Fin m → ℝ) × Ksub m) : iwCoord (iwPt p) = (p, 0) := by
  have e : iwPt p = iwPsi m (p, 0) := by
    rw [iwPsi_eq, KirD.nU_zero, one_mul]
  rw [e, iwCoord_iwPsi]

theorem iwCoord_unip_mul {u : GL (Fin m) ℝ} (h1 : ∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1)
    (h0 : ∀ i j, j < i → (u : Matrix (Fin m) (Fin m) ℝ) i j = 0) (h : GL (Fin m) ℝ) :
    iwCoord (u * h) = ((iwCoord h).1,
      offC ((u : Matrix (Fin m) (Fin m) ℝ) * nMatU (iwCoord h).2)) := by
  set c := iwCoord h with hc
  have hM1 : ∀ i, ((u : Matrix (Fin m) (Fin m) ℝ) * nMatU c.2) i i = 1 := fun i => by
    rw [upper_mul_diag (fun i j hij => h0 i j hij) (nMatU_upper c.2), h1, nMatU_diag, one_mul]
  have hM0 : ∀ i j, j < i → ((u : Matrix (Fin m) (Fin m) ℝ) * nMatU c.2) i j = 0 :=
    fun i j hij => (Matrix.BlockTriangular.mul (fun i j hij => h0 i j hij) (nMatU_upper c.2)) hij
  have e : u * h = iwPsi m (c.1, offC ((u : Matrix (Fin m) (Fin m) ℝ) * nMatU c.2)) := by
    conv_lhs => rw [← iwPsi_iwCoord h]
    rw [iwPsi_eq, iwPsi_eq, ← hc, ← mul_assoc]
    congr 1
    refine Units.ext ?_
    rw [Units.val_mul, coe_nU, coe_nU, nMatU_offC hM1 hM0]
  rw [e, iwCoord_iwPsi]

theorem continuous_nMatU : Continuous (nMatU (m := m)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i < j
  · simp only [nMatU, h, dite_true]
    exact continuous_apply _
  · by_cases h' : i = j
    · subst h'
      simp only [nMatU, lt_irrefl, dite_false, ite_true]
      exact continuous_const
    · simp only [nMatU, h, h', dite_false, ite_false]
      exact continuous_const

theorem continuous_tR₂ : Continuous fun z : (OffIdx m → ℝ) × (OffIdx m → ℝ) => tR z.1 z.2 :=
  continuous_pi fun _ =>
    ((continuous_nMatU.comp continuous_snd).matrix_mul (continuous_nMatU.comp continuous_fst)).matrix_elem _ _

def act (g : GL (Fin m) ℝ) (p : (Fin m → ℝ) × Ksub m) : (Fin m → ℝ) × Ksub m :=
  (iwCoord (iwPt p * g)).1

def coc (g : GL (Fin m) ℝ) (p : (Fin m → ℝ) × Ksub m) : OffIdx m → ℝ :=
  (iwCoord (iwPt p * g)).2

theorem iwPt_mul (g : GL (Fin m) ℝ) (p : (Fin m → ℝ) × Ksub m) :
    iwPt p * g = nU (coc g p) * iwPt (act g p) :=
  (iwPsi_iwCoord _).symm

theorem act_coc_mul (g₁ g₂ : GL (Fin m) ℝ) (p : (Fin m → ℝ) × Ksub m) :
    act (g₁ * g₂) p = act g₂ (act g₁ p) ∧
      coc (g₁ * g₂) p = tR (coc g₂ (act g₁ p)) (coc g₁ p) := by
  have e : iwPt p * (g₁ * g₂) =
      iwPsi m (act g₂ (act g₁ p), tR (coc g₂ (act g₁ p)) (coc g₁ p)) := by
    rw [iwPsi_eq, ← nU_mul_nU, ← mul_assoc, iwPt_mul g₁ p, mul_assoc, iwPt_mul g₂, ← mul_assoc]
  have h := congrArg iwCoord e
  rw [iwCoord_iwPsi] at h
  exact ⟨by rw [act, h], by rw [coc, h]⟩

theorem act_one (p : (Fin m → ℝ) × Ksub m) : act 1 p = p ∧ coc 1 p = 0 := by
  have h : iwCoord (iwPt p * 1) = (p, 0) := by rw [mul_one, iwCoord_iwPt']
  exact ⟨by rw [act, h], by rw [coc, h]⟩

theorem measurable_act (g : GL (Fin m) ℝ) : Measurable (act g) :=
  measurable_iwCoord.fst.comp ((continuous_iwPt m).mul continuous_const).measurable

theorem measurable_coc (g : GL (Fin m) ℝ) : Measurable (coc g) :=
  measurable_iwCoord.snd.comp ((continuous_iwPt m).mul continuous_const).measurable

theorem iwMeasN_dens (r : ℕ) :
    (iwMeasN (r + 1)).withDensity iwDens = (μK r).prod (volume : Measure (OffIdx (r + 1) → ℝ)) := by
  rw [μK, prod_withDensity_left (KirD.measurable_dens r)]
  rfl

theorem map_mul_right_iw (r : ℕ) (g : GL (Fin (r + 1)) ℝ) :
    map (fun x => x * g) (map (iwPsi (r + 1)) ((μK r).prod volume)) =
      map (iwPsi (r + 1)) ((μK r).prod volume) := by
  have h := map_mul_right_eq_self (haarR (r + 1)) g
  rw [haarR_eq_iw, iwMeasN_dens, Measure.map_smul] at h
  ext s hs
  have hs' := congrArg (fun μ : Measure (GL (Fin (r + 1)) ℝ) => μ s) h
  simp only [Measure.smul_apply, smul_eq_mul] at hs'
  · exact (ENNReal.mul_right_inj (by exact_mod_cast iwC_ne_zero (haarB (r + 1)))
      ENNReal.coe_ne_top).mp hs'
  · exact (measurable_mul_const g).aemeasurable

theorem mp_act (r : ℕ) (g : GL (Fin (r + 1)) ℝ) : MeasurePreserving (act g) (μK r) (μK r) := by
  set T : ((Fin (r + 1) → ℝ) × Ksub (r + 1)) × (OffIdx (r + 1) → ℝ) →
      ((Fin (r + 1) → ℝ) × Ksub (r + 1)) × (OffIdx (r + 1) → ℝ) :=
    fun q => (act g q.1, tR (coc g q.1) q.2) with hT
  have hTm : Measurable T :=
    ((measurable_act g).comp measurable_fst).prodMk
      (continuous_tR₂.measurable.comp (((measurable_coc g).comp measurable_fst).prodMk measurable_snd))
  have hcomp : iwPsi (r + 1) ∘ T = (fun x => x * g) ∘ iwPsi (r + 1) := by
    funext q
    simp only [Function.comp, hT, iwPsi_eq]
    rw [mul_assoc (nU q.2), iwPt_mul g q.1, ← mul_assoc, nU_mul_nU]
  have hlam : map T ((μK r).prod volume) = (μK r).prod volume := by
    have h1 : map (iwPsi (r + 1)) (map T ((μK r).prod volume)) =
        map (iwPsi (r + 1)) ((μK r).prod volume) := by
      rw [map_map continuous_iwPsi.measurable hTm, hcomp,
        ← map_map (measurable_mul_const g) continuous_iwPsi.measurable, map_mul_right_iw]
    ext s hs
    have e1 := measurableEmbedding_iwPsi.map_apply (map T ((μK r).prod volume))
      (iwPsi (r + 1) '' s)
    have e2 := measurableEmbedding_iwPsi.map_apply ((μK r).prod volume) (iwPsi (r + 1) '' s)
    rw [preimage_image_eq _ iwPsi_injective] at e1 e2
    rw [← e1, ← e2, h1]
  refine ⟨measurable_act g, ?_⟩
  ext S hS
  rw [map_apply (measurable_act g) hS]
  set W : Set (OffIdx (r + 1) → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1 with hW
  have hWm : MeasurableSet W := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hW1 : (volume : Measure (OffIdx (r + 1) → ℝ)) W = 1 := by
    rw [hW, volume_pi_pi]
    simp
  have hSW : MeasurableSet (S ×ˢ W) := hS.prod hWm
  have h2 : map T ((μK r).prod volume) (S ×ˢ W) = (μK r).prod volume (S ×ˢ W) := by rw [hlam]
  rw [map_apply hTm hSW, Measure.prod_prod, hW1, mul_one] at h2
  rw [← h2, Measure.prod_apply (hTm hSW)]
  have hslice : ∀ p, (volume : Measure (OffIdx (r + 1) → ℝ)) (Prod.mk p ⁻¹' (T ⁻¹' (S ×ˢ W))) =
      (act g ⁻¹' S).indicator 1 p := by
    intro p
    by_cases hp : act g p ∈ S
    · have e : Prod.mk p ⁻¹' (T ⁻¹' (S ×ˢ W)) = tR (coc g p) ⁻¹' W := by
        ext u
        simp [hT, hp]
      rw [e, (measurePreserving_tR (coc g p)).measure_preimage hWm.nullMeasurableSet, hW1,
        indicator_of_mem (show p ∈ act g ⁻¹' S from hp)]
      rfl
    · have e : Prod.mk p ⁻¹' (T ⁻¹' (S ×ˢ W)) = ∅ := by
        ext u
        simp [hT, hp]
      rw [e, measure_empty, indicator_of_notMem (show p ∉ act g ⁻¹' S from hp)]
  simp_rw [hslice]
  rw [lintegral_indicator_one ((measurable_act g) hS)]

variable {r : ℕ}

theorem psiR_mul_unip (ε : ℂ) {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hu : IsUnipR u)
    (hv : IsUnipR v) : psiR ε (u * v) = psiR ε u * psiR ε v := by
  have key : ∀ i : Fin r, (u * v) i.castSucc i.succ = u i.castSucc i.succ + v i.castSucc i.succ := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne]
    · rw [hu.1, hv.1]
      ring
    · rintro k ⟨hk1, hk2⟩
      rcases lt_or_gt_of_ne hk1 with h | h
      · rw [hu.2 _ _ h, zero_mul]
      · have h' : i.succ < k := by
          rw [Fin.lt_def] at h ⊢
          have : (k : ℕ) ≠ (i.succ : ℕ) := fun e => hk2 (Fin.ext e)
          simp only [Fin.val_succ, Fin.val_castSucc] at h this ⊢
          omega
        rw [hv.2 _ _ h', mul_zero]
  simp only [psiR, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib, key]
  push_cast
  rfl

theorem isUnipR_nMatU (u : OffIdx (r + 1) → ℝ) : IsUnipR (nMatU u) :=
  ⟨nMatU_diag u, fun i j h => nMatU_lower u i j h⟩

theorem norm_psiR {ε : ℂ} (hεre : ε.re = 0) (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    ‖psiR ε u‖ = 1 := by
  rw [psiR, Complex.norm_exp]
  simp [Complex.mul_re, hεre]

theorem nMatU_tR (w u : OffIdx (r + 1) → ℝ) : nMatU (tR w u) = nMatU u * nMatU w := by
  rw [tR, nMatU_offC (nMatU_mul_diag u w) (nMatU_mul_lower u w)]

theorem norm_phaseU {ε : ℂ} (hεre : ε.re = 0) (x : ℝ) : ‖Complex.exp (ε * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, hεre]

theorem iwCoord_y_eq (g : GL (Fin m) ℝ) :
    (iwCoord g).1.1 = fun i => Real.log
      (((((iwHomeo m).symm g).1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i i) := by
  set b := ((iwHomeo m).symm g).1 with hb
  set k := ((iwHomeo m).symm g).2 with hk
  set c := iwCoord g with hc
  have hg1 : (b : GL (Fin m) ℝ) * (k : GL (Fin m) ℝ)⁻¹ = g := iwHomeo_symm_spec g
  have hg2 : nU c.2 * (expDiag c.1.1 * (c.1.2 : GL (Fin m) ℝ)) = g := iwPsi_iwCoord g
  have hB : (nU c.2 * expDiag c.1.1)⁻¹ * (b : GL (Fin m) ℝ) ∈ Bsub m :=
    mul_mem (inv_mem (mem_B_nU_expDiag c.2 c.1.1)) b.2
  have he : (nU c.2 * expDiag c.1.1)⁻¹ * (b : GL (Fin m) ℝ) =
      (c.1.2 : GL (Fin m) ℝ) * (k : GL (Fin m) ℝ) := by
    have : (b : GL (Fin m) ℝ) = nU c.2 * expDiag c.1.1 * (c.1.2 : GL (Fin m) ℝ) * k := by
      rw [mul_assoc (nU c.2), hg2, ← hg1, inv_mul_cancel_right]
    rw [this]
    group
  have hK : (nU c.2 * expDiag c.1.1)⁻¹ * (b : GL (Fin m) ℝ) ∈ Ksub m := he ▸ mul_mem c.1.2.2 k.2
  have hbe : (b : GL (Fin m) ℝ) = nU c.2 * expDiag c.1.1 :=
    (inv_mul_eq_one.mp (eq_one_of_mem_B_K hB hK)).symm
  funext i
  rw [hbe, Units.val_mul, coe_nU]
  simp only [expDiag, IsUnit.unit_spec, Matrix.mul_diagonal, nMatU_diag, one_mul, Real.log_exp]

theorem continuous_iwCoord_y : Continuous fun g : GL (Fin m) ℝ => (iwCoord g).1.1 := by
  have e : (fun g : GL (Fin m) ℝ => (iwCoord g).1.1) = fun g => fun i => Real.log
      (((((iwHomeo m).symm g).1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i i) :=
    funext iwCoord_y_eq
  rw [e]
  refine continuous_pi fun i => Continuous.log ?_ fun g => (((iwHomeo m).symm g).1.2.2 i).ne'
  exact (Units.continuous_val.matrix_elem i i).comp
    (continuous_subtype_val.comp (continuous_fst.comp (iwHomeo m).symm.continuous))

theorem act_inv (e : GL (Fin m) ℝ) (p : (Fin m → ℝ) × Ksub m) : act e⁻¹ (act e p) = p := by
  rw [← (act_coc_mul e e⁻¹ p).1, mul_inv_cancel, (act_one p).1]

end KirR

namespace KirR

variable {r : ℕ}

theorem continuous_of_smooth {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) : Continuous V := by
  have h := hV.continuousOn.comp_continuous (Units.continuous_val (M := Matrix (Fin (r + 1))
    (Fin (r + 1)) ℝ)) (fun g => toMat_mem g)
  refine h.congr fun g => ?_
  exact ext_toMat V g

def CcW (ε : ℂ) (F : GL (Fin (r + 1)) ℝ → ℂ) : Prop :=
  Smooth F ∧ Whit ε F ∧ ∃ R : ℝ, ∀ p, F (iwPt p) ≠ 0 → ∀ i, |p.1 i| ≤ R

theorem μK_box_lt_top (R : ℝ) :
    μK r ((univ.pi fun _ : Fin (r + 1) => Icc (-R) R) ×ˢ (univ : Set (Ksub (r + 1)))) < ∞ := by
  have hSc : IsCompact ((univ.pi fun _ : Fin (r + 1) => Icc (-R) R) ×ˢ
      (univ : Set (Ksub (r + 1)))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  rw [μK, withDensity_apply _ hSc.measurableSet]
  have hd : Continuous fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) =>
      (⟨Real.exp (-rhoB p.1), (Real.exp_pos _).le⟩ : ℝ≥0) :=
    (Real.continuous_exp.comp ((continuous_rhoB (r + 1)).comp continuous_fst).neg).subtype_mk _
  have h := setLIntegral_lt_top_of_isCompact (μ := iwMeas (r + 1))
    (hSc.measure_lt_top).ne hSc hd
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine setLIntegral_congr_fun hSc.measurableSet fun p _ => ?_
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  rfl

theorem memLp_ccw {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : CcW ε F) :
    MemLp (fun p => F (iwPt p)) 2 (μK r) := by
  obtain ⟨hs, -, R, hR⟩ := hF
  set S : Set ((Fin (r + 1) → ℝ) × Ksub (r + 1)) := (univ.pi fun _ => Icc (-R) R) ×ˢ univ with hS
  have hSc : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  have hc : Continuous fun p => F (iwPt p) := (continuous_of_smooth hs).comp (continuous_iwPt _)
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hc.continuousOn
  have hind : (fun p => F (iwPt p)) = S.indicator fun p => F (iwPt p) := by
    funext p
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      by_contra h
      exact hp ⟨fun i _ => abs_le.mp (hR p h i), mem_univ _⟩
  rw [hind, memLp_indicator_iff_restrict hSc.measurableSet.nullMeasurableSet]
  have : IsFiniteMeasure ((μK r).restrict S) :=
    isFiniteMeasure_restrict.mpr (μK_box_lt_top R).ne
  exact MemLp.of_bound hc.aestronglyMeasurable M
    ((ae_restrict_iff' hSc.measurableSet).mpr (ae_of_all _ fun p hp => hM p hp))

def toLpK {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : CcW ε F) : Lp ℂ 2 (μK r) :=
  (memLp_ccw hF).toLp _

section Deriv

theorem expGL_add_smul {n : ℕ} (a b : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    expGL (a • X) * expGL (b • X) = expGL ((a + b) • X) := by
  refine Units.ext ?_
  rw [Units.val_mul, Cusp.expGL_val, Cusp.expGL_val, Cusp.expGL_val, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left a).smul_right b)]

variable {r : ℕ}

theorem hasDerivAt_line {F : GL (Fin (r + 1)) ℝ → ℂ} (hs : Smooth F) (X : Matrix (Fin (r + 1))
    (Fin (r + 1)) ℝ) (h : GL (Fin (r + 1)) ℝ) (s : ℝ) :
    HasDerivAt (fun v : ℝ => F (h * expGL (v • X))) (R X F (h * expGL (s • X))) s := by
  have h1 := hasDerivAt_R hs X (h * expGL (s • X))
  rw [← R_eq hs X] at h1
  have h2 := HasDerivAt.comp_add_const s (-s) (by rw [add_neg_cancel]; exact h1)
  convert h2 using 1
  funext v
  rw [mul_assoc, expGL_add_smul, show s + (v + -s) = v by ring]

end Deriv

end KirR

end Selberg.Automorphic.Arch
