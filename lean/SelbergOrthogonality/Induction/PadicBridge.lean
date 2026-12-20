module

public import SelbergOrthogonality.Induction.PadicGlobal
public import SelbergOrthogonality.Induction.PadicTempered
public import SelbergOrthogonality.Induction.Hecke
public import SelbergOrthogonality.Induction.CentralFinite
public import SelbergDefinitions.Statement.Langlands

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Classical
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

section LocalTemperedAndIntegrable

variable {n : ℕ}

theorem locP_iota_ne {v w : Place} (hw : w ≠ v) (g : G (pr v) n) :
    locP w (iota v g) = 1 := by
  simp only [locP, iota, MonoidHom.comp_apply]
  have h : locG w (liftGL v (ofP v g)) = 1 := by
    ext1
    exact localComponent_liftGL_ne hw _
  rw [h, map_one]

theorem iota_scalarGL_comm (v : Place) (c : ℚ_[pr v]ˣ) (x : FinG n) :
    iota v (scalarGL c) * x = x * iota v (scalarGL c) := by
  ext1
  refine matrix_ext_loc fun w => ?_
  by_cases hw : w = v
  · subst hw
    have h1 : locP w (iota w (scalarGL c) * x) = locP w (x * iota w (scalarGL c)) := by
      rw [map_mul, map_mul, locP_iota, scalarGL_comm]
    have hlocG : locG w (iota w (scalarGL c) * x) = locG w (x * iota w (scalarGL c)) :=
      calc locG w (iota w (scalarGL c) * x)
          = ofP w (locP w (iota w (scalarGL c) * x)) := (RS.ofP_toP w _).symm
        _ = ofP w (locP w (x * iota w (scalarGL c))) := congrArg (ofP w) h1
        _ = locG w (x * iota w (scalarGL c)) := RS.ofP_toP w _
    exact congrArg Units.val hlocG
  · rw [Units.val_mul, Units.val_mul, loc_mul, loc_mul]
    have h1 : loc w ((iota v (scalarGL c) : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 :=
      localComponent_liftGL_ne hw _
    rw [h1, Matrix.one_mul, Matrix.mul_one]

theorem iota_scalarGL_upper (v : Place) (c : ℚ_[pr v]ˣ) :
    Upper (iota v (scalarGL (p := pr v) (n := n) c)) := by
  intro i j hij
  apply IsDedekindDomain.FiniteAdeleRing.ext ℚ
  intro w
  change localComponent w (iota v (scalarGL c)) i j = 0
  by_cases hw : w = v
  · subst hw
    apply (eL w).injective
    rw [map_zero]
    change (locP w (iota w (scalarGL c))).val i j = 0
    rw [locP_iota]
    exact scalarGL_mem_B c hij
  · rw [iota, MonoidHom.comp_apply, localComponent_liftGL_ne hw,
      Matrix.one_apply_ne (ne_of_gt (show j < i from hij))]

theorem finChar_iota_scalarGL (α : ℕ → Fin n → ℂ) (v : Place) (c : ℚ_[pr v]ˣ) :
    finChar α (iota v (scalarGL (p := pr v) (n := n) c)) =
      value (normChar α (pr v)) (scalarGL c) := by
  rw [finChar, finprod_eq_single _ v]
  · rw [component_eq_value, locP_iota]
  · intro w hw
    unfold component
    refine prod_eq_one fun i _ => ?_
    have hd : diag w (iota v (scalarGL c)) i = 1 := by
      change eL w (localComponent w (iota v (scalarGL c)) i i) = 1
      rw [iota, MonoidHom.comp_apply, localComponent_liftGL_ne hw, Matrix.one_apply_eq, map_one]
    rw [hd, Padic.valuation_one, zpow_zero]

theorem norm_finChar_iota_scalarGL {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    (v : Place) (c : ℚ_[pr v]ˣ) :
    ‖finChar α (iota v (scalarGL (p := pr v) (n := n) c))‖ = 1 := by
  rw [finChar_iota_scalarGL]
  exact (norm_value_normChar (p := pr v) (α := α (pr v)) (hα.atPlace v) (scalarGL c)).trans
    (by rw [modChar_scalarGL, Real.sqrt_one])

theorem PiFin_Rf_iota_scalarGL {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    (v : Place) (c : ℚ_[pr v]ˣ) {φ : FinFun n} (hφ : φ ∈ PiFin α) :
    Rf (iota v (scalarGL c)) φ = finChar α (iota v (scalarGL c)) • φ := by
  funext x
  rw [Rf_apply, Pi.smul_apply, smul_eq_mul, ← iota_scalarGL_comm v c x,
    PiFin_left_upper hα hφ (iota_scalarGL_upper v c) x]

theorem innerS_tempered_bound_at {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {v : Place} (hv : v ∈ S) {F₁ F₂ : GS n S → ℂ}
    (h₁ : F₁ ∈ TensorS α S) (h₂ : F₂ ∈ TensorS α S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G (pr v) n,
      ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) F₁) F₂‖ ≤ C * XiPadic (pr v) n g := by
  have hRS_mem : ∀ (g : G (pr v) n) (F : GS n S → ℂ), F ∈ TensorS α S →
      RS_act (fun w => locP w.1 (iota v g)) F ∈ TensorS α S := by
    intro g F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span
        ⟨fun w => ⟨R (locP w.1 (iota v g)) (f w).val, cyclic_R _ _ (f w).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨f, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨f', rfl⟩
      obtain ⟨C₀, hC₀, hbound⟩ :=
        matrix_coeff_tempered_bound (p := pr v) (α := α (pr v)) (hα.atPlace v)
          (f ⟨v, hv⟩).2 (f' ⟨v, hv⟩).2
      let crest : ℂ :=
        ∏ w ∈ univ.erase (⟨v, hv⟩ : ↥S), innerP (f w).val (f' w).val
      refine ⟨C₀ * ‖crest‖, mul_nonneg hC₀ (norm_nonneg _), fun g => ?_⟩
      have hpure :
          innerS S (RS_act (fun w => locP w.1 (iota v g)) (pureTensor α S f))
              (pureTensor α S f') =
            innerP (R g (f ⟨v, hv⟩).val) (f' ⟨v, hv⟩).val * crest := by
        change innerS S
          (pureTensor α S fun w => ⟨R (locP w.1 (iota v g)) (f w).val, cyclic_R _ _ (f w).2⟩)
          (pureTensor α S f') = _
        rw [innerS_pureTensor hα S, ← mul_prod_erase univ _ (mem_univ (⟨v, hv⟩ : ↥S))]
        congr 1
        · rw [locP_iota]
        · refine prod_congr rfl fun w hw => ?_
          have hne : w.1 ≠ v := fun h => (mem_erase.mp hw).1 (Subtype.ext h)
          rw [locP_iota_ne hne]
          congr 1
          funext x
          simp [R_apply]
      rw [hpure, norm_mul]
      calc ‖innerP (R g (f ⟨v, hv⟩).val) (f' ⟨v, hv⟩).val‖ * ‖crest‖
          ≤ (C₀ * XiPadic (pr v) n g) * ‖crest‖ :=
            mul_le_mul_of_nonneg_right (hbound g) (norm_nonneg _)
        _ = (C₀ * ‖crest‖) * XiPadic (pr v) n g := by ring
    · refine ⟨0, le_rfl, fun g => ?_⟩
      have h0 : innerS S (RS_act (fun w => locP w.1 (iota v g)) (pureTensor α S f)) 0 = 0 := by
        simp [innerS, avg_const]
      rw [h0, norm_zero, zero_mul]
    · rintro G₁ G₂ hG₁ hG₂ ⟨C₁, hC₁, hb₁⟩ ⟨C₂, hC₂, hb₂⟩
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
      rw [innerS_add_right hα (hRS_mem g _ (Submodule.subset_span ⟨f, rfl⟩)) hG₁ hG₂]
      calc ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) (pureTensor α S f)) G₁ +
              innerS S (RS_act (fun w => locP w.1 (iota v g)) (pureTensor α S f)) G₂‖
          ≤ ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) (pureTensor α S f)) G₁‖ +
              ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) (pureTensor α S f)) G₂‖ :=
            norm_add_le _ _
        _ ≤ C₁ * XiPadic (pr v) n g + C₂ * XiPadic (pr v) n g := add_le_add (hb₁ g) (hb₂ g)
        _ = (C₁ + C₂) * XiPadic (pr v) n g := by ring
    · rintro c G₁ _ ⟨C₁, hC₁, hb₁⟩
      refine ⟨‖c‖ * C₁, mul_nonneg (norm_nonneg _) hC₁, fun g => ?_⟩
      rw [innerS_smul_right, norm_mul, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb₁ g) (norm_nonneg _)
  · refine ⟨0, le_rfl, fun g => ?_⟩
    have h0 : innerS S (RS_act (fun w => locP w.1 (iota v g)) 0) F₂ = 0 := by
      simp [map_zero, innerS, avg_const]
    rw [h0, norm_zero, zero_mul]
  · rintro G₁ G₂ hG₁ hG₂ ⟨C₁, hC₁, hb₁⟩ ⟨C₂, hC₂, hb₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g => ?_⟩
    rw [map_add, innerS_add_left hα (hRS_mem g _ hG₁) (hRS_mem g _ hG₂) h₂]
    calc ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) G₁) F₂ +
            innerS S (RS_act (fun w => locP w.1 (iota v g)) G₂) F₂‖
        ≤ ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) G₁) F₂‖ +
            ‖innerS S (RS_act (fun w => locP w.1 (iota v g)) G₂) F₂‖ := norm_add_le _ _
      _ ≤ C₁ * XiPadic (pr v) n g + C₂ * XiPadic (pr v) n g := add_le_add (hb₁ g) (hb₂ g)
      _ = (C₁ + C₂) * XiPadic (pr v) n g := by ring
  · rintro c G₁ _ ⟨C₁, hC₁, hb₁⟩
    refine ⟨‖c‖ * C₁, mul_nonneg (norm_nonneg _) hC₁, fun g => ?_⟩
    rw [map_smul, innerS_smul_left, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb₁ g) (norm_nonneg _)

theorem innerF_iota_eq_innerS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {v : Place} (hv : v ∈ S) {φ₁ φ₂ : PiFin α}
    (h₁ : φ₁.val ∈ PiFinS α S) (h₂ : φ₂.val ∈ PiFinS α S) (g : G (pr v) n) :
    innerF hα ⟨Rf (iota v g) φ₁.val, PiFin_Rf α (iota v g) φ₁.2⟩ φ₂ =
      innerS S (RS_act (fun w => locP w.1 (iota v g)) (evalSLin S φ₁.val))
        (evalSLin S φ₂.val) := by
  have hgood : ∀ w ∉ S, locP w (iota v g) ∈ K (pr w) n := fun w hw => by
    have hne : w ≠ v := fun h => hw (h ▸ hv)
    rw [locP_iota_ne hne]
    exact (K (pr w) n).one_mem
  have hRS_mem : ∀ F ∈ TensorS α S, RS_act (fun w => locP w.1 (iota v g)) F ∈ TensorS α S := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span
        ⟨fun w => ⟨R (locP w.1 (iota v g)) (f w).val, cyclic_R _ _ (f w).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hRf1 : Rf (iota v g) φ₁.val ∈ PiFinS α S := by
    rcases h₁ with ⟨F₁, hF₁, he₁⟩
    refine ⟨RS_act (fun w => locP w.1 (iota v g)) F₁, hRS_mem F₁ hF₁, ?_⟩
    rw [← he₁, liftSLin_Rf_of_good hα S hgood]
  rw [innerF_eq_innerS hα hRf1 h₂]
  have hev1 : evalSLin S (Rf (iota v g) φ₁.val) =
      RS_act (fun w => locP w.1 (iota v g)) (evalSLin S φ₁.val) := by
    conv_lhs => rw [← liftSLin_evalSLin_of_mem hα h₁]
    rw [liftSLin_Rf_of_good hα S hgood, evalSLin_liftSLin hα S]
  rw [hev1]

theorem global_matrix_coeff_tempered_bound {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    (v : Place) (φ₁ φ₂ : PiFin α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G (pr v) n,
      ‖innerF hα ⟨Rf (iota v g) φ₁.val, PiFin_Rf α (iota v g) φ₁.2⟩ φ₂‖ ≤
        C * XiPadic (pr v) n g := by
  obtain ⟨S₁, h₁⟩ := exists_PiFinS hα φ₁.2
  obtain ⟨S₂, h₂⟩ := exists_PiFinS hα φ₂.2
  let S : Finset Place := insert v (S₁ ∪ S₂)
  have hv : v ∈ S := mem_insert_self v (S₁ ∪ S₂)
  have h1S : φ₁.val ∈ PiFinS α S :=
    PiFinS_mono hα (subset_union_left.trans (subset_insert v _)) h₁
  have h2S : φ₂.val ∈ PiFinS α S :=
    PiFinS_mono hα (subset_union_right.trans (subset_insert v _)) h₂
  obtain ⟨C, hC0, hC⟩ :=
    innerS_tempered_bound_at hα hv (evalSLin_mem_TensorS hα h1S) (evalSLin_mem_TensorS hα h2S)
  refine ⟨C, hC0, fun g => ?_⟩
  rw [innerF_iota_eq_innerS hα hv h1S h2S g]
  exact hC g

end LocalTemperedAndIntegrable

section SphericalHecke

variable {n : ℕ}

def sphericalVec (α : ℕ → Fin n → ℂ) : PiFin α :=
  ⟨spherical α, mem_PiFin_spherical α⟩

end SphericalHecke

end Selberg.Induction.PadicModel
