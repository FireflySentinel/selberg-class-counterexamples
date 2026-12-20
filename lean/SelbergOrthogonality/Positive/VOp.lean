module

public import SelbergOrthogonality.Positive.FTest
public import SelbergOrthogonality.Positive.Lin

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Selberg.Positive

theorem Vfun_int {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ)
    {CV : ℝ} (hVb : ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ CV * x ^ (-τ)) (f : Sp τ) :
    IntegrableOn (fun x => Vfun d Q τ x * f x) (Ioi 0) ∧
      |∫ x in Ioi 0, Vfun d Q τ x * f x| ≤ CV * ‖f‖ := by
  have hCV : 0 ≤ CV := by
    have := (abs_nonneg _).trans (hVb 1 one_pos)
    simpa using this
  have hpt : ∀ x ∈ Ioi (0:ℝ), ‖Vfun d Q τ x * f x‖ ≤ CV * (|f x| * wfun τ x) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hVb x hx0
    have h2 : x ^ (-τ) ≤ wfun τ x := by
      unfold wfun; linarith [rpow_nonneg hx0.le (-varpi)]
    calc |Vfun d Q τ x| * |f x| ≤ CV * x ^ (-τ) * |f x| := by gcongr
      _ ≤ CV * wfun τ x * |f x| := by gcongr
      _ = CV * (|f x| * wfun τ x) := by ring
  have hi : IntegrableOn (fun x => Vfun d Q τ x * f x) (Ioi 0) :=
    ((Sp_integrableOn f).const_mul CV).mono'
      (((Vfun_continuousOn hd hQ hτ0).aestronglyMeasurable measurableSet_Ioi).mul (Sp_aesm f))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  refine ⟨hi, ?_⟩
  rw [← Real.norm_eq_abs, Sp_norm, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hi.norm ((Sp_integrableOn f).const_mul CV) measurableSet_Ioi hpt)

def VLin {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) {CV : ℝ}
    (hVb : ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ CV * x ^ (-τ)) : Sp τ →ₗ[ℝ] ℝ where
  toFun f := ∫ x in Ioi 0, Vfun d Q τ x * f x
  map_add' f g := by
    rw [← integral_add (Vfun_int hd hQ hτ0 hVb f).1 (Vfun_int hd hQ hτ0 hVb g).1]
    refine integral_congr_ae ?_
    filter_upwards [Sp.coe_add f g] with x hx
    rw [hx, Pi.add_apply, mul_add]
  map_smul' k f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Sp.coe_smul k f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring

def Vop {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) {CV : ℝ}
    (hVb : ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ CV * x ^ (-τ)) : Sp τ →L[ℝ] ℝ :=
  (VLin hd hQ hτ0 hVb).mkContinuous CV fun f => by
    rw [Real.norm_eq_abs]
    exact (Vfun_int hd hQ hτ0 hVb f).2

theorem Vop_norm {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) {CV : ℝ} (hCV : 0 ≤ CV)
    (hVb : ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ CV * x ^ (-τ)) : ‖Vop hd hQ hτ0 hVb‖ ≤ CV :=
  LinearMap.mkContinuous_norm_le _ hCV _

theorem Vop_mk {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) {CV : ℝ}
    (hVb : ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ CV * x ^ (-τ)) {f : ℝ → ℝ} (hf : SpOK τ f) :
    Vop hd hQ hτ0 hVb (Sp.mk f hf) = ∫ x in Ioi 0, Vfun d Q τ x * f x := by
  change ∫ x in Ioi 0, Vfun d Q τ x * (Sp.mk f hf : ℝ → ℝ) x = _
  refine integral_congr_ae ?_
  filter_upwards [Sp.mk_ae hf] with x hx
  rw [hx]

end Selberg.Positive
