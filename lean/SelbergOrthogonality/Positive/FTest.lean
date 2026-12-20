module

public import SelbergDefinitions.Positive.FTest
public import SelbergOrthogonality.Positive.RPsi
public import SelbergOrthogonality.Recovery.MainTermAsymp

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Selberg.Positive

theorem Psi_two {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      |Psi d Q w x| ≤ C * x ^ (-(1 / 2 : ℝ)) ∧ |Psi d Q w x| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C1, hC1, h1⟩ := Psi_bound hd hQ hw (σ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := Psi_bound hd hQ hw (σ := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨C1 + C2, by positivity, fun x hx => ⟨(h1 x hx).trans ?_, (h2 x hx).trans ?_⟩⟩
  · have : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  · have : 0 ≤ x ^ (-(3 / 2 : ℝ)) := by positivity
    nlinarith

theorem ftest_apply (d : ℕ) (Q w x : ℝ) :
    ftest d Q w x = Psi d Q w x - w⁻¹ * Psi d Q w⁻¹ x := rfl

theorem ftest_two {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      |ftest d Q w x| ≤ C * x ^ (-(1 / 2 : ℝ)) ∧ |ftest d Q w x| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C1, hC1, h1⟩ := Psi_two hd hQ hw
  obtain ⟨C2, hC2, h2⟩ := Psi_two hd hQ (inv_pos.mpr hw)
  have hw0 : 0 ≤ w⁻¹ := by positivity
  refine ⟨C1 + w⁻¹ * C2, by positivity, fun x hx => ?_⟩
  rw [ftest_apply]
  have e : ∀ a b : ℝ, |a - w⁻¹ * b| ≤ |a| + w⁻¹ * |b| := fun a b => by
    calc |a - w⁻¹ * b| ≤ |a| + |w⁻¹ * b| := abs_sub _ _
      _ = |a| + w⁻¹ * |b| := by rw [abs_mul, abs_of_nonneg hw0]
  obtain ⟨a1, a2⟩ := h1 x hx
  obtain ⟨b1, b2⟩ := h2 x hx
  refine ⟨(e _ _).trans ?_, (e _ _).trans ?_⟩
  · nlinarith
  · nlinarith

theorem Psi_aesm {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    AEStronglyMeasurable (Psi d Q w) (volume.restrict (Ioi 0)) :=
  (Psi_continuousOn hd hQ hw).aestronglyMeasurable measurableSet_Ioi

theorem ftest_continuousOn {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    ContinuousOn (ftest d Q w) (Ioi 0) :=
  (Psi_continuousOn hd hQ hw).sub
    (continuousOn_const.mul (Psi_continuousOn hd hQ (inv_pos.mpr hw)))

theorem ftest_aesm {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    AEStronglyMeasurable (ftest d Q w) (volume.restrict (Ioi 0)) :=
  (ftest_continuousOn hd hQ hw).aestronglyMeasurable measurableSet_Ioi

theorem Psi_N0OK {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    N0OK (Psi d Q w) := by
  obtain ⟨C, hC, h⟩ := Psi_two hd hQ hw
  exact ⟨Psi_aesm hd hQ hw, integrableOn_of_two (Psi_aesm hd hQ hw) hC hC (fun x hx => (h x hx).1)
    (fun x hx => (h x hx).2) varpi_pos.le (by norm_num [varpi])⟩

theorem ftest_N0OK {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    N0OK (ftest d Q w) := by
  obtain ⟨C, hC, h⟩ := ftest_two hd hQ hw
  exact ⟨ftest_aesm hd hQ hw, integrableOn_of_two (ftest_aesm hd hQ hw) hC hC
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) varpi_pos.le (by norm_num [varpi])⟩

theorem ftest_SpOK {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 2) : SpOK τ (ftest d Q w) := by
  obtain ⟨C, hC, h⟩ := ftest_two hd hQ hw
  refine ⟨ftest_aesm hd hQ hw, ?_⟩
  have i1 := integrableOn_of_two (ftest_aesm hd hQ hw) hC hC (fun x hx => (h x hx).1)
    (fun x hx => (h x hx).2) varpi_pos.le (by norm_num [varpi])
  have i2 := integrableOn_of_two (ftest_aesm hd hQ hw) hC hC (fun x hx => (h x hx).1)
    (fun x hx => (h x hx).2) hτ0 hτ
  refine (i1.add i2).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, wfun]
  ring

theorem Rop_ftest {d : ℕ} (hd : 3 ≤ d) (hk : 1 < kapR d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    {x : ℝ} (hx : 0 < x) : Rop d Q (ftest d Q w) x = -ftest d Q w x := by
  have e : ftest d Q w = Psi d Q w + (-w⁻¹) • Psi d Q w⁻¹ := by
    funext y
    simp only [ftest_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw' : 0 < w⁻¹ := inv_pos.mpr hw
  rw [e, Rop_add d hQ hk (Psi_N0OK hd hQ hw) ((Psi_N0OK hd hQ hw').smul _) hx, Rop_smul,
    Rop_Psi hd hQ hw hx, Rop_Psi hd hQ hw' hx, inv_inv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem Vfun_bound {d : ℕ} (hd : 3 ≤ d) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / (2 * d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ, 0 < Q → ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ C * x ^ (-τ) := by
  have hd0 : (0 : ℝ) < d := by positivity
  obtain ⟨C1, h1⟩ := mainterm_large (GR_mtg hd) hτ0 (ς := 1)
    (by rw [show 4 * ((d : ℝ) / 2) = 2 * d by ring]; exact hτ) (Or.inl rfl)
  obtain ⟨C2, h2⟩ := mainterm_small (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1
  refine ⟨max C1 0 + max C2 0, by positivity, fun Q hQ x hx => ?_⟩
  set u := x / Q
  have hu : 0 < u := by positivity
  have hQτ : 0 < Q ^ (-τ) := by positivity
  have ex : Q ^ (-τ) * u ^ (-τ) = x ^ (-τ) := by
    simp only [u]
    rw [Real.div_rpow hx.le hQ.le, Real.rpow_neg hQ.le, Real.rpow_neg hx.le]
    have : 0 < Q ^ τ := by positivity
    field_simp
  have hW : |mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 u| ≤
      (max C1 0 + max C2 0) * u ^ (-τ) := by
    have hu0 : 0 ≤ u ^ (-τ) := by positivity
    rcases le_or_gt 1 u with hu1 | hu1
    · refine (h1 u hu1).trans ?_
      have : C1 ≤ max C1 0 + max C2 0 := by
        linarith [le_max_left C1 0, le_max_right C2 0]
      exact mul_le_mul_of_nonneg_right this hu0
    · refine (h2 u hu).trans ?_
      have k1 : u ^ (2 / 5 : ℝ) ≤ u ^ (-τ) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1.le (by linarith)
      have k2 : C2 ≤ max C2 0 := le_max_left _ _
      have k3 : 0 ≤ u ^ (2 / 5 : ℝ) := by positivity
      have k4 : 0 ≤ max C1 0 := le_max_right _ _
      have k5 : 0 ≤ max C2 0 := le_max_right _ _
      calc C2 * u ^ (2 / 5 : ℝ) ≤ max C2 0 * u ^ (2 / 5 : ℝ) := by gcongr
        _ ≤ max C2 0 * u ^ (-τ) := by gcongr
        _ ≤ (max C1 0 + max C2 0) * u ^ (-τ) := by nlinarith
  unfold Vfun
  rw [abs_mul, abs_of_pos hQτ, ← ex]
  calc Q ^ (-τ) * |mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 u|
      ≤ Q ^ (-τ) * ((max C1 0 + max C2 0) * u ^ (-τ)) := by gcongr
    _ = _ := by ring

theorem Vfun_continuousOn {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) :
    ContinuousOn (Vfun d Q τ) (Ioi 0) :=
  continuousOn_const.mul ((mainterm_continuous (GR_mtg hd) hτ0 1).comp
    (continuous_id.div_const Q).continuousOn fun _ hx => div_pos hx hQ)

theorem Vfun_Psi_int {d : ℕ} (hd : 3 ≤ d) {Q τ v : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / (2 * d)) (hv : 0 < v) :
    IntegrableOn (fun x => Vfun d Q τ x * Psi d Q v x) (Ioi 0) := by
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ' : τ < 1 / 2 := by
    have : 1 / (2 * (d : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  obtain ⟨CV, hCV, hVb⟩ := Vfun_bound hd hτ0 hτ
  obtain ⟨C, hC, h⟩ := Psi_two hd hQ hv
  have i1 := integrableOn_of_two (Psi_aesm hd hQ hv) hC hC (fun x hx => (h x hx).1)
    (fun x hx => (h x hx).2) hτ0 hτ'
  refine (i1.const_mul CV).mono' (((Vfun_continuousOn hd hQ hτ0).mul
    (Psi_continuousOn hd hQ hv)).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := hVb Q hQ x hx
  calc |Vfun d Q τ x| * |Psi d Q v x| ≤ CV * x ^ (-τ) * |Psi d Q v x| := by gcongr
    _ = CV * (|Psi d Q v x| * x ^ (-τ)) := by ring

theorem V_ftest {d : ℕ} (hd : 3 ≤ d) {Q τ w : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / (2 * d)) (hw : 0 < w) :
    ∫ x in Ioi 0, Vfun d Q τ x * ftest d Q w x = 0 := by
  have key : ∀ v : ℝ, 0 < v → ∫ x in Ioi 0, Vfun d Q τ x * Psi d Q v x =
      Q ^ (-τ) * Q * ∫ x in Ioi 0, mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 x *
        Phi d (x * v) := by
    intro v hv
    have h := integral_comp_mul_left_Ioi (fun u =>
      mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 u * Phi d (u * v)) 0 (inv_pos.mpr hQ)
    rw [mul_zero, inv_inv, smul_eq_mul] at h
    have e2 : ∫ x in Ioi 0, Vfun d Q τ x * Psi d Q v x = Q ^ (-τ) * ∫ x in Ioi 0,
        mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 (Q⁻¹ * x) * Phi d (Q⁻¹ * x * v) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [Vfun, Psi]
      rw [show x / Q = Q⁻¹ * x by ring, show x * (v / Q) = Q⁻¹ * x * v by ring]
      ring
    rw [e2, h]
    ring
  have hw' : 0 < w⁻¹ := inv_pos.mpr hw
  have e : (fun x => Vfun d Q τ x * ftest d Q w x) = fun x =>
      Vfun d Q τ x * Psi d Q w x - w⁻¹ * (Vfun d Q τ x * Psi d Q w⁻¹ x) := by
    funext x; rw [ftest_apply]; ring
  rw [e, integral_sub (Vfun_Psi_int hd hQ hτ0 hτ hw) ((Vfun_Psi_int hd hQ hτ0 hτ hw').const_mul _),
    integral_const_mul, key w hw, key _ hw', Phi_reflect hd hτ0 hw]
  ring

end Selberg.Positive
