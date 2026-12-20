module

public import SelbergOrthogonality.Automorphic.Measure.One
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Topology ENNReal Function

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

def scA (u : ℝ) (x : AdelicGL n) : AdelicGL n := (scal (Real.exp u) x.1, x.2)

def zA (u : ℝ) : AdelicGL n := (scal (Real.exp u) 1, 1)

theorem scal_one_mul {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) : scal c 1 * g = scal c g := by
  ext1
  rw [Units.val_mul, val_scal hc, val_scal hc, Units.val_one, smul_mul_assoc, one_mul]

theorem scal_scal {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (g : GL (Fin n) ℝ) :
    scal a (scal b g) = scal (a * b) g := by
  ext1
  rw [val_scal ha, val_scal hb, val_scal (mul_ne_zero ha hb), smul_smul]

theorem scA_eq (u : ℝ) (x : AdelicGL n) : scA u x = zA u * x :=
  Prod.ext (scal_one_mul (Real.exp_ne_zero u) x.1).symm (one_mul _).symm

theorem scA_scA (u v : ℝ) (x : AdelicGL n) : scA u (scA v x) = scA (u + v) x := by
  unfold scA
  rw [scal_scal (Real.exp_ne_zero u) (Real.exp_ne_zero v), ← Real.exp_add]

theorem adNorm_scA (u : ℝ) (x : AdelicGL n) : adNorm (scA u x) = Real.exp (n * u) * adNorm x := by
  unfold adNorm scA
  rw [det_scal (Real.exp_ne_zero u), abs_mul, abs_pow, abs_of_pos (Real.exp_pos u),
    ← Real.exp_nat_mul, mul_assoc]

theorem measurable_scA : Measurable fun p : AdelicGL n × ℝ => scA p.2 p.1 :=
  (measurable_scal.comp ((Real.measurable_exp.comp measurable_snd).prodMk
    (measurable_fst.comp measurable_fst))).prodMk (measurable_snd.comp measurable_fst)

theorem toOne_eq_scA (x : AdelicGL n) :
    toOne x = scA (-(Real.log (adNorm x) / n)) x := by
  unfold toOne scA
  rw [Real.rpow_def_of_pos (adNorm_pos x)]
  congr 3
  ring

theorem lintegral_scA_eq {f : AdelicGL n → ℝ≥0∞} (v : ℝ) (x : AdelicGL n) :
    ∫⁻ u, f (scA u (scA v x)) = ∫⁻ u, f (scA u x) := by
  simp_rw [scA_scA]
  exact lintegral_add_right_eq_self (fun u => f (scA u x)) v

theorem mem_shell_iff (hn : 0 < n) (u : ℝ) (y : AdelicGL n) :
    (Real.exp (n * u) ≤ adNorm y ∧ adNorm y < Real.exp (n * u) * Real.exp n) ↔
      u ∈ Ioc (Real.log (adNorm y) / n - 1) (Real.log (adNorm y) / n) := by
  have hy := adNorm_pos y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_add, ← Real.le_log_iff_exp_le hy, ← Real.log_lt_iff_lt_exp hy, mem_Ioc,
    sub_lt_iff_lt_add, le_div_iff₀ hn', div_lt_iff₀ hn']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem lintegral_haarA (hn : 0 < n) {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂haarA n = ∫⁻ g, ∫⁻ u, f (scA u g) ∂volume ∂haar1 n := by
  have hm : Measurable fun p : AdelicGL n × ℝ => f (scA p.2 p.1) := hf.comp measurable_scA
  have hF : Measurable fun x : AdelicGL n => ∫⁻ u, f (scA u x) := hm.lintegral_prod_right'
  set S : ℝ → Set (AdelicGL n) := fun u =>
    {y | Real.exp (n * u) ≤ adNorm y ∧ adNorm y < Real.exp (n * u) * Real.exp n}
  have hSm : Measurable fun p : AdelicGL n × ℝ => (S p.2).indicator f p.1 := by
    refine Measurable.ite ?_ (hf.comp measurable_fst) measurable_const
    refine (measurableSet_le ?_ (measurable_adNorm.comp measurable_fst)).inter
      (measurableSet_lt (measurable_adNorm.comp measurable_fst) ?_)
    · exact Real.measurable_exp.comp (measurable_const.mul measurable_snd)
    · exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul_const _
  have hinner : ∀ u : ℝ, ∫⁻ x in band n, f (scA u x) ∂haarA n = ∫⁻ y, (S u).indicator f y ∂haarA n := by
    intro u
    rw [← lintegral_indicator measurableSet_band,
      ← lintegral_mul_left_eq_self ((S u).indicator f) (zA u)]
    refine lintegral_congr fun x => ?_
    have hx : zA u * x ∈ S u ↔ x ∈ band n := by
      simp only [S, mem_ofPred_eq, band, mem_preimage, mem_Ico, ← scA_eq, adNorm_scA]
      have he := Real.exp_pos (n * u)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(le_mul_iff_one_le_right he).mp h1, (mul_lt_mul_iff_right₀ he).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(le_mul_iff_one_le_right he).mpr h1, (mul_lt_mul_iff_right₀ he).mpr h2⟩
    by_cases h : x ∈ band n
    · rw [indicator_of_mem h, indicator_of_mem (hx.mpr h), scA_eq]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mp h)]
  rw [haar1, lintegral_map hF measurable_toOne]
  simp_rw [toOne_eq_scA, lintegral_scA_eq]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap (f := fun u y => (S u).indicator f y)
    ((hSm.comp measurable_swap).aemeasurable)]
  refine lintegral_congr fun y => ?_
  have e : ∀ u, (S u).indicator f y =
      (Ioc (Real.log (adNorm y) / n - 1) (Real.log (adNorm y) / n)).indicator (fun _ => f y) u := by
    intro u
    by_cases h : u ∈ Ioc (Real.log (adNorm y) / n - 1) (Real.log (adNorm y) / n)
    · rw [indicator_of_mem h, indicator_of_mem (show y ∈ S u from (mem_shell_iff hn u y).mpr h)]
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show y ∉ S u from mt (mem_shell_iff hn u y).mp h)]
  simp_rw [e]
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
  simp

theorem lintegral_Ioi_inv {h : ℝ → ℝ≥0∞} :
    ∫⁻ t in Ioi 0, h t * ENNReal.ofReal t⁻¹ = ∫⁻ u, h (Real.exp u) := by
  have e := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => h t * ENNReal.ofReal t⁻¹)
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at e
  rw [e]
  refine lintegral_congr fun u => ?_
  rw [abs_of_pos (Real.exp_pos u), mul_comm, mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr
    (Real.exp_pos u).le), inv_mul_cancel₀ (Real.exp_ne_zero u), ENNReal.ofReal_one, mul_one]

theorem lintegral_haarA' (hn : 0 < n) {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂haarA n = ∫⁻ g, ∫⁻ t in Ioi 0,
      f (scal t g.1, g.2) * ENNReal.ofReal t⁻¹ ∂volume ∂haar1 n := by
  rw [lintegral_haarA hn hf]
  refine lintegral_congr fun g => ?_
  rw [lintegral_Ioi_inv (h := fun t => f (scal t g.1, g.2))]
  rfl

theorem haarA_eq_map (hn : 0 < n) :
    haarA n = ((haar1 n).prod volume).map fun p : AdelicGL n × ℝ => scA p.2 p.1 := by
  ext A hA
  rw [Measure.map_apply measurable_scA hA, ← lintegral_indicator_one hA,
    lintegral_haarA hn (measurable_one.indicator hA), ← lintegral_indicator_one (measurable_scA hA),
    lintegral_prod _ (measurable_one.indicator (measurable_scA hA)).aemeasurable]
  rfl

instance sFinite_haar1 : SFinite (haar1 n) := by
  unfold haar1; infer_instance

theorem integral_haarA (hn : 0 < n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AdelicGL n → E} (hf : Integrable f (haarA n)) :
    ∫ x, f x ∂haarA n = ∫ g, ∫ u, f (scA u g) ∂volume ∂haar1 n := by
  rw [haarA_eq_map hn] at hf ⊢
  rw [integral_map measurable_scA.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (fun p : AdelicGL n × ℝ => f (scA p.2 p.1)) (hf.comp_measurable measurable_scA)

end Selberg.Automorphic.Measure
