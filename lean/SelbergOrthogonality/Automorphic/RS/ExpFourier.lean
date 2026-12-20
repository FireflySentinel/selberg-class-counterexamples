module

public import SelbergOrthogonality.Automorphic.RS.Whittaker
public import SelbergOrthogonality.Automorphic.Cusp.TorusCalc
public import SelbergOrthogonality.Automorphic.Eisenstein.Poisson

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Eisenstein (toTorus intVec dotR weight weight1)
open scoped ContDiff

namespace Selberg.Automorphic.RS

variable {k : ℕ}

def pdr (i : Fin k) (u : (Fin k → ℝ) → ℂ) : (Fin k → ℝ) → ℂ :=
  fun y => fderiv ℝ u y (Pi.single i 1)

theorem contDiff_pdr {u : (Fin k → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (i : Fin k) :
    ContDiff ℝ ∞ (pdr i u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def ex (m : Fin k → ℤ) (x : Fin k → ℝ) : ℂ := UnitAddTorus.mFourier m (toTorus x)

theorem ex_eq (m : Fin k → ℤ) (x : Fin k → ℝ) :
    ex m x = exp (2 * Real.pi * I * (dotR (intVec m) x : ℂ)) :=
  Eisenstein.mFourier_toTorus m x

theorem continuous_ex (m : Fin k → ℤ) : Continuous (ex m) :=
  (UnitAddTorus.mFourier m).continuous.comp Eisenstein.continuous_toTorus

theorem norm_ex (m : Fin k → ℤ) (x : Fin k → ℝ) : ‖ex m x‖ = 1 := by
  rw [ex_eq]
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * dotR (intVec m) x) using 2
  push_cast
  ring_nf

theorem ex_periodic (m : Fin k → ℤ) : ZPeriodic (ex m) := fun l x =>
  congrArg (UnitAddTorus.mFourier m) (Eisenstein.toTorus_add_intVec x l)

theorem ex_add (m : Fin k → ℤ) (x y : Fin k → ℝ) : ex m (x + y) = ex m x * ex m y := by
  rw [ex_eq, ex_eq, ex_eq, ← Complex.exp_add]
  congr 1
  simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem ex_neg_mul (m : Fin k → ℤ) (x : Fin k → ℝ) : ex (-m) x * ex m x = 1 := by
  have h : dotR (intVec (-m)) x = -dotR (intVec m) x := by
    simp [dotR, intVec, Finset.sum_neg_distrib]
  rw [ex_eq, ex_eq, ← Complex.exp_add, h]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem ex_single (m : Fin k → ℤ) (i : Fin k) (h : ℝ) :
    ex m (h • Pi.single i 1) = exp (2 * Real.pi * I * (m i : ℂ) * h) := by
  have hd : dotR (intVec m) (h • Pi.single i 1) = (m i : ℝ) * h := by
    simp [dotR, intVec, Pi.single_apply]
  rw [ex_eq, hd]
  push_cast
  ring_nf

theorem toTorus_liftT (t : UnitAddTorus (Fin k)) : toTorus (liftT t) = t :=
  funext fun i => coe_liftC (t i)

theorem zper_lift {H : (Fin k → ℝ) → ℂ} (hp : ZPeriodic H) (x : Fin k → ℝ) :
    H (liftT (toTorus x)) = H x :=
  hp.eq_of_coe fun _ => coe_liftC _

theorem zper_mul {G H : (Fin k → ℝ) → ℂ} (hG : ZPeriodic G) (hH : ZPeriodic H) :
    ZPeriodic fun x => G x * H x := fun l x => by
  show G _ * H _ = G x * H x
  rw [hG, hH]

theorem zper_pd {G : (Fin k → ℝ) → ℂ} (hG : ZPeriodic G) (i : Fin k) :
    ZPeriodic (pdr i G) := by
  intro l x
  have h : (fun y => G (y + fun j => (l j : ℝ))) = G := funext fun y => hG l y
  show fderiv ℝ G _ _ = fderiv ℝ G x _
  rw [← fderiv_comp_add_right, h]

theorem exists_bound_of_zper {H : (Fin k → ℝ) → ℂ} (hc : Continuous H) (hp : ZPeriodic H) :
    ∃ C, ∀ x, ‖H x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_lift hc
  exact ⟨C, fun x => zper_lift hp x ▸ hC (toTorus x)⟩

theorem norm_torusAvg_le {H : (Fin k → ℝ) → ℂ} {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C) :
    ‖torusAvg H‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin k))))
    (f := fun t => H (liftT t)) (Eventually.of_forall fun t => hC _)
  have hv : (volume : Measure (UnitAddTorus (Fin k))).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]
  rw [hv, mul_one] at h
  exact h

def fco (G : (Fin k → ℝ) → ℂ) (m : Fin k → ℤ) : ℂ := torusAvg fun x => G x * ex (-m) x

theorem integrable_fco {H : (Fin k → ℝ) → ℂ} (hH : Continuous H) (m : Fin k → ℤ) :
    Integrable (fun t : UnitAddTorus (Fin k) => H (liftT t) * ex (-m) (liftT t)) :=
  integrable_lift (hH.mul (continuous_ex _))

theorem fco_sub {G H : (Fin k → ℝ) → ℂ} (hG : Continuous G) (hH : Continuous H)
    (m : Fin k → ℤ) : fco (fun x => G x - H x) m = fco G m - fco H m := by
  unfold fco torusAvg
  simp_rw [sub_mul]
  exact integral_sub (integrable_fco hG m) (integrable_fco hH m)

theorem fco_const_mul (c : ℂ) (G : (Fin k → ℝ) → ℂ) (m : Fin k → ℤ) :
    fco (fun x => c * G x) m = c * fco G m := by
  unfold fco
  simp_rw [mul_assoc]
  exact torusAvg_const_mul _ _

theorem fco_sum {ι : Type*} (s : Finset ι) {G : ι → (Fin k → ℝ) → ℂ}
    (hG : ∀ i, Continuous (G i)) (m : Fin k → ℤ) :
    fco (fun x => ∑ i ∈ s, G i x) m = ∑ i ∈ s, fco (G i) m := by
  unfold fco torusAvg
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => integrable_fco (hG i) m

theorem norm_fco_le {H : (Fin k → ℝ) → ℂ} {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C) (m : Fin k → ℤ) :
    ‖fco H m‖ ≤ C :=
  norm_torusAvg_le fun x => by rw [norm_mul, norm_ex, mul_one]; exact hC x

theorem fco_shift {G : (Fin k → ℝ) → ℂ} (hp : ZPeriodic G) (y : Fin k → ℝ) (m : Fin k → ℤ) :
    torusAvg (fun x => G (x + y) * ex (-m) x) = ex m y * fco G m := by
  have hq : ZPeriodic fun x => G x * ex (-m) x := zper_mul hp (ex_periodic _)
  have e1 : (fun x => G (x + y) * ex (-m) x) =
      fun x => ex m y * (G (x + y) * ex (-m) (x + y)) := by
    funext x
    rw [ex_add (-m)]
    linear_combination (-(G (x + y) * ex (-m) x)) * ex_neg_mul m y
  have e2 := hq.torusAvg_add y
  rw [e1, torusAvg_const_mul, e2]
  rfl

theorem fco_pd {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ 1 G) (hp : ZPeriodic G) (i : Fin k)
    (m : Fin k → ℤ) : fco (pdr i G) m = 2 * Real.pi * I * (m i : ℂ) * fco G m := by
  set e : Fin k → ℝ := Pi.single i 1
  have hdiff : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hc : Continuous (pdr i G) :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hH : HasDerivAt (fun h : ℝ => torusAvg fun x => G (x + h • e) * ex (-m) x)
      (fco (pdr i G) m) 0 := by
    have := hasDerivAt_torusAvg (F := fun h x => G (x + h • e) * ex (-m) x)
      (F' := fun h x => pdr i G (x + h • e) * ex (-m) x)
      (fun t => (hdiff.continuous.comp (continuous_id.add continuous_const)).mul
        (continuous_ex _))
      ((hc.comp (continuous_snd.add (continuous_fst.smul continuous_const))).mul
        ((continuous_ex _).comp continuous_snd))
      (fun t x => by
        have h1 : HasDerivAt (fun u : ℝ => x + u • e) e t := by
          simpa using ((hasDerivAt_id t).smul_const e).const_add x
        exact ((hdiff _).hasFDerivAt.comp_hasDerivAt t h1).mul_const _) 0
    simpa [fco] using this
  have hE : (fun h : ℝ => torusAvg fun x => G (x + h • e) * ex (-m) x) =
      fun h : ℝ => exp (2 * Real.pi * I * (m i : ℂ) * (h : ℂ)) * fco G m := by
    funext h
    rw [fco_shift hp, ex_single]
  have hR : HasDerivAt (fun h : ℝ => exp (2 * Real.pi * I * (m i : ℂ) * (h : ℂ)) * fco G m)
      (2 * Real.pi * I * (m i : ℂ) * fco G m) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => 2 * Real.pi * I * (m i : ℂ) * (h : ℂ))
        (2 * Real.pi * I * (m i : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 * Real.pi * I * (m i : ℂ))
    simpa using h1.cexp.mul_const (fco G m)
  rw [hE] at hH
  exact hH.unique hR

def lap (G : (Fin k → ℝ) → ℂ) : (Fin k → ℝ) → ℂ :=
  fun x => G x - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∑ i, pdr i (pdr i G) x

def sq1 (m : Fin k → ℤ) : ℝ := 1 + ∑ i, (m i : ℝ) ^ 2

theorem contDiff_lap {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (lap G) :=
  hG.sub (contDiff_const.mul
    (ContDiff.sum fun i _ => contDiff_pdr (contDiff_pdr hG i) i))

theorem zper_lap {G : (Fin k → ℝ) → ℂ} (hp : ZPeriodic G) : ZPeriodic (lap G) := by
  intro l x
  show G _ - _ * ∑ i, _ = G x - _ * ∑ i, _
  rw [hp]
  congr 2
  exact Finset.sum_congr rfl fun i _ => zper_pd (zper_pd hp i) i l x

theorem fco_lap {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) (hp : ZPeriodic G)
    (m : Fin k → ℤ) : fco (lap G) m = (sq1 m : ℂ) * fco G m := by
  have hpd : ∀ i, ContDiff ℝ ∞ (pdr i G) := fun i => contDiff_pdr hG i
  have h2 : ∀ i, fco (pdr i (pdr i G)) m =
      (2 * Real.pi * I * (m i : ℂ)) ^ 2 * fco G m := by
    intro i
    rw [fco_pd ((hpd i).of_le (by simp)) (zper_pd hp i), fco_pd (hG.of_le (by simp)) hp]
    ring
  have hs : ∑ i, fco (pdr i (pdr i G)) m =
      -((4 * Real.pi ^ 2 : ℝ) : ℂ) * ((∑ i, (m i : ℝ) ^ 2 : ℝ) : ℂ) * fco G m := by
    simp_rw [h2]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
    rw [I_sq]
    ring
  have h4 : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
  have hcs : Continuous fun x => ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∑ i, pdr i (pdr i G) x :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (contDiff_pdr (hpd i) i).continuous)
  unfold lap
  rw [fco_sub hG.continuous hcs, fco_const_mul,
    fco_sum _ fun i => (contDiff_pdr (hpd i) i).continuous, hs, sq1]
  field_simp
  push_cast
  ring

theorem lap_iter {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) (hp : ZPeriodic G) (r : ℕ) :
    ContDiff ℝ ∞ (lap^[r] G) ∧ ZPeriodic (lap^[r] G) ∧
      ∀ m, fco (lap^[r] G) m = (sq1 m : ℂ) ^ r * fco G m := by
  induction r with
  | zero => exact ⟨hG, hp, fun m => by simp⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨contDiff_lap h1, zper_lap h2, fun m => ?_⟩
    rw [fco_lap h1 h2, h3, pow_succ]
    ring

theorem prod_le_sq1 (m : Fin k → ℤ) :
    ∏ j, (1 + |(m j : ℝ)|) ^ 2 ≤ (2 * sq1 m) ^ k := by
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  have hj : (m j : ℝ) ^ 2 ≤ ∑ i, (m i : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  have ha := abs_nonneg (m j : ℝ)
  have hsq := sq_abs (m j : ℝ)
  unfold sq1
  nlinarith [sq_nonneg (|(m j : ℝ)| - 1)]

theorem weight_intVec (m : Fin k → ℤ) :
    weight (intVec m) = (∏ j, (1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
  simp [weight, weight1, intVec, Finset.prod_inv_distrib]

theorem norm_fco_le_weight {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) (hp : ZPeriodic G)
    {C : ℝ} (hC : ∀ x, ‖(lap^[k] G) x‖ ≤ C) (m : Fin k → ℤ) :
    ‖fco G m‖ ≤ 2 ^ k * C * weight (intVec m) := by
  obtain ⟨-, -, h3⟩ := lap_iter hG hp k
  have hb := norm_fco_le hC m
  rw [h3, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by unfold sq1; positivity)] at hb
  have hP := prod_le_sq1 m
  have hPpos : 0 < ∏ j, (1 + |(m j : ℝ)|) ^ 2 := Finset.prod_pos fun j _ => by positivity
  rw [weight_intVec, ← div_eq_mul_inv, le_div_iff₀ hPpos]
  calc ‖fco G m‖ * ∏ j, (1 + |(m j : ℝ)|) ^ 2 ≤ ‖fco G m‖ * (2 * sq1 m) ^ k :=
        mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = 2 ^ k * (sq1 m ^ k * ‖fco G m‖) := by rw [mul_pow]; ring
    _ ≤ 2 ^ k * C := mul_le_mul_of_nonneg_left hb (by positivity)

theorem summable_fco {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) (hp : ZPeriodic G) :
    Summable fun m => ‖fco G m‖ := by
  obtain ⟨h1, h2, -⟩ := lap_iter hG hp k
  obtain ⟨C, hC⟩ := exists_bound_of_zper h1.continuous h2
  exact Summable.of_nonneg_of_le (fun m => norm_nonneg _) (norm_fco_le_weight hG hp hC)
    (Eisenstein.summable_weight_int.mul_left _)

theorem hasSum_fco {G : (Fin k → ℝ) → ℂ} (hc : Continuous G) (hp : ZPeriodic G)
    (hs : Summable fun m => ‖fco G m‖) (x : Fin k → ℝ) :
    HasSum (fun m => fco G m * ex m x) (G x) := by
  have hq := Eisenstein.isOpenQuotientMap_toTorus (n := k)
  let F : C(UnitAddTorus (Fin k), ℂ) := ⟨fun t => G (liftT t), by
    rw [hq.isQuotientMap.continuous_iff]
    exact hc.congr fun x => (zper_lift hp x).symm⟩
  have hF : UnitAddTorus.mFourierCoeff F = fco G := by
    funext m
    have e : (fun t : UnitAddTorus (Fin k) => UnitAddTorus.mFourier (-m) t • F t) =
        fun t => G (liftT t) * ex (-m) (liftT t) := by
      funext t
      simp only [smul_eq_mul, ex, toTorus_liftT, F, ContinuousMap.coe_mk]
      ring
    have hμ : (Measure.pi fun _ : Fin k => (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
        (volume : Measure (UnitAddTorus (Fin k))) := by
      rw [MeasureTheory.volume_pi]
      congr 1
      funext
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      simp
    rw [UnitAddTorus.mFourierCoeff, e]
    change ∫ t, G (liftT t) * ex (-m) (liftT t) ∂(Measure.pi fun _ => AddCircle.haarAddCircle) = _
    rw [hμ]
    rfl
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F)
    (by rw [hF]; exact hs.of_norm) (toTorus x)
  rw [hF] at h
  have hx : F (toTorus x) = G x := zper_lift hp x
  rw [hx] at h
  exact h

theorem hasSum_fco_smooth {G : (Fin k → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) (hp : ZPeriodic G)
    (x : Fin k → ℝ) : HasSum (fun m => fco G m * ex m x) (G x) :=
  hasSum_fco hG.continuous hp (summable_fco hG hp) x

end Selberg.Automorphic.RS
