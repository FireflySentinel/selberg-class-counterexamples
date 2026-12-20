module

public import SelbergDefinitions.Radial.Transform
public import SelbergOrthogonality.Radial.Cell

@[expose] public section

noncomputable section
open Real Set MeasureTheory Matrix
namespace Selberg.Radial

variable {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ}

theorem mem_atoms (ha : 0 ≤ c.a) (hb : 0 ≤ c.b) {n : ℕ} :
    n ∈ atoms c ↔ c.a < n ∧ (n:ℝ) ≤ c.b := by
  unfold atoms
  rw [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

theorem AA_continuous (k : ℕ) (T : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) : Continuous (AA k T S p) := by
  unfold AA
  have hv : Continuous (vv k) := continuous_pi fun i => continuous_pow _
  exact continuous_const.dotProduct (continuous_const.matrix_mulVec hv)

theorem wt_continuous (p : ℕ) : Continuous (c.wt d Q k p) := by
  unfold Cell.wt Cell.tr
  exact (AA_continuous _ _ _ _).comp ((continuous_id.sub continuous_const).div_const _)

theorem ker_cont_t (hd : 0 < d) (s : ℝ) : Continuous (c.ker d Q k s) := by
  unfold Cell.ker
  have hj := jker_continuous hd
  exact (hj.comp (continuous_const.mul continuous_id)).sub (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (hj.comp (continuous_const.mul continuous_id)))

theorem ker_cont_s (hd : 0 < d) (t : ℝ) : Continuous fun s => c.ker d Q k s t := by
  unfold Cell.ker
  have hj := jker_continuous hd
  exact (hj.comp (continuous_id.mul continuous_const)).sub (continuous_finsetSum _ fun p _ =>
    (wt_continuous p).mul continuous_const)

theorem rI_meas : MeasurableSet (rI d Q c) := measurableSet_Ioc

theorem rI_sub (hQ : 0 < Q) (ha : 0 ≤ c.a) : rI d Q c ⊆ Ioi 0 := fun _ hs =>
  lt_of_le_of_lt (rad_nonneg d hQ ha) hs.1

theorem atoms_rad (hd : 0 < d) (hQ : 0 < Q) (hc : c.Good d Q k lam) {n : ℕ} (hn : n ∈ atoms c) :
    rad d Q n ∈ rI d Q c := by
  have ha := hc.a_nonneg
  obtain ⟨h1, h2⟩ := (mem_atoms ha (ha.trans hc.a_lt.le)).mp hn
  exact ⟨Cell.rad_strict hd hQ ha h1, Cell.rad_mono hd hQ (ha.trans h1.le) h2⟩

theorem weight_nonneg {s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) : 0 ≤ Ωc d * s ^ (d-1) :=
  mul_nonneg (Ωc_pos hd).le (rpow_nonneg hs _)

theorem Tcell_bound (hd : 0 < d) (hQ : 0 < Q) (hc : c.Good d Q k lam) {ξ : ℝ} {N γ g : ℝ → ℝ}
    {e : ℕ → ℝ}
    (hN : ∀ s ∈ rI d Q c, ∀ t, (1 + |t|) ^ ξ * |c.ker d Q k s t| ≤ N s)
    (hg : ∀ s ∈ rI d Q c, |g s| ≤ γ s)
    (hi : IntegrableOn (fun s => N s * γ s * (Ωc d * s ^ (d-1))) (rI d Q c)) (t : ℝ) :
    (1 + |t|) ^ ξ * |Tcell d Q k c g e t| ≤
      (∫ s in rI d Q c, N s * γ s * (Ωc d * s ^ (d-1))) +
        ∑ n ∈ atoms c, |e n| * N (rad d Q n) := by
  set X := (1 + |t|) ^ ξ
  have hX : 0 < X := by positivity
  have hk : ∀ s ∈ rI d Q c, |c.ker d Q k s t| ≤ N s / X := fun s hs => by
    rw [le_div_iff₀ hX, mul_comm]; exact hN s hs t
  have h1 : |∫ s in rI d Q c, c.ker d Q k s t * g s * (Ωc d * s ^ (d-1))| ≤
      (∫ s in rI d Q c, N s * γ s * (Ωc d * s ^ (d-1))) / X := by
    rw [← integral_div]
    refine norm_integral_le_of_norm_le (f := fun s => c.ker d Q k s t * g s * (Ωc d * s ^ (d-1)))
      (hi.div_const X)
      (ae_restrict_of_forall_mem rI_meas fun s hs => ?_)
    have hw := weight_nonneg hd (rI_sub hQ hc.a_nonneg hs).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, le_div_iff₀ hX]
    have hγ : 0 ≤ γ s := (abs_nonneg _).trans (hg s hs)
    have := hk s hs
    rw [le_div_iff₀ hX] at this
    calc |c.ker d Q k s t| * |g s| * (Ωc d * s ^ (d-1)) * X
        = (|c.ker d Q k s t| * X) * |g s| * (Ωc d * s ^ (d-1)) := by ring
      _ ≤ N s * γ s * (Ωc d * s ^ (d-1)) := by
          gcongr
          · exact (mul_nonneg (abs_nonneg _) hX.le).trans this
          · exact hg s hs
  have h2 : ∀ n ∈ atoms c, |e n * c.ker d Q k (rad d Q n) t| ≤ |e n| * N (rad d Q n) / X :=
    fun n hn => by
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hk _ (atoms_rad hd hQ hc hn)) (abs_nonneg _)
  unfold Tcell
  calc X * |(∫ s in rI d Q c, c.ker d Q k s t * g s * (Ωc d * s ^ (d-1))) +
        ∑ n ∈ atoms c, e n * c.ker d Q k (rad d Q n) t|
      ≤ X * ((∫ s in rI d Q c, N s * γ s * (Ωc d * s ^ (d-1))) / X +
          ∑ n ∈ atoms c, |e n| * N (rad d Q n) / X) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h2)
    _ = _ := by
        rw [← Finset.sum_div, ← add_div, mul_div_cancel₀ _ hX.ne']

theorem Tcell_continuous (hd : 0 < d) (hQ : 0 < Q) (hc : c.Good d Q k lam) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {N γ g : ℝ → ℝ} {e : ℕ → ℝ} (hgm : Measurable g)
    (hN : ∀ s ∈ rI d Q c, ∀ t, (1 + |t|) ^ ξ * |c.ker d Q k s t| ≤ N s)
    (hg : ∀ s ∈ rI d Q c, |g s| ≤ γ s)
    (hi : IntegrableOn (fun s => N s * γ s * (Ωc d * s ^ (d-1))) (rI d Q c)) :
    Continuous (Tcell d Q k c g e) := by
  unfold Tcell
  have hat : Continuous fun t => ∑ n ∈ atoms c, e n * c.ker d Q k (rad d Q n) t :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (ker_cont_t hd _)
  refine Continuous.add ?_ hat
  refine continuous_of_dominated (bound := fun s => N s * γ s * (Ωc d * s ^ (d-1)))
    (fun t => ?_) (fun t => ae_restrict_of_forall_mem rI_meas fun s hs => ?_) hi
    (ae_of_all _ fun s => ?_)
  · refine (((ker_cont_s hd t).measurable.mul hgm).mul ?_).aestronglyMeasurable
    exact measurable_const.mul (measurable_id.pow_const _)
  · have hw := weight_nonneg hd (rI_sub hQ hc.a_nonneg hs).le
    have h1 : 1 ≤ (1 + |t|) ^ ξ := one_le_rpow (by linarith [abs_nonneg t]) hξ
    have hk : |c.ker d Q k s t| ≤ N s :=
      le_trans (le_mul_of_one_le_left (abs_nonneg _) h1) (hN s hs t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
    gcongr
    · exact (abs_nonneg _).trans hk
    · exact hg s hs
  · exact ((ker_cont_t hd s).mul continuous_const).mul continuous_const

theorem wt_bdd (_hd : 0 < d) (_hQ : 0 < Q) (p : ℕ) :
    ∃ C, ∀ s ∈ rI d Q c, |c.wt d Q k p s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := rad d Q c.a) (b := rad d Q c.b)).exists_bound_of_continuousOn
    (wt_continuous (c := c) (d := d) (Q := Q) (k := k) p).continuousOn
  exact ⟨C, fun s hs => hC s (Ioc_subset_Icc_self hs)⟩

theorem int_wt (hd : 0 < d) (hQ : 0 < Q) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) (p : ℕ) :
    IntegrableOn (fun s => c.wt d Q k p s * g s * (Ωc d * s ^ (d-1))) (rI d Q c) := by
  obtain ⟨C, hC⟩ := wt_bdd (c := c) (k := k) hd hQ p
  have h := (hgi.norm.const_mul C).mono'
    ((wt_continuous (c := c) (d := d) (Q := Q) (k := k) p).aestronglyMeasurable.mul
      hgi.aestronglyMeasurable)
    (ae_restrict_of_forall_mem rI_meas fun s hs => by
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC s hs) (by positivity))
  exact h.congr (ae_of_all _ fun s => by simp only [Pi.mul_apply]; ring)

theorem int_jker (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) (t : ℝ) :
    IntegrableOn (fun s => jker d (s * t) * g s * (Ωc d * s ^ (d-1))) (rI d Q c) := by
  have h := (hgi.norm.const_mul 1).mono'
    (((jker_continuous (d := d) (by linarith)).comp
      (continuous_id.mul (continuous_const (y := t)))).aestronglyMeasurable.mul
      hgi.aestronglyMeasurable)
    (ae_of_all _ fun s => by
      simp only [Pi.mul_apply, Function.comp_apply, id, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (jker_abs_le hd _) (by positivity))
  exact h.congr (ae_of_all _ fun s => by simp only [Pi.mul_apply, Function.comp_apply, id]; ring)

theorem hatD_indicator (hQ : 0 < Q) (ha : 0 ≤ c.a) (g : ℝ → ℝ) (t : ℝ) :
    hatD d ((rI d Q c).indicator g) t = ∫ s in rI d Q c, jker d (s * t) * g s * (Ωc d * s ^ (d-1)) := by
  unfold hatD
  have e : ∀ s, jker d (s * t) * (rI d Q c).indicator g s * (Ωc d * s ^ (d-1)) =
      (rI d Q c).indicator (fun s => jker d (s * t) * g s * (Ωc d * s ^ (d-1))) s := fun s => by
    by_cases hs : s ∈ rI d Q c <;> simp [hs]
  simp_rw [e]
  rw [setIntegral_indicator rI_meas, inter_eq_right.mpr (rI_sub hQ ha)]

theorem Tcell_eq (hd : 1 ≤ d) (hQ : 0 < Q) (ha : 0 ≤ c.a) {g : ℝ → ℝ} {e : ℕ → ℝ}
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) (t : ℝ) :
    Tcell d Q k c g e t = hatD d ((rI d Q c).indicator g) t + hatA d Q (atoms c) e t -
      hatA d Q c.S (Dcell d Q k c g e) t := by
  have hd0 : 0 < d := by linarith
  rw [hatD_indicator hQ ha]
  unfold Tcell hatA Dcell Cell.ker
  have e1 : ∀ s, (jker d (s * t) - ∑ p ∈ c.S, c.wt d Q k p s * jker d (rad d Q p * t)) * g s *
      (Ωc d * s ^ (d-1)) = jker d (s * t) * g s * (Ωc d * s ^ (d-1)) -
        ∑ p ∈ c.S, jker d (rad d Q p * t) * (c.wt d Q k p s * g s * (Ωc d * s ^ (d-1))) :=
    fun s => by rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]; congr 1
               ; exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [e1]
  rw [integral_sub (int_jker hd hgi t) (integrable_finsetSum _ fun p _ =>
    (int_wt hd0 hQ hgi p).const_mul _), integral_finsetSum _ fun p _ =>
    (int_wt hd0 hQ hgi p).const_mul _]
  simp_rw [integral_const_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := atoms c) (t := c.S)]
  have e2 : ∀ p ∈ c.S, ∀ n ∈ atoms c, e n * (c.wt d Q k p (rad d Q n) * jker d (rad d Q p * t)) =
      c.wt d Q k p (rad d Q n) * e n * jker d (rad d Q p * t) := fun _ _ _ _ => by ring
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl (e2 p hp)]
  have e3 : ∀ p ∈ c.S, jker d (rad d Q p * t) *
      ∫ s in rI d Q c, c.wt d Q k p s * g s * (Ωc d * s ^ (d-1)) =
      (∫ s in rI d Q c, c.wt d Q k p s * g s * (Ωc d * s ^ (d-1))) * jker d (rad d Q p * t) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl e3]
  ring

theorem theta_int (hd : 1 < d) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hb : ∀ t, |f t| ≤ M)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t => exp (-π * y * t^2) * f t * (Ωc d * t ^ (d-1))) (Ioi 0) := by
  have h := ((gauss_weight_integrable hd hy).const_mul M).mono'
    (show AEStronglyMeasurable (fun t => exp (-π * y * t^2) * f t * (Ωc d * t ^ (d-1)))
      (volume.restrict (Ioi 0)) from
      ((by fun_prop : Measurable fun t : ℝ => exp (-π * y * t^2)).mul hf.measurable |>.mul
        (by fun_prop : Measurable fun t : ℝ => Ωc d * t ^ (d-1))).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      have hw := weight_nonneg (d := d) (by linarith) (le_of_lt (show (0:ℝ) < t from ht))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hw]
      calc exp (-π * y * t^2) * |f t| * (Ωc d * t ^ (d-1))
          ≤ exp (-π * y * t^2) * M * (Ωc d * t ^ (d-1)) := by gcongr; exact hb t
        _ = M * (exp (-π * y * t^2) * (Ωc d * t ^ (d-1))) := by ring)
  exact h

theorem hatA_continuous (hd : 0 < d) (S : Finset ℕ) (e : ℕ → ℝ) : Continuous (hatA d Q S e) := by
  unfold hatA
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((jker_continuous hd).comp (continuous_const.mul continuous_id))

theorem hatA_bound (hd : 1 ≤ d) (S : Finset ℕ) (e : ℕ → ℝ) (t : ℝ) :
    |hatA d Q S e t| ≤ ∑ n ∈ S, |e n| := by
  unfold hatA
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (jker_abs_le hd _)

theorem ind_int (hQ : 0 < Q) (ha : 0 ≤ c.a) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) :
    IntegrableOn (fun s => (rI d Q c).indicator g s * (Ωc d * s ^ (d-1))) (Ioi 0) := by
  have e : (fun s => (rI d Q c).indicator g s * (Ωc d * s ^ (d-1))) =
      (rI d Q c).indicator (fun s => g s * (Ωc d * s ^ (d-1))) := funext fun s => by
    by_cases hs : s ∈ rI d Q c <;> simp [hs]
  rw [e, IntegrableOn, integrable_indicator_iff rI_meas, IntegrableOn,
    Measure.restrict_restrict rI_meas, inter_eq_left.mpr (rI_sub hQ ha)]
  exact hgi

theorem hatD_ind_continuous (hd : 1 ≤ d) (hQ : 0 < Q) (ha : 0 ≤ c.a) {g : ℝ → ℝ}
    (hgm : Measurable g)
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) :
    Continuous (hatD d ((rI d Q c).indicator g)) := by
  have hd0 : 0 < d := by linarith
  have hi := (ind_int hQ ha hgi).norm
  unfold hatD
  refine continuous_of_dominated (bound := fun s => ‖(rI d Q c).indicator g s * (Ωc d * s ^ (d-1))‖)
    (fun t => ?_) (fun t => ae_of_all _ fun s => ?_) hi (ae_of_all _ fun s => ?_)
  · exact ((((jker_continuous hd0).comp (continuous_id.mul continuous_const)).measurable.mul
      (hgm.indicator rI_meas)).mul (by fun_prop)).aestronglyMeasurable
  · rw [mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (jker_abs_le hd _)
  · exact (((jker_continuous hd0).comp (continuous_const.mul continuous_id)).mul
      continuous_const).mul continuous_const

theorem hatD_ind_bound (hd : 1 ≤ d) (hQ : 0 < Q) (ha : 0 ≤ c.a) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c)) (t : ℝ) :
    |hatD d ((rI d Q c).indicator g) t| ≤
      ∫ s in Ioi 0, |(rI d Q c).indicator g s * (Ωc d * s ^ (d-1))| := by
  unfold hatD
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    abs_nonneg _) ?_ (ae_of_all _ fun s => ?_))
  · exact (ind_int hQ ha hgi).abs
  · simp only
    rw [mul_assoc, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (jker_abs_le hd _)

theorem thetaD_add_sub {f₁ f₂ f₃ : ℝ → ℝ} {y : ℝ}
    (h₁ : IntegrableOn (fun t => exp (-π * y * t^2) * f₁ t * (Ωc d * t ^ (d-1))) (Ioi 0))
    (h₂ : IntegrableOn (fun t => exp (-π * y * t^2) * f₂ t * (Ωc d * t ^ (d-1))) (Ioi 0))
    (h₃ : IntegrableOn (fun t => exp (-π * y * t^2) * f₃ t * (Ωc d * t ^ (d-1))) (Ioi 0)) :
    thetaD d (fun t => f₁ t + f₂ t - f₃ t) y = thetaD d f₁ y + thetaD d f₂ y - thetaD d f₃ y := by
  unfold thetaD
  rw [← integral_add h₁ h₂, ← integral_sub (by exact h₁.add h₂) h₃]
  congr 1
  funext t
  dsimp only
  ring

theorem Tcell_theta (hd : 1 < d) (hQ : 0 < Q) (ha : 0 ≤ c.a) {g : ℝ → ℝ} {e : ℕ → ℝ}
    (hgm : Measurable g) (hgi : IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q c))
    {y : ℝ} (hy : 0 < y) :
    thetaD d (Tcell d Q k c g e) y = y ^ (-(d/2)) * (thetaD d ((rI d Q c).indicator g) (1/y) +
      ∑ n ∈ atoms c, e n * exp (-π * (1/y) * rad d Q n ^ 2) -
      ∑ p ∈ c.S, Dcell d Q k c g e p * exp (-π * (1/y) * rad d Q p ^ 2)) := by
  have hd0 : 0 < d := by linarith
  have hT : Tcell d Q k c g e = fun t => hatD d ((rI d Q c).indicator g) t +
      hatA d Q (atoms c) e t - hatA d Q c.S (Dcell d Q k c g e) t :=
    funext (Tcell_eq hd.le hQ ha hgi)
  rw [hT, thetaD_add_sub (theta_int hd (hatD_ind_continuous hd.le hQ ha hgm hgi)
      (hatD_ind_bound hd.le hQ ha hgi) hy)
    (theta_int hd (hatA_continuous hd0 _ _) (hatA_bound hd.le _ _) hy)
    (theta_int hd (hatA_continuous hd0 _ _) (hatA_bound hd.le _ _) hy),
    reflection_dens hd (hgm.indicator rI_meas) (ind_int hQ ha hgi) hy,
    reflection_atoms hd, reflection_atoms hd]
  · ring
  all_goals exact hy

namespace Scheme

variable {ι : Type*} (σ : Scheme d Q k ι)

def U (N : ι → ℝ → ℝ) (γ : ℝ → ℝ) (e : ℕ → ℝ) (i : ι) : ℝ :=
  (∫ s in rI d Q (σ.cell i), N i s * γ s * (Ωc d * s ^ (d-1))) +
    ∑ n ∈ atoms (σ.cell i), |e n| * N i (rad d Q n)

structure Dom (ξ : ℝ) (N : ι → ℝ → ℝ) (γ g : ℝ → ℝ) (e : ℕ → ℝ) : Prop where
  xi : 0 ≤ ξ
  ker : ∀ i, ∀ s ∈ rI d Q (σ.cell i), ∀ t, (1 + |t|) ^ ξ * |(σ.cell i).ker d Q k s t| ≤ N i s
  dens : ∀ s, 0 < s → |g s| ≤ γ s
  meas : Measurable g
  int : ∀ i, IntegrableOn (fun s => N i s * γ s * (Ωc d * s ^ (d-1))) (rI d Q (σ.cell i))
  gint : ∀ i, IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (rI d Q (σ.cell i))
  summ : Summable (σ.U N γ e)

variable {σ}

theorem cell_bound (hd : 0 < d) (hQ : 0 < Q) {ξ : ℝ} {N : ι → ℝ → ℝ} {γ g : ℝ → ℝ} {e : ℕ → ℝ}
    (h : σ.Dom ξ N γ g e) (i : ι) (t : ℝ) :
    (1 + |t|) ^ ξ * |Tcell d Q k (σ.cell i) g e t| ≤ σ.U N γ e i :=
  Tcell_bound hd hQ (σ.good i) (h.ker i)
    (fun s hs => h.dens s (rI_sub hQ (σ.good i).a_nonneg hs)) (h.int i) t

theorem cell_abs (hd : 0 < d) (hQ : 0 < Q) {ξ : ℝ} {N : ι → ℝ → ℝ} {γ g : ℝ → ℝ} {e : ℕ → ℝ}
    (h : σ.Dom ξ N γ g e) (i : ι) (t : ℝ) :
    |Tcell d Q k (σ.cell i) g e t| ≤ σ.U N γ e i :=
  le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_rpow (by linarith [abs_nonneg t]) h.xi)) (cell_bound hd hQ h i t)

theorem T_summable (hd : 0 < d) (hQ : 0 < Q) {ξ : ℝ} {N : ι → ℝ → ℝ} {γ g : ℝ → ℝ}
    {e : ℕ → ℝ} (h : σ.Dom ξ N γ g e) (t : ℝ) :
    Summable fun i => |Tcell d Q k (σ.cell i) g e t| :=
  h.summ.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => cell_abs hd hQ h i t)

theorem T_bound (hd : 0 < d) (hQ : 0 < Q) {ξ : ℝ} {N : ι → ℝ → ℝ} {γ g : ℝ → ℝ} {e : ℕ → ℝ}
    (h : σ.Dom ξ N γ g e) (t : ℝ) :
    (1 + |t|) ^ ξ * |σ.T g e t| ≤ ∑' i, σ.U N γ e i := by
  have hs := T_summable hd hQ h t
  have hX : 0 ≤ (1 + |t|) ^ ξ := by positivity
  calc (1 + |t|) ^ ξ * |σ.T g e t| ≤ (1 + |t|) ^ ξ * ∑' i, |Tcell d Q k (σ.cell i) g e t| := by
        gcongr
        have := norm_tsum_le_tsum_norm (f := fun i => Tcell d Q k (σ.cell i) g e t)
          (by simpa only [Real.norm_eq_abs] using hs)
        simp only [Real.norm_eq_abs] at this
        exact this
    _ = ∑' i, (1 + |t|) ^ ξ * |Tcell d Q k (σ.cell i) g e t| := (tsum_mul_left).symm
    _ ≤ ∑' i, σ.U N γ e i :=
        Summable.tsum_le_tsum (fun i => cell_bound hd hQ h i t) (hs.mul_left _) h.summ

theorem T_continuous (hd : 0 < d) (hQ : 0 < Q) {ξ : ℝ} {N : ι → ℝ → ℝ} {γ g : ℝ → ℝ}
    {e : ℕ → ℝ} (h : σ.Dom ξ N γ g e) : Continuous (σ.T g e) := by
  unfold T
  exact continuous_tsum (fun i => Tcell_continuous hd hQ (σ.good i) h.xi h.meas (h.ker i)
    (fun s hs => h.dens s (rI_sub hQ (σ.good i).a_nonneg hs)) (h.int i)) h.summ
    (fun i t => by rw [Real.norm_eq_abs]; exact cell_abs hd hQ h i t)

theorem rad_strictMonoOn (hd : 0 < d) (hQ : 0 < Q) : StrictMonoOn (rad d Q) (Ici 0) :=
  fun _ hx _ _ hxy => Cell.rad_strict hd hQ hx hxy

theorem mem_rI_iff (hd : 0 < d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) (hb : 0 ≤ c.b) {s : ℝ}
    (hs : 0 < s) : s ∈ rI d Q c ↔ Q * s ^ d ∈ Ioc c.a c.b := by
  have hm := rad_strictMonoOn hd hQ
  have hx : (0:ℝ) ≤ Q * s ^ d := by positivity
  have e := rad_mul_pow hd hQ hs.le
  unfold rI
  rw [mem_Ioc, mem_Ioc]
  conv_lhs => rw [← e]
  rw [hm.lt_iff_lt (mem_Ici.mpr ha) (mem_Ici.mpr hx), hm.le_iff_le (mem_Ici.mpr hx) (mem_Ici.mpr hb)]

theorem b_nonneg (i : ι) : 0 ≤ (σ.cell i).b := ((σ.good i).a_nonneg.trans (σ.good i).a_lt.le)

theorem rI_disj (hd : 0 < d) (hQ : 0 < Q) :
    Pairwise fun i j => Disjoint (rI d Q (σ.cell i)) (rI d Q (σ.cell j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro s hi hj
  have hs : 0 < s := rI_sub hQ (σ.good i).a_nonneg hi
  rw [mem_rI_iff hd hQ (σ.good i).a_nonneg (σ.b_nonneg i) hs] at hi
  rw [mem_rI_iff hd hQ (σ.good j).a_nonneg (σ.b_nonneg j) hs] at hj
  exact Set.disjoint_left.mp (σ.disj hij) hi hj

theorem rI_union (hd : 0 < d) (hQ : 0 < Q) : ⋃ i, rI d Q (σ.cell i) = Ioi 0 := by
  ext s
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact rI_sub hQ (σ.good i).a_nonneg hi
  · intro hs
    have hs' : (0:ℝ) < s := hs
    obtain ⟨i, hi⟩ := σ.cover (Q * s ^ d) (by positivity)
    exact ⟨i, (mem_rI_iff hd hQ (σ.good i).a_nonneg (σ.b_nonneg i) hs').mpr hi⟩

theorem S_atoms (i : ι) {p : ℕ} (hp : p ∈ (σ.cell i).S) : p ∈ atoms (σ.cell i) :=
  (mem_atoms (σ.good i).a_nonneg (σ.b_nonneg i)).mpr ((σ.good i).mem p hp)

theorem Dr_eq {g : ℝ → ℝ} {e : ℕ → ℝ} {i : ι} {n : ℕ} (hn : n ∈ atoms (σ.cell i)) :
    σ.Dr g e n = if n ∈ (σ.cell i).S then Dcell d Q k (σ.cell i) g e n else 0 := by
  unfold Dr
  refine tsum_eq_single i fun j hji => ?_
  rw [ite_eq_right]
  intro hj
  have h1 := (mem_atoms (σ.good i).a_nonneg (σ.b_nonneg i)).mp hn
  have h2 := (σ.good j).mem n hj
  exact Set.disjoint_left.mp (σ.disj hji) (show (n:ℝ) ∈ Ioc _ _ from h2)
    (show (n:ℝ) ∈ Ioc _ _ from h1)

theorem atom_part {g : ℝ → ℝ} {e : ℕ → ℝ} (i : ι) (w : ℕ → ℝ) :
    ∑ n ∈ atoms (σ.cell i), e n * w n - ∑ p ∈ (σ.cell i).S, Dcell d Q k (σ.cell i) g e p * w p =
      ∑ n ∈ atoms (σ.cell i), (e n - σ.Dr g e n) * w n := by
  have h : ∑ p ∈ (σ.cell i).S, Dcell d Q k (σ.cell i) g e p * w p =
      ∑ n ∈ atoms (σ.cell i), σ.Dr g e n * w n := by
    calc ∑ p ∈ (σ.cell i).S, Dcell d Q k (σ.cell i) g e p * w p
        = ∑ n ∈ (σ.cell i).S,
            (if n ∈ (σ.cell i).S then Dcell d Q k (σ.cell i) g e n else 0) * w n :=
          Finset.sum_congr rfl fun p hp => by simp [hp]
      _ = ∑ n ∈ atoms (σ.cell i),
            (if n ∈ (σ.cell i).S then Dcell d Q k (σ.cell i) g e n else 0) * w n :=
          Finset.sum_subset (fun p hp => σ.S_atoms i hp) (fun n _ hn => by simp [hn])
      _ = ∑ n ∈ atoms (σ.cell i), σ.Dr g e n * w n :=
          Finset.sum_congr rfl fun n hn => by rw [σ.Dr_eq hn]
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem regroup [Countable ι] {F : ℕ → ℝ} (hF : Summable F) (h0 : F 0 = 0) :
    HasSum (fun i => ∑ n ∈ atoms (σ.cell i), F n) (∑' n, F n) := by
  classical
  obtain ⟨i₀, -⟩ := σ.cover 1 one_pos
  let idx : ℕ → ι := fun n => if h : ∃ i, (n:ℝ) ∈ Ioc (σ.cell i).a (σ.cell i).b then h.choose
    else i₀
  have key : ∀ i n, n ≠ 0 → (idx n = i ↔ n ∈ atoms (σ.cell i)) := by
    intro i n hn
    rw [mem_atoms (σ.good i).a_nonneg (σ.b_nonneg i)]
    have hex : ∃ i, (n:ℝ) ∈ Ioc (σ.cell i).a (σ.cell i).b :=
      σ.cover n (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hidx : idx n = hex.choose := dite_eq_left hex
    constructor
    · intro h
      rw [← h, hidx]
      exact hex.choose_spec
    · intro h
      rw [hidx]
      by_contra hne
      exact Set.disjoint_left.mp (σ.disj hne) hex.choose_spec h
  have h0a : ∀ i, 0 ∉ atoms (σ.cell i) := fun i h => by
    have := ((mem_atoms (σ.good i).a_nonneg (σ.b_nonneg i)).mp h).1
    simp only [Nat.cast_zero] at this
    linarith [(σ.good i).a_nonneg]
  have := hF.hasSum.tsum_fiberwise idx
  refine this.congr_fun fun i => ?_
  rw [tsum_subtype, sum_eq_tsum_indicator]
  congr 1
  funext n
  by_cases hn : n = 0
  · subst hn
    simp only [Set.indicator, Finset.mem_coe, h0a i, h0, ite_self]
  · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, key i n hn]

theorem Dr_zero {g : ℝ → ℝ} {e : ℕ → ℝ} : σ.Dr g e 0 = 0 := by
  unfold Dr
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [ite_eq_right]
  intro h
  have := ((σ.good i).mem 0 h).1
  simp only [Nat.cast_zero] at this
  linarith [(σ.good i).a_nonneg]

theorem indicator_theta {c : Cell} (hQ : 0 < Q) (ha : 0 ≤ c.a) (g : ℝ → ℝ) (z : ℝ) :
    thetaD d ((rI d Q c).indicator g) z =
      ∫ s in rI d Q c, exp (-π * z * s^2) * g s * (Ωc d * s ^ (d-1)) := by
  unfold thetaD
  have e : ∀ s, exp (-π * z * s^2) * (rI d Q c).indicator g s * (Ωc d * s ^ (d-1)) =
      (rI d Q c).indicator (fun s => exp (-π * z * s^2) * g s * (Ωc d * s ^ (d-1))) s :=
    fun s => by by_cases hs : s ∈ rI d Q c <;> simp [hs]
  simp_rw [e]
  rw [setIntegral_indicator rI_meas, inter_eq_right.mpr (rI_sub hQ ha)]

theorem T_theta [Countable ι] (hd : 1 < d) (hQ : 0 < Q) {ξ : ℝ} {N : ι → ℝ → ℝ}
    {γ g : ℝ → ℝ} {e : ℕ → ℝ} (h : σ.Dom ξ N γ g e) {y : ℝ} (hy : 0 < y)
    (hgz : IntegrableOn (fun s => exp (-π * (1/y) * s^2) * g s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (he0 : e 0 = 0)
    (hA : Summable fun n => (e n - σ.Dr g e n) * exp (-π * (1/y) * rad d Q n ^ 2)) :
    thetaD d (σ.T g e) y =
      refl d (fun z => thetaD d g z + thetaA d Q (fun n => e n - σ.Dr g e n) z) y := by
  have hd0 : 0 < d := by linarith
  set F : ι → ℝ → ℝ := fun i t =>
    exp (-π * y * t^2) * Tcell d Q k (σ.cell i) g e t * (Ωc d * t ^ (d-1))
  have hFi : ∀ i, Integrable (F i) (volume.restrict (Ioi 0)) := fun i =>
    theta_int hd (Tcell_continuous hd0 hQ (σ.good i) h.xi h.meas (h.ker i)
      (fun s hs => h.dens s (rI_sub hQ (σ.good i).a_nonneg hs)) (h.int i))
      (cell_abs hd0 hQ h i) hy
  set K := ∫ t in Ioi 0, exp (-π * y * t^2) * (Ωc d * t ^ (d-1))
  have hFn : ∀ i, ∫ t in Ioi 0, ‖F i t‖ ≤ σ.U N γ e i * K := fun i => by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((gauss_weight_integrable hd hy).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have hw := weight_nonneg (d := d) hd0 (le_of_lt (show (0:ℝ) < t from ht))
    simp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hw]
    calc exp (-π * y * t^2) * |Tcell d Q k (σ.cell i) g e t| * (Ωc d * t ^ (d-1))
        ≤ exp (-π * y * t^2) * σ.U N γ e i * (Ωc d * t ^ (d-1)) := by
          gcongr; exact cell_abs hd0 hQ h i t
      _ = σ.U N γ e i * (exp (-π * y * t^2) * (Ωc d * t ^ (d-1))) := by ring
  have hsum : Summable fun i => ∫ t in Ioi 0, ‖F i t‖ :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) hFn
      (h.summ.mul_right K)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hsum
  have e1 : ∫ t in Ioi 0, ∑' i, F i t = thetaD d (σ.T g e) y := by
    unfold thetaD Scheme.T
    congr 1
    funext t
    simp only [F]
    rw [tsum_mul_right, tsum_mul_left]
  have e2 : ∀ i, ∫ t in Ioi 0, F i t = y ^ (-(d/2)) *
      (thetaD d ((rI d Q (σ.cell i)).indicator g) (1/y) +
        ∑ n ∈ atoms (σ.cell i), (e n - σ.Dr g e n) * exp (-π * (1/y) * rad d Q n ^ 2)) := by
    intro i
    show thetaD d (Tcell d Q k (σ.cell i) g e) y = _
    rw [Tcell_theta hd hQ (σ.good i).a_nonneg h.meas (h.gint i) hy, add_sub_assoc,
      σ.atom_part i]
  have hAi : HasSum (fun i => thetaD d ((rI d Q (σ.cell i)).indicator g) (1/y))
      (thetaD d g (1/y)) := by
    have := hasSum_integral_iUnion (fun i => rI_meas) (σ.rI_disj hd0 hQ)
      (by rw [σ.rI_union hd0 hQ]; exact hgz)
    rw [σ.rI_union hd0 hQ] at this
    exact this.congr_fun fun i => indicator_theta hQ (σ.good i).a_nonneg g _
  have hBi := σ.regroup hA (by rw [he0, Dr_zero, sub_zero, zero_mul])
  have hall := (hAi.add hBi).mul_left (y ^ (-(d/2)))
  rw [← e1, h1.unique (hall.congr_fun e2)]
  rfl

end Scheme

end Selberg.Radial
