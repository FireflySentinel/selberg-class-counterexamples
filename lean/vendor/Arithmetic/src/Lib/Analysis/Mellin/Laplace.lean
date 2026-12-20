module

public import Lib.Compat
public import Lib.Analysis.Mellin.Basic
public import Lib.Complex.Holomorphic.LogDerivBound

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology

variable {f g : ℝ → ℂ} {F G K : ℂ → ℂ} {s ρ a c : ℂ} {β : ℝ}

noncomputable def laplace (f : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi 0, f u * exp (-(s * u))

def HasLaplace (f : ℝ → ℂ) (s a : ℂ) : Prop :=
  IntegrableOn (fun u => f u * exp (-(s * u))) (Ioi 0) ∧ laplace f s = a

theorem laplace_const_mul_exp (c : ℂ) (hs : ρ.re < s.re) :
    HasLaplace (fun u => c * exp (ρ * u)) s (c / (s - ρ)) := by
  have neg : (ρ - s).re < 0 := by simpa
  have integrand (u : ℝ) : c * exp (ρ * u) * exp (-(s * u)) = c * exp ((ρ - s) * u) := by
    rw [mul_assoc, ← exp_add, sub_mul, sub_eq_add_neg]
  simp only [HasLaplace, laplace, integrand]
  refine ⟨(integrableOn_exp_mul_complex_Ioi neg 0).const_mul c, ?_⟩
  simp [integral_const_mul, integral_exp_mul_complex_Ioi neg, ← inv_neg, div_eq_mul_inv]

theorem norm_laplace_le (hf : Measurable f) (le : ∀ u > 0, ‖f u‖ ≤ (g u).re)
    (hg : HasLaplace g s.re c) : HasLaplace f s (laplace f s) ∧ ‖laplace f s‖ ≤ ‖c‖ := by
  have dominated := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi fun u (pos : 0 < u) =>
    calc ‖f u * exp (-(s * u))‖ ≤ (g u).re * ‖exp (-(s * u))‖ := by grw [norm_mul, le u pos]
      _ = (g u * exp (-(s.re * u))).re := by simp [norm_exp, exp_re, exp_im]
  refine ⟨⟨hg.1.re.mono' (by fun_prop) dominated, rfl⟩, ?_⟩
  calc ‖laplace f s‖ ≤ c.re :=
        hg.2 ▸ (norm_integral_le_of_norm_le hg.1.re dominated).trans_eq (integral_re hg.1)
    _ ≤ ‖c‖ := re_le_norm _

theorem laplace_neg_mul (eq : ∀ s : ℂ, β < s.re → HasLaplace f s (F s)) (hs : β < s.re) :
    DifferentiableAt ℂ F s ∧ HasLaplace (fun u => -u * f u) s (deriv F s) := by
  obtain ⟨x, lt, lt_re⟩ := exists_between hs
  have converges {y : ℝ} (hy : β < y) :
      IntegrableOn (fun u => f u * exp (y * (-u : ℝ))) (Ioi 0) := by
    simpa using (eq y hy).1
  obtain ⟨integrable, derivative⟩ : IntegrableOn (fun u => -u * f u * exp (-(s * u))) (Ioi 0) ∧
      HasDerivAt (laplace f) (laplace (fun u => -u * f u) s) s := by
    simpa only [ofReal_neg, mul_neg] using! hasDerivAt_integral_mul_exp measurable_neg
      (converges lt) (converges (hs.trans (lt_add_one _))) ⟨lt_re, lt_add_one _⟩
  have near : F =ᶠ[𝓝 s] laplace f :=
    (continuous_re.continuousAt.eventually_const_lt hs).mono fun z hz => (eq z hz).2.symm
  exact ⟨near.differentiableAt_iff.2 derivative.differentiableAt, integrable,
    (near.deriv_eq.trans derivative.deriv).symm⟩

theorem laplace_neg_pow_mul (eq : ∀ s : ℂ, β < s.re → HasLaplace f s (F s)) (hs : β < s.re)
    (n : ℕ) : HasLaplace (fun u => (-u) ^ n * f u) s (iteratedDeriv n F s) := by
  induction n generalizing s with
  | zero => simpa using eq s hs
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', mul_assoc] using
      (laplace_neg_mul (fun z hz => ih hz) hs).2

open scoped ComplexOrder Nat in

theorem hasLaplace_of_nonneg (nonneg : ∀ u > 0, 0 ≤ f u)
    (eq : ∀ s : ℂ, β < s.re → HasLaplace f s (F s)) {a r x : ℝ} (ha : β < a)
    (hF : DifferentiableOn ℂ F (ball a r)) (hx : a - r < x) : HasLaplace f x (F x) := by
  obtain right | left := lt_or_ge a x
  · exact eq x (ha.trans right)
  let M (n : ℕ) (u : ℝ) := ((x - a) * -u) ^ n / n ! * (f u * exp (-(a * u)))
  have expand (u : ℝ) : f u * exp (-(x * u)) = ∑' n, M n u := by
    rw [tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq, ← exp_eq_exp_ℂ,
      mul_left_comm, ← exp_add]
    ring_nf
  have M_nonneg (n u) (pos : 0 < u) : 0 ≤ M n u := by
    have : 0 ≤ (x - a) * -u := by nlinarith
    refine mul_nonneg ?_ (mul_nonneg (nonneg u pos) ?_) <;> exact_mod_cast by positivity
  have moment (n) : IntegrableOn (M n) (Ioi 0) ∧
      ∫ u in Ioi 0, M n u = (x - a) ^ n / n ! * iteratedDeriv n F a := by
    obtain ⟨integrable, value⟩ := laplace_neg_pow_mul (s := a) eq ha n
    simpa only [M, mul_pow, mul_div_right_comm, mul_assoc, integral_const_mul, ← value, laplace,
      and_true] using! integrable.const_mul ((x - a) ^ n / n !)
  choose integrable value using moment
  have inside : (x : ℂ) ∈ ball (a : ℂ) r :=
    (isometry_ofReal.dist_eq ..).trans_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  have taylor : HasSum (fun n => ∫ u in Ioi 0, M n u) (F x) := by
    simpa [value, div_eq_inv_mul, mul_assoc] using hasSum_taylorSeries_on_ball hF inside
  have summable : Summable fun n => ∫ u in Ioi 0, ‖M n u‖ := by
    refine summable_ofReal.1 (taylor.summable.congr fun n => .trans ?_ integral_complex_ofReal)
    exact setIntegral_congr_fun measurableSet_Ioi fun u pos =>
      eq_coe_norm_of_nonneg (M_nonneg n u pos)
  simp only [HasLaplace, laplace, expand]
  exact ⟨integrable_tsum_of_summable_integral_norm integrable summable,
    (hasSum_integral_of_summable_integral_norm integrable summable).unique taylor⟩

structure HasTemperedLaplace (f : ℝ → ℂ) (β : ℝ) : Prop where
  converges (s : ℂ) (hs : β < s.re) : HasLaplace f s (laplace f s)
  exists_bound : ∃ A, ∀ s : ℂ, s.re ∈ Ioc β (β + 1) → ‖laplace f s‖ * (s.re - β) ^ 2 ≤ A

theorem HasTemperedLaplace.analyticOnNhd (hf : HasTemperedLaplace f β) :
    AnalyticOnNhd ℂ (laplace f) {s | β < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (laplace_neg_mul hf.converges hs).1.differentiableWithinAt) (isOpen_re_gt β)

def HasLaplaceSingularPart (f : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ J, AnalyticOnNhd ℂ J {s | 0 < s.re} ∧ ∀ s : ℂ, 1 < s.re → HasLaplace f s (F s + J s)

namespace HasLaplaceSingularPart

theorem congr :
    HasLaplaceSingularPart f F → (∀ s : ℂ, 1 < s.re → F s = G s) → HasLaplaceSingularPart f G
  | ⟨J, hJ, hf⟩, eq => ⟨J, hJ, fun s hs => eq s hs ▸ hf s hs⟩

theorem add_mul (c : ℂ) : HasLaplaceSingularPart f F → HasLaplaceSingularPart g G →
    HasLaplaceSingularPart (fun u => f u + c * g u) fun s => F s + c * G s
  | ⟨I, hI, hf⟩, ⟨J, hJ, hg⟩ => by
    refine ⟨fun s => I s + c * J s, hI.add (analyticOnNhd_const.mul hJ), fun s hs => ?_⟩
    obtain ⟨⟨f_conv, f_value⟩, g_conv, g_value⟩ := And.intro (hf s hs) (hg s hs)
    have linear : laplace (fun u => f u + c * g u) s = laplace f s + c * laplace g s := by
      simp only [laplace, _root_.add_mul, mul_assoc, integral_add f_conv (g_conv.const_mul c),
        integral_const_mul]
    refine ⟨by simpa only [_root_.add_mul, mul_assoc] using! f_conv.add (g_conv.const_mul c), ?_⟩
    rw [linear, f_value, g_value]
    ring

theorem one : HasLaplaceSingularPart 1 0 :=
  ⟨(·⁻¹), fun _ hs => analyticAt_inv (ne_zero_of_re_pos hs),
    fun s hs => by simpa using! laplace_const_mul_exp (ρ := 0) 1 (one_pos.trans hs)⟩

theorem const_mul_exp (hK : Differentiable ℂ K) :
    HasLaplaceSingularPart (fun u => K 1 * exp u) fun s => K s / (s - 1) := by
  refine ⟨-dslope K 1, fun s _ => ((hK.analyticAt s).dslope 1).neg, fun s hs => ?_⟩
  have ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  simpa [dslope_of_ne K ne, slope_def_field, sub_div] using
    laplace_const_mul_exp (ρ := 1) (K 1) hs

theorem const_mul_mul_exp (c : ℂ) (hρ : ρ.re ≤ 1) :
    HasLaplaceSingularPart (fun u => c * u * exp (ρ * u)) fun s => c / (s - ρ) ^ 2 := by
  refine ⟨0, analyticOnNhd_const, fun s hs => ?_⟩
  simpa [deriv_comp_sub_const, div_eq_mul_inv, mul_left_comm c, mul_assoc] using
    (laplace_neg_mul (fun z hz => laplace_const_mul_exp (-c) hz) (hρ.trans_lt hs)).2

open scoped ComplexOrder in

theorem hasTemperedLaplace (hg : HasLaplaceSingularPart g G) (hβ : β ∈ Ioc 0 1)
    (hG : AnalyticOnNhd ℂ G (closedBall (β + 1 : ℝ) 1)) (hf : Measurable f) {C : ℂ}
    (le : ∀ u > 0, ‖f u‖ ≤ C * u * exp (β * u) + c * g u) : HasTemperedLaplace f β := by
  let b (u : ℝ) := C * u * exp (β * u) + c * g u
  obtain ⟨J, hJ, sum⟩ : HasLaplaceSingularPart b fun s => C / (s - β) ^ 2 + c * G s :=
    (const_mul_mul_exp (ρ := β) C hβ.2).add_mul c hg
  let H (s : ℂ) := C + (c * G s + J s) * (s - β) ^ 2
  have transform (s : ℂ) (hs : 1 < s.re) : HasLaplace b s (H s / (s - β) ^ 2) := by
    convert sum s hs using 1
    field [H, ne_zero_of_re_pos (s := s - β) (by simpa using hβ.2.trans_lt hs)]
  have hH : AnalyticOnNhd ℂ H (closedBall (β + 1 : ℝ) 1) := fun z hz => by
    have right : β ≤ z.re := by
      simpa [add_comm] using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hz)
    have : AnalyticAt ℂ G z := hG z hz
    have : AnalyticAt ℂ J z := hJ z (hβ.1.trans_le right)
    fun_prop
  have off_pole (z : ℂ) (hz : z ∈ ball ((β + 1 : ℝ) : ℂ) 1) : z ≠ β := fun eq => by simp [eq] at hz
  have holomorphic : DifferentiableOn ℂ (fun z => H z / (z - β) ^ 2) (ball (β + 1 : ℝ) 1) :=
    (hH.differentiableOn.mono ball_subset_closedBall).fun_div (by fun_prop) fun z hz =>
      pow_ne_zero 2 (sub_ne_zero.2 (off_pole z hz))
  have nonneg (u) (pos : 0 < u) : 0 ≤ b u := (le u pos).trans' (by simp)
  have landau {x : ℝ} (hx : β < x) : HasLaplace b x (H x / (x - β) ^ 2) :=
    hasLaplace_of_nonneg nonneg transform (lt_add_of_pos_left 1 hβ.1) holomorphic (by simpa)
  have dominated (s : ℂ) (hs : β < s.re) :
      HasLaplace f s (laplace f s) ∧ ‖laplace f s‖ ≤ ‖H s.re / (s.re - β) ^ 2‖ :=
    norm_laplace_le hf (fun u pos => (le u pos).1) (landau hs)
  obtain ⟨A, bounded⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨fun s hs => (dominated s hs).1, A, fun s ⟨hs, near⟩ => ?_⟩
  have inside : dist (s.re : ℂ) (β + 1 : ℝ) ≤ 1 :=
    (isometry_ofReal.dist_eq ..).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)
  calc ‖laplace f s‖ * (s.re - β) ^ 2
    _ ≤ ‖H s.re / (s.re - β) ^ 2‖ * (s.re - β) ^ 2 := by grw [(dominated s hs).2]
    _ = ‖H s.re‖ := by simp [← ofReal_sub, sub_eq_zero, hs.ne']
    _ ≤ A := bounded _ inside

theorem tendsto_sub_mul_laplace (hf : HasLaplaceSingularPart f F) (hβ : β ∈ Ioc 0 1)
    (holomorphic : AnalyticOnNhd ℂ (laplace f) {s | β < s.re}) (hF : Meromorphic F) (hρ : β ≤ ρ.re)
    (residue : Tendsto (fun s => (s - ρ) * F s) (𝓝[≠] ρ) (𝓝 c)) :
    Tendsto (fun s => (s - ρ) * laplace f s) (𝓝[{s | ρ.re < s.re}] ρ) (𝓝 c) := by
  obtain ⟨J, hJ, eq⟩ := hf
  have continues {z} (hz : β < z.re) (analytic : AnalyticAt ℂ F z) : laplace f z = F z + J z :=
    holomorphic.meromorphicOn.eq_of_eqOn_one_lt_re
      (hF.meromorphicOn.add (hJ.mono fun _ => hβ.1.trans).meromorphicOn)
      (convex_halfSpace_re_gt β).isPreconnected (hβ.2.trans_lt one_lt_two) (fun s hs => (eq s hs).2)
      hz (holomorphic z hz) (analytic.add (hJ z (hβ.1.trans hz)))
  have right : 𝓝[{s | ρ.re < s.re}] ρ ≤ 𝓝[≠] ρ := nhdsWithin_mono ρ (by simp)
  have sum : Tendsto (fun s => (s - ρ) * (F s + J s)) (𝓝[≠] ρ) (𝓝 c) := by
    simpa [mul_add] using
      residue.add ((hJ ρ (hβ.1.trans_le hρ)).continuousAt.tendsto_sub_mul_zero _)
  refine (sum.mono_left right).congr' ?_
  filter_upwards [self_mem_nhdsWithin, right (hF ρ).eventually_analyticAt] with s hs analytic
  rw [continues (hρ.trans_lt hs) analytic]

end HasLaplaceSingularPart
