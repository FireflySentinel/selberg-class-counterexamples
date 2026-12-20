module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

noncomputable section
open Real Complex Filter Set Finset MeasureTheory
open scoped Classical Topology

namespace Selberg

theorem twistCharacter_sum_period {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    ∑ n ∈ range Q, χ n = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (ZMod.finEquiv Q).toEquiv (fun n : Fin Q => χ n.val) χ (by
    intro n
    cases Q with
    | zero => exact Fin.elim0 n
    | succ Q =>
      change χ ((ZMod.val (show ZMod (Q+1) from n):ℕ):ZMod (Q+1)) = χ (show ZMod (Q+1) from n)
      rw [ZMod.natCast_zmod_val])).trans (MulChar.sum_eq_zero_of_ne_one hχ)

theorem twistCharacter_sum_range_norm_le {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (x : ℕ) : ‖∑ n ∈ range x, χ n‖ ≤ Q := by
  have hmod (k n : ℕ) : χ ((k*Q+n:ℕ):ZMod Q) = χ n := by
    simp [Nat.cast_add,Nat.cast_mul]
  have hblock (k : ℕ) : ∑ n ∈ range (k*Q), χ n = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih,zero_add]
      simpa only [hmod] using twistCharacter_sum_period χ hχ
  have hsplit : x = (x/Q)*Q+x%Q := (Nat.div_add_mod' x Q).symm
  have he : (∑ n ∈ range x, χ n) = ∑ n ∈ range (x%Q), χ n := by
    calc
      _ = (∑ n ∈ range (x/Q*Q), χ n)+(∑ n ∈ range (x%Q), χ ((x/Q*Q+n:ℕ):ZMod Q)) := by
        rw [← sum_range_add,← hsplit]
      _ = _ := by simp only [hblock,zero_add,hmod]
  rw [he]
  calc
    _ ≤ ∑ n ∈ range (x%Q), ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range (x%Q), (1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one n)
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (Nat.mod_lt x (Nat.pos_of_ne_zero (NeZero.ne Q))).le

theorem twist_cpow_consecutive_sub_le (s : ℂ) (n : ℕ) (hs : 0 < s.re) :
    ‖((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)‖ ≤
      ‖s‖*((n+1:ℕ):ℝ)^(-s.re-1) := by
  let a : ℝ := (n+1:ℕ)
  let b : ℝ := (n+2:ℕ)
  let f (x : ℝ) : ℂ := (x:ℂ)^(-s)
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by unfold a b; exact_mod_cast (Nat.le_succ (n+1))
  have hs₀ : -s ≠ 0 := by
    rw [neg_ne_zero]
    exact fun he => hs.ne' (by simp [he])
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt f ((-s)*(x:ℂ)^(-s-1)) (Icc a b) x :=
    (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs₀).hasDerivWithinAt
  have hnorm (x : ℝ) (hx : x ∈ Icc a b) :
      ‖(-s)*(x:ℂ)^(-s-1)‖ ≤ ‖s‖*a^(-s.re-1) := by
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1),
      Complex.sub_re,Complex.neg_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg _)
  have hv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  rw [norm_sub_rev (f b) (f a),Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hv
  have hba : b-a = 1 := by unfold b a; push_cast; ring
  rw [hba,mul_one] at hv
  simpa only [a,b,f,Complex.ofReal_natCast] using hv

def twistDirichletAbelTerm {Q : ℕ} (χ : DirichletCharacter ℂ Q) (s : ℂ) (n : ℕ) : ℂ :=
  (∑ m ∈ range (n+2), χ m) * (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))

theorem twistDirichletAbelTerm_norm_le {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖twistDirichletAbelTerm χ s n‖ ≤ (Q:ℝ)*‖s‖*((n+1:ℕ):ℝ)^(-s.re-1) := by
  rw [twistDirichletAbelTerm,norm_mul,mul_assoc]
  exact mul_le_mul (twistCharacter_sum_range_norm_le χ hχ _) (twist_cpow_consecutive_sub_le s n hs)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem twistDirichletAbelTerm_differentiable {Q : ℕ} (χ : DirichletCharacter ℂ Q) (n : ℕ) :
    Differentiable ℂ (fun s => twistDirichletAbelTerm χ s n) := by
  unfold twistDirichletAbelTerm
  have h₁ : Differentiable ℂ (fun s : ℂ => ((n+1:ℕ):ℂ)^(-s)) :=
    differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (by omega)))
  have h₂ : Differentiable ℂ (fun s : ℂ => ((n+2:ℕ):ℂ)^(-s)) :=
    differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (by omega)))
  exact Differentiable.mul (differentiable_const _) (h₁.sub h₂)

def twistDirichletAbel {Q : ℕ} (χ : DirichletCharacter ℂ Q) (s : ℂ) : ℂ :=
  ∑' n : ℕ, twistDirichletAbelTerm χ s n

theorem twistDirichletAbel_analytic {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (twistDirichletAbel χ) {s | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let U : Set ℂ := {z | s.re/2 < z.re} ∩ {z | ‖z‖ < ‖s‖+1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by exact half_lt_self hs, by exact lt_add_of_pos_right _ zero_lt_one⟩
  have hσ : -s.re/2-1 < -1 := by
    have hs' : 0 < s.re := hs
    linarith
  have hsum : Summable (fun n : ℕ => (Q:ℝ)*(‖s‖+1)*((n+1:ℕ):ℝ)^(-s.re/2-1)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hσ)).mul_left _
  have hz (n : ℕ) (z : ℂ) (hzU : z ∈ U) :
      ‖twistDirichletAbelTerm χ z n‖ ≤ (Q:ℝ)*(‖s‖+1)*((n+1:ℕ):ℝ)^(-s.re/2-1) := by
    have hsR : 0 < s.re := hs
    have hz₁ : s.re/2 < z.re := hzU.1
    have hzn : ‖z‖ < ‖s‖+1 := hzU.2
    apply (twistDirichletAbelTerm_norm_le χ hχ (by linarith : 0 < z.re) n).trans
    refine mul_le_mul (mul_le_mul_of_nonneg_left hzn.le (Nat.cast_nonneg _))
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.succ_pos n)) (by linarith))
      (rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  exact ((Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun n => (twistDirichletAbelTerm_differentiable χ n).differentiableOn) hU hz).analyticOnNhd hU) s hsU

theorem twistCharacter_zero {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    χ 0 = 0 := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ Q =>
    cases Q with
    | zero => exact (hχ (DirichletCharacter.level_one χ)).elim
    | succ Q =>
      let : Nontrivial (ZMod (Q+1+1)) := ZMod.nontrivial_iff.mpr (by omega)
      exact χ.map_zero

theorem twistDirichletAbelTerm_partial {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (s : ℂ) (k : ℕ) :
    (∑ n ∈ range k, twistDirichletAbelTerm χ s n) =
      (∑ n ∈ range (k+1), LSeries.term (fun n : ℕ => χ n) s n) -
      (∑ n ∈ range (k+1), χ n)*((k+1:ℕ):ℂ)^(-s) := by
  induction k with
  | zero => simp [LSeries.term_zero,twistCharacter_zero χ hχ]
  | succ k ih =>
    let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) s n
    let S (n : ℕ) := ∑ j ∈ range (n+1), χ j
    have hS : S (k+1) = S k+χ ((k+1:ℕ):ZMod Q) := sum_range_succ _ _
    have hF : (∑ n ∈ range (k+1+1), f n) =
        (∑ n ∈ range (k+1), f n)+f (k+1) := sum_range_succ _ _
    have hf : f (k+1) = χ ((k+1:ℕ):ZMod Q)*((k+1:ℕ):ℂ)^(-s) := by
      unfold f
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k),Complex.cpow_neg,div_eq_mul_inv]
    rw [sum_range_succ,ih]
    change (∑ n ∈ range (k+1), f n) - S k*((k+1:ℕ):ℂ)^(-s) +
        S (k+1)*(((k+1:ℕ):ℂ)^(-s)-((k+2:ℕ):ℂ)^(-s)) =
      (∑ n ∈ range (k+1+1), f n) - S (k+1)*((k+2:ℕ):ℂ)^(-s)
    rw [hF,hf,hS]
    ring

theorem twistDirichletAbel_eq_LFunction_right {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    twistDirichletAbel χ s = χ.LFunction s := by
  have hs₀ : 0 < s.re := zero_lt_one.trans hs
  have hpow : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^(-s.re-1)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hAb : Summable (twistDirichletAbelTerm χ s) := Summable.of_norm
    ((hpow.mul_left ((Q:ℝ)*‖s‖)).of_nonneg_of_le (fun _ => norm_nonneg _) (twistDirichletAbelTerm_norm_le χ hχ hs₀))
  have hChar : LSeriesSummable (fun n : ℕ => χ n) s := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hTail : Tendsto (fun k : ℕ => (∑ n ∈ range (k+1), χ n)*((k+1:ℕ):ℂ)^(-s)) atTop (𝓝 0) := by
    have hn : Tendsto (fun k : ℕ => (Q:ℝ)*((k+1:ℕ):ℝ)^(-s.re)) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply] using
        ((tendsto_rpow_neg_atTop hs₀).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (Q:ℝ)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hn
    intro k
    rw [norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (twistCharacter_sum_range_norm_le χ hχ _) (Real.rpow_nonneg (by positivity) _)
  have hSeries : Tendsto (fun k : ℕ => ∑ n ∈ range (k+1), LSeries.term (fun n : ℕ => χ n) s n)
      atTop (𝓝 (LSeries (fun n : ℕ => χ n) s)) :=
    hChar.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [χ.LFunction_eq_LSeries hs]
  exact tendsto_nhds_unique hAb.hasSum.tendsto_sum_nat
    ((by simpa only [sub_zero] using hSeries.sub hTail :
      Tendsto (fun k : ℕ => (∑ n ∈ range (k+1), LSeries.term (fun n : ℕ => χ n) s n) -
        (∑ n ∈ range (k+1), χ n)*((k+1:ℕ):ℂ)^(-s)) atTop
        (𝓝 (LSeries (fun n : ℕ => χ n) s))).congr (fun k => (twistDirichletAbelTerm_partial χ hχ s k).symm))

theorem twistDirichletAbel_eq_LFunction {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    twistDirichletAbel χ s = χ.LFunction s := by
  have hL : AnalyticOnNhd ℂ χ.LFunction {s | 0 < s.re} :=
    (χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have he : twistDirichletAbel χ =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
    exact twistDirichletAbel_eq_LFunction_right χ hχ hz
  exact (twistDirichletAbel_analytic χ hχ).eqOn_of_preconnected_of_eventuallyEq hL
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs

theorem twistDirichletL_norm_le {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ (Q:ℝ)*‖s‖*(1+1/s.re) := by
  let f (n : ℕ) := ((n+1:ℕ):ℝ)^(-s.re-1)
  have hf : Summable f := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hpow : ∑' n : ℕ, f n ≤ 1+1/s.re := by
    have ha : AntitoneOn (fun x : ℝ => x^(-s.re-1)) (Ici (1:ℝ)) :=
      fun _ hx _ _ hxy => rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
    have hi : IntegrableOn (fun x : ℝ => x^(-s.re-1)) (Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    rw [hf.tsum_eq_zero_add]
    apply add_le_add
    · simp [f]
    · have h := AntitoneOn.tsum_comp_add_le_integral 1 (f := fun x : ℝ => x^(-s.re-1))
        (by simpa only [Nat.cast_one] using ha) (by simpa only [Nat.cast_one] using hi)
        (fun x hx => Real.rpow_nonneg (zero_le_one.trans (by exact_mod_cast (mem_Ioi.mp hx).le)) _)
      change (∑' n : ℕ, ((n+1+1:ℕ):ℝ)^(-s.re-1)) ≤ _
      refine h.trans_eq ?_
      rw [Nat.cast_one,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) zero_lt_one,
        show -s.re-1+1 = -s.re by ring,Real.one_rpow,div_neg,neg_div,neg_neg]
  have hn := (hf.mul_left ((Q:ℝ)*‖s‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (twistDirichletAbelTerm_norm_le χ hχ hs)
  rw [← twistDirichletAbel_eq_LFunction χ hχ hs,twistDirichletAbel]
  exact ((norm_tsum_le_tsum_norm hn).trans
    (Summable.tsum_le_tsum (twistDirichletAbelTerm_norm_le χ hχ hs) hn (hf.mul_left _))).trans
      ((tsum_mul_left).trans_le (mul_le_mul_of_nonneg_left hpow (by positivity)))

end Selberg
