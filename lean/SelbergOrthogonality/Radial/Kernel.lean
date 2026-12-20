module

public import SelbergDefinitions.Radial.Kernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

noncomputable section
open Real Filter Set
namespace Selberg.Radial

theorem jt_summable {k : ℝ} (hk : 0 < k) (v : ℝ) : Summable fun m => jt k m v := by
  have hl (m : ℕ) : Gamma (k+1) ≤ Gamma (k+(m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity : k+(m:ℝ)+1 ≠ 0)]
      exact ih.trans (le_mul_of_one_le_left (Gamma_pos_of_pos (by positivity)).le
        (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_pow_div_factorial |v|).div_const (Gamma (k+1)))
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [jt, norm_div,norm_pow,norm_neg,Real.norm_eq_abs,
    norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Gamma_pos_of_pos (by positivity)).le),
    ← div_div]
  apply div_le_div_of_nonneg_left (by positivity) (Gamma_pos_of_pos (by positivity))
  rw [Nat.cast_succ,← add_assoc]
  exact hl _

theorem J_eq {k : ℝ} (hk : 0 < k) (v : ℝ) :
    J k v = 1 / Gamma k + ∑' m : ℕ, jt k (m+1) v := by
  rw [J, (jt_summable hk v).tsum_eq_zero_add]
  simp [jt]

theorem J_zero {k : ℝ} (hk : 0 < k) : J k 0 = 1 / Gamma k := by
  simp [J_eq hk,jt]

theorem jt_deriv (k : ℝ) (m : ℕ) (v : ℝ) :
    HasDerivAt (jt k (m+1)) (-jt (k+1) m v) v := by
  have hd := (((hasDerivAt_id' v).neg).fun_pow (m+1)).div_const
    (((m+1).factorial:ℝ) * Gamma (k+↑(m+1:ℕ)))
  convert hd using 1
  · rfl
  rw [jt, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel,
    show k+1+(m:ℝ) = k+(m+1:ℝ) by ring]
  rw [show ((m:ℝ)+1)*(m.factorial:ℝ)*Gamma (k+(m+1:ℝ)) =
    ((m:ℝ)+1)*((m.factorial:ℝ)*Gamma (k+(m+1:ℝ))) by ring]
  simp only [Pi.neg_apply]
  rw [show ((m:ℝ)+1)*(-v)^m * (-1) = ((m:ℝ)+1)*(-(-v)^m) by ring,
    mul_div_mul_left _ _ (by positivity : (m:ℝ)+1 ≠ 0), neg_div]

theorem J_deriv {k : ℝ} (hk : 0 < k) (v : ℝ) :
    HasDerivAt (J k) (-J (k+1) v) v := by
  let R := |v|+1
  have hR : v ∈ Set.Ioo (-R) R := by
    rw [Set.mem_Ioo]; unfold R; constructor <;> linarith [le_abs_self v,neg_le_abs v]
  have hk' : 0 < k+1 := by linarith
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun m => jt k (m+1)) (g' := fun m x => -jt (k+1) m x)
    (jt_summable hk' R).norm isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun m x _ => jt_deriv k m x) (fun m x hx => by
      have he : |x| ≤ |R| := (abs_le.mpr ⟨hx.1.le,hx.2.le⟩).trans (le_abs_self _)
      rw [norm_neg,jt,jt,norm_div,norm_div,norm_pow,norm_pow,norm_neg,norm_neg,
        Real.norm_eq_abs,Real.norm_eq_abs]
      gcongr
      exact he) hR ((summable_nat_add_iff 1).mpr (jt_summable hk v)) hR
  rw [tsum_neg] at h
  exact (h.const_add (1 / Gamma k)).congr_of_eventuallyEq (Eventually.of_forall (J_eq hk))

theorem jt_recurrence {k : ℝ} (hk : 0 < k) (m : ℕ) (v : ℝ) :
    k * jt (k+1) (m+1) v - jt k (m+1) v = v * jt (k+1+1) m v := by
  simp only [jt, Nat.factorial_succ,Nat.cast_succ,Nat.cast_mul,pow_succ]
  rw [show k+1+(m+1:ℝ) = k+((m:ℝ)+1)+1 by ring,
    show k+1+1+(m:ℝ) = k+((m:ℝ)+1)+1 by ring, Gamma_add_one (by positivity)]
  have hg := Gamma_pos_of_pos (show 0 < k+((m:ℝ)+1) by positivity)
  field_simp
  ring

theorem J_recurrence {k : ℝ} (hk : 0 < k) (v : ℝ) :
    k * J (k+1) v - J k v = v * J (k+1+1) v := by
  have hk' : 0 < k+1 := by linarith
  have he : k*(1 / Gamma (k+1)) = 1 / Gamma k := by
    rw [Gamma_add_one hk.ne']
    have := Gamma_pos_of_pos hk
    field_simp
  rw [J_eq hk',J_eq hk,mul_add,he,add_sub_add_left_eq_sub]
  have h₁ := (summable_nat_add_iff 1).mpr (jt_summable hk' v)
  have h₂ := (summable_nat_add_iff 1).mpr (jt_summable hk v)
  have h₃ := jt_summable (show 0 < k+1+1 by linarith) v
  rw [← h₁.tsum_mul_left, ← (h₁.mul_left k).tsum_sub h₂, J, ← h₃.tsum_mul_left]
  exact tsum_congr fun m => jt_recurrence hk m v

def energy (k v : ℝ) := J k v ^ 2 + v * J (k+1) v ^ 2

theorem energy_deriv {k : ℝ} (hk : 0 < k) (v : ℝ) :
    HasDerivAt (energy k) ((1-2*k)*J (k+1) v ^ 2) v := by
  have h := ((J_deriv hk v).fun_pow 2).add
    ((hasDerivAt_id' v).mul ((J_deriv (show 0 < k+1 by linarith) v).fun_pow 2))
  convert h using 1
  · rfl
  · norm_num
    linarith only [congrArg (fun z => z * J (k+1) v) (J_recurrence hk v)]

theorem energy_bound {k : ℝ} (hk : 1/2 ≤ k) {v : ℝ} (hv : 0 ≤ v) :
    energy k v ≤ (1 / Gamma k)^2 := by
  have hk' : 0 < k := by linarith
  have ha : Antitone (energy k) := by
    apply antitone_of_deriv_nonpos (fun x => (energy_deriv hk' x).differentiableAt)
    intro x
    rw [(energy_deriv hk' x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  simpa [energy, J_zero hk'] using ha hv

theorem J_abs_le {k : ℝ} (hk : 1/2 ≤ k) {v : ℝ} (hv : 0 ≤ v) : |J k v| ≤ 1 / Gamma k := by
  have hg := Gamma_pos_of_pos (show 0 < k by linarith)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hv (sq_nonneg _))) (energy_bound hk hv)

def sharpEnergy (k v : ℝ) : ℝ :=
  v ^ (k - 1/2) * (J k v ^ 2 +
    ((k/2 - 1/4) * J k v - v * J (k+1) v) ^ 2 / (v - ((k-1)^2 - 1/4)/4))

theorem sharp_alg (k v y y1 y2 w D : ℝ) (hv : v ≠ 0) (hD : D ≠ 0)
    (hDv : D = v - ((k-1)^2 - 1/4)/4) (hr : k * y1 - y = v * y2) :
    (k - 1/2) * w * (y^2 + ((k/2 - 1/4) * y - v * y1)^2 / D) +
      w * v * (2 * y * (-y1) + (2 * ((k/2 - 1/4) * y - v * y1) *
        ((k/2 - 1/4) * (-y1) - (y1 + v * (-y2))) * D - ((k/2 - 1/4) * y - v * y1)^2) / D^2) =
    -(w * ((2*k-3)*(2*k-1)*((2*k-1)*y - 4*v*y1)^2 / (256*D^2))) := by
  have hy2 : y2 = (k * y1 - y) / v := by field_simp; linarith
  subst hy2
  field_simp
  rw [hDv]
  ring

theorem sharpEnergy_deriv {k v : ℝ} (hk : 0 < k) (hv : 0 < v) (hc : ((k-1)^2 - 1/4)/4 < v) :
    HasDerivAt (sharpEnergy k)
      (-(v ^ (k - 1/2 - 1) * ((2*k-3)*(2*k-1)*((2*k-1)*J k v - 4*v*J (k+1) v)^2 /
        (256*(v - ((k-1)^2 - 1/4)/4)^2)))) v := by
  have h0 := J_deriv hk v
  have h1 := J_deriv (show 0 < k+1 by linarith) v
  have hr := J_recurrence hk v
  have hp : HasDerivAt (fun x : ℝ => x ^ (k - 1/2)) ((k - 1/2) * v ^ (k - 1/2 - 1)) v :=
    hasDerivAt_rpow_const (Or.inl hv.ne')
  have hne : v - ((k-1)^2 - 1/4)/4 ≠ 0 := by linarith
  have h := hp.mul ((h0.fun_pow 2).add ((((h0.const_mul (k/2 - 1/4)).sub
    ((hasDerivAt_id' v).mul h1)).fun_pow 2).div ((hasDerivAt_id' v).sub_const
      (((k-1)^2 - 1/4)/4)) hne))
  convert h using 1
  · rfl
  have hv1 : v ^ (k - 1/2) = v ^ (k - 1/2 - 1) * v := by
    rw [← rpow_add_one hv.ne']; ring_nf
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  rw [hv1]
  linear_combination (sharp_alg k v (J k v) (J (k+1) v) (J (k+1+1) v) (v ^ (k - 1/2 - 1))
    (v - ((k-1)^2 - 1/4)/4) hv.ne' hne rfl hr).symm

theorem J_sharp {k : ℝ} (hk : 3/2 ≤ k) :
    ∃ C, 0 < C ∧ ∀ v, 0 ≤ v → |J k v| ≤ C * (1 + v) ^ (-(k/2 - 1/4)) := by
  have hk0 : 0 < k := by linarith
  set c := ((k-1)^2 - 1/4)/4 with hc
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith
  set v₀ := c + 1 with hv₀
  have hder : ∀ x, v₀ < x → HasDerivAt (sharpEnergy k)
      (-(x ^ (k - 1/2 - 1) * ((2*k-3)*(2*k-1)*((2*k-1)*J k x - 4*x*J (k+1) x)^2 /
        (256*(x - c)^2)))) x := fun x hx =>
    sharpEnergy_deriv hk0 (by linarith) (by linarith)
  have hcont : ContinuousOn (sharpEnergy k) (Ici v₀) := fun x hx =>
    (sharpEnergy_deriv hk0 (by linarith [mem_Ici.mp hx]) (by linarith [mem_Ici.mp hx])
      ).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (sharpEnergy k) (Ici v₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici v₀) hcont
    · rw [interior_Ici]
      exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hder x hx).deriv, neg_nonpos]
      have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
      have h1 : 0 ≤ 2*k-3 := by linarith
      have h2 : 0 ≤ 2*k-1 := by linarith
      positivity
  set E₀ := sharpEnergy k v₀
  set e := k/2 - 1/4 with he
  have he0 : 0 < e := by rw [he]; linarith
  have hlarge : ∀ v, v₀ ≤ v → |J k v| * v ^ e ≤ √E₀ := by
    intro v hv
    have hv0 : 0 < v := by linarith
    have hE : sharpEnergy k v ≤ E₀ := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
    have hpos : 0 ≤ ((k/2 - 1/4) * J k v - v * J (k+1) v) ^ 2 / (v - c) :=
      div_nonneg (sq_nonneg _) (by linarith)
    have hsq : (J k v * v ^ e) ^ 2 ≤ E₀ := by
      refine le_trans ?_ hE
      rw [sharpEnergy, mul_pow, ← rpow_natCast (v ^ e), ← rpow_mul hv0.le]
      rw [show e * ((2:ℕ):ℝ) = k - 1/2 by rw [he]; push_cast; ring]
      nlinarith [rpow_pos_of_pos hv0 (k - 1/2)]
    have := abs_le_sqrt hsq
    rwa [abs_mul, abs_of_pos (rpow_pos_of_pos hv0 e)] at this
  have hg := Gamma_pos_of_pos hk0
  refine ⟨1 / Gamma k * (1 + v₀) ^ e + √E₀ * 2 ^ e + 1, by positivity, fun v hv => ?_⟩
  have hw : 0 < (1 + v) ^ (-e) := rpow_pos_of_pos (by linarith) _
  rcases le_total v v₀ with h | h
  · have h1 : 1 / Gamma k ≤ 1 / Gamma k * (1 + v₀) ^ e * (1 + v) ^ (-e) := by
      rw [mul_assoc]
      apply le_mul_of_one_le_right (by positivity)
      rw [rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos (by linarith) _)]
      exact rpow_le_rpow (by linarith) (by linarith) he0.le
    have h2 : 0 ≤ (√E₀ * 2 ^ e + 1) * (1 + v) ^ (-e) := by positivity
    calc |J k v| ≤ 1 / Gamma k := J_abs_le (by linarith) hv
      _ ≤ _ := by nlinarith
  · have hv1 : 1 ≤ v := by linarith
    have hv0 : 0 < v := by linarith
    have hb := hlarge v h
    have hve : v ^ (-e) ≤ 2 ^ e * (1 + v) ^ (-e) := by
      have h1 : (1 + v) ^ e ≤ 2 ^ e * v ^ e := by
        rw [← mul_rpow (by norm_num) hv0.le]
        exact rpow_le_rpow (by linarith) (by linarith) he0.le
      have h2 : (v ^ e)⁻¹ = 2 ^ e * (2 ^ e * v ^ e)⁻¹ := by
        have := rpow_pos_of_pos hv0 e
        have := rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) e
        field_simp
      rw [rpow_neg hv0.le, rpow_neg (by linarith), h2]
      have := rpow_pos_of_pos (show (0:ℝ) < 1 + v by linarith) e
      gcongr
    have hJ : |J k v| ≤ √E₀ * v ^ (-e) := by
      rw [rpow_neg hv0.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hv0 _)]
      exact hb
    have h3 : 0 ≤ (1 / Gamma k * (1 + v₀) ^ e + 1) * (1 + v) ^ (-e) := by positivity
    calc |J k v| ≤ √E₀ * v ^ (-e) := hJ
      _ ≤ √E₀ * (2 ^ e * (1 + v) ^ (-e)) := mul_le_mul_of_nonneg_left hve (sqrt_nonneg _)
      _ ≤ _ := by nlinarith

open Polynomial in
def Pk (c : ℝ) : ℕ → ℕ → ℝ[X]
  | 0, m => if m = 0 then 1 else 0
  | l+1, m => derivative (Pk c l m) - C (2*c) * X * (if m = 0 then 0 else Pk c l (m-1))

theorem Pk_eq_zero (c : ℝ) : ∀ l m, l < m → Pk c l m = 0 := by
  intro l
  induction l with
  | zero => intro m hm; simp [Pk, Nat.pos_iff_ne_zero.mp hm]
  | succ l ih =>
    intro m hm
    rw [Pk, ih m (by omega), ite_eq_right (by omega), ih (m-1) (by omega)]
    simp

def Good (n m : ℕ) (p : Polynomial ℝ) : Prop := p = 0 ∨ p.natDegree + n ≤ 2*m

theorem Good.sub {n m : ℕ} {p q : Polynomial ℝ} (hp : Good n m p) (hq : Good n m q) :
    Good n m (p - q) := by
  rcases hp with rfl | hp
  · rcases hq with rfl | hq
    · left; simp
    · right; rw [zero_sub, Polynomial.natDegree_neg]; exact hq
  rcases hq with rfl | hq
  · right; rw [sub_zero]; exact hp
  right
  exact (Nat.add_le_add_right (Polynomial.natDegree_sub_le p q) n).trans (by omega)

theorem Good.derivative {n m : ℕ} {p : Polynomial ℝ} (hp : Good n m p) :
    Good (n+1) m (Polynomial.derivative p) := by
  rcases hp with rfl | hp
  · left; simp
  by_cases hd : p.natDegree = 0
  · left; exact Polynomial.derivative_of_natDegree_zero hd
  right
  have := Polynomial.natDegree_derivative_lt hd
  omega

theorem Good.shift {n m : ℕ} {q : Polynomial ℝ} (hq : Good n m q) (a : ℝ) :
    Good (n+1) (m+1) (Polynomial.C a * Polynomial.X * q) := by
  rcases hq with rfl | hq
  · left; simp
  right
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C a * Polynomial.X) (q := q)
  have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := (Polynomial.X : Polynomial ℝ))
  have h3 := Polynomial.natDegree_X_le (R := ℝ)
  rw [Polynomial.natDegree_C] at h2
  omega

theorem Pk_good (c : ℝ) : ∀ l m, Good l m (Pk c l m) := by
  intro l
  induction l with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm; right; simp [Pk]
    · left; simp [Pk, hm]
  | succ l ih =>
    intro m
    rw [Pk]
    apply (ih m).derivative.sub
    by_cases hm : m = 0
    · subst hm; left; simp
    · rw [ite_eq_right hm]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact (ih m').shift (2*c)

theorem iteratedDeriv_Jsq {k : ℝ} (hk : 0 < k) (c : ℝ) (l : ℕ) :
    iteratedDeriv l (fun z => J k (c * z^2)) =
      fun z => ∑ m ∈ Finset.range (l+1), (Pk c l m).eval z * J (k + m) (c * z^2) := by
  induction l with
  | zero => funext z; simp [Pk]
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hterm : ∀ m ∈ Finset.range (l+1),
        HasDerivAt (fun z => (Pk c l m).eval z * J (k + m) (c * z^2))
          ((Polynomial.derivative (Pk c l m)).eval z * J (k + m) (c * z^2) -
            2 * c * z * (Pk c l m).eval z * J (k + ((m+1 : ℕ) : ℝ)) (c * z^2)) z := by
      intro m _
      have h1 := Polynomial.hasDerivAt (Pk c l m) z
      have h2 := (J_deriv (show 0 < k + m by positivity) (c * z^2)).comp z
        ((hasDerivAt_pow 2 z).const_mul c)
      convert h1.mul h2 using 1
      · rfl
      rw [Nat.cast_succ, ← add_assoc]
      simp only [Function.comp_apply]
      ring
    have e1 : ∑ m ∈ Finset.range (l+2), (Pk c (l+1) m).eval z * J (k + m) (c * z^2) =
        ∑ m ∈ Finset.range (l+2), (Polynomial.derivative (Pk c l m)).eval z * J (k + m) (c * z^2) -
        ∑ m ∈ Finset.range (l+1), 2 * c * z * (Pk c l m).eval z *
          J (k + ((m+1 : ℕ) : ℝ)) (c * z^2) := by
      have e2 : ∑ m ∈ Finset.range (l+1), 2 * c * z * (Pk c l m).eval z *
          J (k + ((m+1 : ℕ) : ℝ)) (c * z^2) = ∑ m ∈ Finset.range (l+2),
            2 * c * z * (if m = 0 then 0 else (Pk c l (m-1)).eval z) * J (k + m) (c * z^2) := by
        rw [Finset.sum_range_succ' _ (l+1)]
        simp
      rw [e2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = 0
      · subst hm; simp [Pk]
      · simp only [Pk, hm, ite_false, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
    rw [(HasDerivAt.fun_sum (u := Finset.range (l+1))
      (A := fun m z => (Pk c l m).eval z * J (k + m) (c * z^2)) hterm).deriv, e1,
      Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_range_succ (fun m => (Polynomial.derivative (Pk c l m)).eval z *
      J (k + m) (c * z^2)) (l+1), Pk_eq_zero c l (l+1) (by omega)]
    simp

theorem poly_bound (p : Polynomial ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ z : ℝ, |p.eval z| ≤ A * (1 + |z|) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |z| ^ i ≤ (1 + |z|) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
    _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg z])
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem one_add_sq_ge {c z : ℝ} (hc : 1 ≤ c) : (1 + |z|) ^ 2 / 2 ≤ 1 + c * z ^ 2 := by
  have h1 : z ^ 2 ≤ c * z ^ 2 := le_mul_of_one_le_left (sq_nonneg z) hc
  have h2 : (1 + |z|) ^ 2 ≤ 2 * (1 + z ^ 2) := by
    nlinarith [sq_abs z, sq_nonneg (1 - |z|)]
  linarith

theorem Jsq_deriv_bound {k : ℝ} (hk : 3/2 ≤ k) {c : ℝ} (hc : 1 ≤ c) (l : ℕ) :
    ∃ C, 0 < C ∧ ∀ z, |iteratedDeriv l (fun z => J k (c * z^2)) z| ≤
      C * (1 + |z|) ^ (-(k - 1/2)) := by
  have hJ : ∀ m : ℕ, ∃ C, 0 < C ∧ ∀ v, 0 ≤ v →
      |J (k + m) v| ≤ C * (1 + v) ^ (-((k + m)/2 - 1/4)) :=
    fun m => J_sharp (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  choose CJ hCJ hJ using hJ
  have hP : ∀ m, ∃ A, 0 ≤ A ∧ ∀ z : ℝ, |(Pk c l m).eval z| ≤ A * (1 + |z|) ^ (Pk c l m).natDegree :=
    fun m => poly_bound _
  choose AP hAP hP using hP
  refine ⟨∑ m ∈ Finset.range (l+1), AP m * CJ m * 2 ^ ((k + m)/2 - 1/4) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ => by
      have := hAP m; have := hCJ m; positivity) one_pos, fun z => ?_⟩
  rw [iteratedDeriv_Jsq (by linarith) c l]
  have hz : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have hz0 : 0 < 1 + |z| := by linarith
  have hw : 0 < (1 + |z|) ^ (-(k - 1/2)) := rpow_pos_of_pos hz0 _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (by rw [one_mul]; exact hw.le))
  refine Finset.sum_le_sum fun m hm => ?_
  have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  set e := (k + m)/2 - 1/4 with he
  have he0 : 0 ≤ e := by rw [he]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rcases Pk_good c l m with h0 | hdeg
  · rw [h0, Polynomial.eval_zero, zero_mul, abs_zero]
    have := hCJ m
    have := hAP m
    positivity
  rw [abs_mul]
  have hb1 := hP m z
  have hb2 := hJ m (c * z^2) (by positivity)
  have hcz : (1 + c * z^2) ^ (-e) ≤ 2 ^ e * (1 + |z|) ^ (-(2*e)) := by
    have hq : 0 < (1 + |z|) ^ 2 / 2 := by positivity
    calc (1 + c * z^2) ^ (-e) ≤ ((1 + |z|) ^ 2 / 2) ^ (-e) :=
          rpow_le_rpow_of_nonpos hq (one_add_sq_ge hc) (by linarith)
      _ = 2 ^ e * (1 + |z|) ^ (-(2*e)) := by
        rw [div_rpow (by positivity) (by norm_num), ← rpow_natCast, ← rpow_mul hz0.le,
          rpow_neg (by norm_num), div_eq_mul_inv, inv_inv]
        push_cast
        ring_nf
  have hexp : ((Pk c l m).natDegree : ℝ) + -(2*e) ≤ -(k - 1/2) := by
    have : ((Pk c l m).natDegree : ℝ) + l ≤ 2 * m := by exact_mod_cast hdeg
    have : (m : ℝ) ≤ l := by exact_mod_cast hml
    rw [he]; linarith
  calc |(Pk c l m).eval z| * |J (k + m) (c * z^2)|
      ≤ (AP m * (1 + |z|) ^ (Pk c l m).natDegree) * (CJ m * (2 ^ e * (1 + |z|) ^ (-(2*e)))) := by
        have := hAP m
        gcongr
        exact hb2.trans (mul_le_mul_of_nonneg_left hcz (hCJ m).le)
    _ = AP m * CJ m * 2 ^ e * (1 + |z|) ^ (((Pk c l m).natDegree : ℝ) + -(2*e)) := by
        rw [rpow_add hz0, rpow_natCast]; ring
    _ ≤ AP m * CJ m * 2 ^ e * (1 + |z|) ^ (-(k - 1/2)) := by
        have := hCJ m
        have := hAP m
        gcongr

theorem jker_deriv_bound {d : ℝ} (hd : 3 ≤ d) (l : ℕ) :
    ∃ C, 0 < C ∧ ∀ z, |iteratedDeriv l (jker d) z| ≤ C * (1 + |z|) ^ (-((d-1)/2)) := by
  obtain ⟨C, hC, h⟩ := Jsq_deriv_bound (k := d/2) (c := π^2) (by linarith)
    (by nlinarith [two_le_pi]) l
  have hg := Gamma_pos_of_pos (show 0 < d/2 by linarith)
  refine ⟨Gamma (d/2) * C, by positivity, fun z => ?_⟩
  have he : jker d = fun z => Gamma (d/2) * (fun z => J (d/2) (π^2 * z^2)) z := rfl
  rw [he, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hg, mul_assoc,
    show -((d-1)/2) = -(d/2 - 1/2) by ring]
  exact mul_le_mul_of_nonneg_left (h z) hg.le

theorem J_contDiff {k : ℝ} (hk : 0 < k) (n : ℕ) : ContDiff ℝ n (J k) := by
  induction n generalizing k with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using
      continuous_iff_continuousAt.mpr fun v => (J_deriv hk v).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hd : deriv (J k) = fun v => -J (k+1) v := funext fun v => (J_deriv hk v).deriv
    refine ⟨fun v => (J_deriv hk v).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact (ih (by linarith : 0 < k+1)).neg

theorem jker_contDiff {d : ℝ} (hd : 0 < d) (n : ℕ) : ContDiff ℝ n (jker d) :=
  contDiff_const.mul ((J_contDiff (by linarith) n).comp (contDiff_const.mul (contDiff_id.pow 2)))

end Selberg.Radial
