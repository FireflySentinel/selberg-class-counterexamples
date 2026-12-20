module

public import SelbergOrthogonality.Automorphic.JPSS.Factor
public import SelbergOrthogonality.Automorphic.JPSS.WhitRat
public import SelbergOrthogonality.Automorphic.JPSS.Global

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ComplexConjugate ENNReal Pointwise

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.Arch Selberg.Automorphic.Measure Selberg.Automorphic.Reduce

variable {m : ℕ}

section cube

theorem volume_cubeO : volume (cubeO m) = 1 := by
  simp [cubeO, Real.volume_pi_Ico]

theorem lintegral_cubeR {H : GL (Fin m) ℝ → ℝ≥0∞} (hH : Measurable H)
    (hinv : ∀ u g : GL (Fin m) ℝ, UnipU u → H (u * g) = H g) :
    ∫⁻ g in cubeR m, H g ∂haarR m = (iwC (haarB m) : ℝ≥0∞) *
      ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) ∂iwMeas m := by
  rw [← lintegral_indicator measurableSet_cubeR,
    lintegral_iwasawa_exp (hH.indicator measurableSet_cubeR)]
  congr 1
  refine lintegral_congr fun p => ?_
  congr 1
  have e : ∀ u : OffIdx m → ℝ, (cubeR m).indicator H (nU u * iwPt p) =
      (cubeO m).indicator (fun _ => H (iwPt p)) u := by
    intro u
    have hmem : nU u * iwPt p ∈ cubeR m ↔ u ∈ cubeO m := by
      rw [show nU u * iwPt p = iwPsi m (p, u) from rfl]
      simp only [cubeR, cubeO, Set.mem_ofPred_eq, iwCoord_iwPsi, Set.mem_univ_pi]
    by_cases hu : u ∈ cubeO m
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, hinv _ _ (unipU_nU u)]
    · rw [Set.indicator_of_notMem (fun h => hu (hmem.mp h)), Set.indicator_of_notMem hu]
  simp_rw [e]
  rw [lintegral_indicator_const (show MeasurableSet (cubeO m) from
    MeasurableSet.univ_pi fun _ => measurableSet_Ico), volume_cubeO, mul_one]

theorem lintegral_boxA {Φ : AdelicGL m → ℝ≥0∞} (hΦ : Measurable Φ)
    (hinv : ∀ (u y : GL (Fin m) ℝ) κ, UnipU u → Φ (u * y, κ) = Φ (y, κ)) :
    ∫⁻ x in boxA m, Φ x ∂haarA m = ∫⁻ κ in (Kf m : Set (GL (Fin m) FiniteAdeles)),
      (iwC (haarB m) : ℝ≥0∞) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * Φ (iwPt p, κ) ∂iwMeas m ∂haarF m := by
  rw [boxA, haarA, ← Measure.prod_restrict, lintegral_prod_symm _ hΦ.aemeasurable]
  refine lintegral_congr fun κ => ?_
  exact lintegral_cubeR (hΦ.comp (measurable_id.prodMk measurable_const))
    fun u y hu => hinv u y κ hu

theorem lintegral_iwMeas_le {F : (Fin m → ℝ) × Ksub m → ℝ≥0∞} {G : (Fin m → ℝ) → ℝ≥0∞}
    (hFG : ∀ (w : Fin m → ℝ) (k : Ksub m), F (w, k) ≤ G w) :
    ∫⁻ p, F p ∂iwMeas m ≤ ∫⁻ w, G w := by
  calc ∫⁻ p, F p ∂iwMeas m ≤ ∫⁻ p, G p.1 ∂iwMeas m := lintegral_mono fun p => hFG p.1 p.2
    _ ≤ ∫⁻ w, ∫⁻ _k, G w ∂haarK m := lintegral_prod_le (fun p : (Fin m → ℝ) × Ksub m => G p.1)
    _ = ∫⁻ w, G w := by simp [lintegral_const, measure_univ]

end cube

section arch

def Wn (w : Fin m → ℝ) (n : ℕ) : ℝ := if h : n < m then w ⟨n, h⟩ else 0

def dW (w : Fin m → ℝ) (i : Fin m) : ℝ :=
  w i - (if h : (i : ℕ) + 1 < m then w ⟨i + 1, h⟩ else 0)

theorem Wn_fin (w : Fin m → ℝ) (j : Fin m) : Wn w j = w j := by
  simp [Wn, j.2]

theorem Wn_self (w : Fin m → ℝ) : Wn w m = 0 := by
  simp [Wn]

theorem dW_eq (w : Fin m → ℝ) (i : Fin m) : dW w i = Wn w i - Wn w (i + 1) := by
  rw [dW, Wn_fin]
  rfl

theorem abel_range (a W : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (∑ j ∈ range (i + 1), a j) * (W i - W (i + 1)) =
      ∑ j ∈ range n, a j * W j - (∑ j ∈ range n, a j) * W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => (∑ j ∈ range (i + 1), a j) * (W i - W (i + 1))), ih,
      Finset.sum_range_succ (fun j => a j * W j), Finset.sum_range_succ a]
    ring

theorem abel_fin (a : ℕ → ℝ) (w : Fin m → ℝ) :
    ∑ j : Fin m, a j * w j = ∑ i : Fin m, (∑ j ∈ range ((i : ℕ) + 1), a j) * dW w i := by
  have h1 : ∑ j : Fin m, a j * w j = ∑ j ∈ range m, a j * Wn w j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => a j * Wn w j)]
    exact Finset.sum_congr rfl fun j _ => by rw [Wn_fin]
  have h2 : ∑ i : Fin m, (∑ j ∈ range ((i : ℕ) + 1), a j) * dW w i =
      ∑ i ∈ range m, (∑ j ∈ range (i + 1), a j) * (Wn w i - Wn w (i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (∑ j ∈ range (i + 1), a j) * (Wn w i - Wn w (i + 1)))]
    exact Finset.sum_congr rfl fun i _ => by rw [dW_eq]
  rw [h1, h2, abel_range, Wn_self, mul_zero, sub_zero]

theorem abs_Wn_sub_le (w : Fin m → ℝ) {j : ℕ} : ∀ {n : ℕ}, j ≤ n →
    |Wn w j - Wn w n| ≤ ∑ i ∈ range n, |Wn w i - Wn w (i + 1)| := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain rfl : j = 0 := by omega
    simp
  | succ n ih =>
    intro hjn
    rcases Nat.eq_or_lt_of_le hjn with rfl | h
    · rw [sub_self, abs_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
    · rw [Finset.sum_range_succ]
      calc |Wn w j - Wn w (n + 1)| ≤ |Wn w j - Wn w n| + |Wn w n - Wn w (n + 1)| :=
            abs_sub_le _ _ _
        _ ≤ _ := by gcongr; exact ih (by omega)

theorem abs_le_sum_dW (w : Fin m → ℝ) (j : Fin m) : |w j| ≤ ∑ i, |dW w i| := by
  have hS : ∑ i, |dW w i| = ∑ i ∈ range m, |Wn w i - Wn w (i + 1)| := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => |Wn w i - Wn w (i + 1)|)]
    exact Finset.sum_congr rfl fun i _ => by rw [dW_eq]
  have := abs_Wn_sub_le w (j := j) j.2.le
  rw [Wn_fin, Wn_self, sub_zero] at this
  rw [hS]
  exact this

theorem sum_abs_le (w : Fin m → ℝ) : ∑ j, |w j| ≤ m * ∑ i, |dW w i| := by
  calc ∑ j, |w j| ≤ ∑ _j : Fin m, ∑ i, |dW w i| := sum_le_sum fun j _ => abs_le_sum_dW w j
    _ = m * ∑ i, |dW w i| := by simp

def acf (σ : ℝ) (m i : ℕ) : ℝ := ∑ j ∈ range (i + 1), (σ - m + 1 + 2 * (j : ℝ))

theorem exp_arg_eq (σ : ℝ) (w : Fin m → ℝ) :
    σ * ∑ j, w j - rhoB w = ∑ i : Fin m, acf σ m i * dW w i := by
  rw [rhoB_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e : ∀ j : Fin m, σ * w j - w j * ((m : ℝ) - 1 - 2 * (j : ℕ)) =
      (fun n : ℕ => σ - m + 1 + 2 * (n : ℝ)) j * w j := fun j => by
    simp only
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, abel_fin (fun n : ℕ => σ - m + 1 + 2 * (n : ℝ)) w]
  rfl

theorem acf_ge {σ : ℝ} (hσ : (m : ℝ) - 1 ≤ σ) (i : ℕ) : σ - m + 1 ≤ acf σ m i := by
  unfold acf
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ j ∈ range i, (σ - m + 1 + 2 * ((j + 1 : ℕ) : ℝ)) :=
    sum_nonneg fun j _ => add_nonneg (by linarith) (by positivity)
  simp only [Nat.cast_zero, mul_zero, add_zero] at *
  linarith

theorem acf_le {σ : ℝ} (hσ : (m : ℝ) - 1 ≤ σ) {i : ℕ} (hi : i < m) :
    acf σ m i ≤ m * (σ + m) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : i + 1 ≤ m)
  unfold acf
  calc ∑ j ∈ range (i + 1), (σ - m + 1 + 2 * (j : ℝ)) ≤ ∑ _j ∈ range (i + 1), (σ + m) := by
        refine sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ m := by
          exact_mod_cast (by have := mem_range.mp hj; omega : j + 1 ≤ m)
        linarith
    _ = ((i : ℝ) + 1) * (σ + m) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ m * (σ + m) := mul_le_mul_of_nonneg_right hi' (by linarith)

theorem one_dim_bound {c B δ : ℝ} {M : ℕ} (hlo : δ ≤ c - B) (hhi : δ ≤ M - c - B) (v : ℝ) :
    Real.exp (c * v + B * |v|) / (1 + Real.exp v) ^ M ≤ Real.exp (-(δ * |v|)) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv, div_le_iff₀ (by positivity)]
    calc Real.exp (c * v + B * v) ≤ Real.exp (-(δ * v)) * Real.exp (M * v) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hhi) hv]
      _ = Real.exp (-(δ * v)) * Real.exp v ^ M := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-(δ * v)) * (1 + Real.exp v) ^ M := by
          gcongr
          linarith
  · rw [abs_of_neg hv, div_le_iff₀ (by positivity)]
    calc Real.exp (c * v + B * -v) ≤ Real.exp (-(δ * -v)) * 1 := by
          rw [mul_one]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (le_of_lt (neg_pos.mpr hv))]
      _ ≤ Real.exp (-(δ * -v)) * (1 + Real.exp v) ^ M := by
          gcongr
          exact one_le_pow₀ (by linarith [Real.exp_pos v])

theorem exp_neg_abs_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Real.exp (-(ε * |x|)) ≤ (1 + 2 / ε ^ 2) * (1 + x ^ 2)⁻¹ := by
  set E := Real.exp (ε * |x|) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hq : 1 + ε * |x| + (ε * |x|) ^ 2 / 2 ≤ E := Real.quadratic_le_exp_of_nonneg (by positivity)
  have h2 : ε ^ 2 * x ^ 2 ≤ 2 * E := by
    rw [← sq_abs x]
    nlinarith [abs_nonneg x, mul_nonneg hε.le (abs_nonneg x)]
  have h3 : x ^ 2 ≤ 2 / ε ^ 2 * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [Real.exp_neg, ← hEdef, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ hE]
  nlinarith

end arch

section height

open Selberg.Automorphic.RS (padv)

theorem coe_expDiag {n : ℕ} (v : Fin n → ℝ) :
    ((expDiag v : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun i => Real.exp (v i) := rfl

theorem realHeight_expDiag_le {n : ℕ} (v : Fin n → ℝ) :
    realHeight (expDiag v) ≤ (2 * n + 1) * Real.exp (∑ i, |v i|) := by
  have hinv : ((expDiag v)⁻¹ : GL (Fin n) ℝ) = expDiag (-v) :=
    inv_eq_of_mul_eq_one_right (expDiag_mul_neg v)
  rw [realHeight_eq, hinv, coe_expDiag, coe_expDiag, absSum_diagonal, absSum_diagonal]
  have hE : 1 ≤ Real.exp (∑ i, |v i|) := Real.one_le_exp (sum_nonneg fun i _ => abs_nonneg _)
  have h1 : ∑ i, |Real.exp (v i)| ≤ n * Real.exp (∑ i, |v i|) := by
    calc ∑ i, |Real.exp (v i)| ≤ ∑ _i : Fin n, Real.exp (∑ i, |v i|) := sum_le_sum fun i _ => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans
            (single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i)))
      _ = n * Real.exp (∑ i, |v i|) := by simp
  have h2 : ∑ i, |Real.exp ((-v) i)| ≤ n * Real.exp (∑ i, |v i|) := by
    calc ∑ i, |Real.exp ((-v) i)| ≤ ∑ _i : Fin n, Real.exp (∑ i, |v i|) :=
          sum_le_sum fun i _ => by
            rw [abs_of_pos (Real.exp_pos _), Pi.neg_apply]
            exact Real.exp_le_exp.mpr ((neg_le_abs _).trans
              (single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i)))
      _ = n * Real.exp (∑ i, |v i|) := by simp
  linarith

theorem sum_abs_padv (k : ℕ) (w : Fin m → ℝ) :
    ∑ i : Fin (m + k), |padv (n := m + k) w i| = ∑ i, |w i| := by
  rw [Fin.sum_univ_add]
  simp [padv]

def decW (n M : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, (if (j : ℕ) = i + 1 then (1 + Real.exp (z i - z j)) ^ M else 1)

theorem decW_eq (n M : ℕ) (z : Fin n → ℝ) : decW n M z =
    ∏ i : Fin n, if h : (i : ℕ) + 1 < n then (1 + Real.exp (z i - z ⟨i + 1, h⟩)) ^ M else 1 := by
  unfold decW
  refine prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [prod_eq_single ⟨i + 1, h⟩]
    · simp
    · intro j _ hj
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e) hj
    · simp
  · refine prod_eq_one fun j _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    exact absurd (e ▸ j.2) h

theorem one_le_decW_fac {n M : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    1 ≤ (if h : (i : ℕ) + 1 < n then (1 + Real.exp (z i - z ⟨i + 1, h⟩)) ^ M else 1) := by
  split_ifs
  · exact one_le_pow₀ (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact le_rfl

theorem decW_pad_ge {k : ℕ} (hk : 0 < k) (M : ℕ) (w : Fin m → ℝ) :
    ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M ≤ decW (m + k) M (padv (n := m + k) w) := by
  rw [decW_eq, Fin.prod_univ_add]
  have hA : ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M = ∏ i : Fin m,
      (if h : ((Fin.castAdd k i : Fin (m + k)) : ℕ) + 1 < m + k then
        (1 + Real.exp (padv (n := m + k) w (Fin.castAdd k i) -
          padv (n := m + k) w ⟨(Fin.castAdd k i : ℕ) + 1, h⟩)) ^ M else 1) := by
    refine prod_congr rfl fun i _ => ?_
    have hi : ((Fin.castAdd k i : Fin (m + k)) : ℕ) + 1 < m + k := by
      rw [Fin.val_castAdd]
      omega
    simp only [hi, ↓reduceDIte]
    simp [padv, dW]
  rw [hA]
  refine le_mul_of_one_le_right (prod_nonneg fun i _ => zero_le_one.trans
    (one_le_decW_fac _ _)) ?_
  calc (1 : ℝ) = ∏ _j : Fin k, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => one_le_decW_fac _ _

theorem decW_pos (n M : ℕ) (z : Fin n → ℝ) : 0 < decW n M z := by
  rw [decW_eq]
  exact prod_pos fun i _ => zero_lt_one.trans_le (one_le_decW_fac _ _)

theorem J_pt {k : ℕ} (hk : 0 < k) (A B : ℕ) {σ : ℝ} (hσ : ((A : ℝ) + B) * m + m ≤ σ) {M : ℕ}
    (hM : (m : ℝ) * (σ + m) + ((A : ℝ) + B) * m + 1 ≤ M) : ∃ K : ℝ, ∀ w : Fin m → ℝ,
    Real.exp (σ * ∑ j, w j - rhoB w) *
      (realHeight (expDiag (padv (n := m + k) w)) ^ A * realHeight (expDiag w) ^ B) /
        decW (m + k) M (padv (n := m + k) w) ≤ K * ∏ j, (1 + w j ^ 2)⁻¹ := by
  have hB0 : 0 ≤ ((A : ℝ) + B) * m := by positivity
  have hε0 : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  have hC0 : 0 ≤ (2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B := by positivity
  refine ⟨(2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
    (1 + 2 / ((m : ℝ) + 1)⁻¹ ^ 2) ^ m, fun w => ?_⟩
  have hS : ∑ j, |w j| ≤ m * ∑ i, |dW w i| := sum_abs_le w
  have hS0 : 0 ≤ ∑ i, |dW w i| := sum_nonneg fun i _ => abs_nonneg _
  have hP0 : 0 < ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M :=
    prod_pos fun i _ => pow_pos (by positivity) _
  have hR1 := one_le_realHeight (expDiag (padv (n := m + k) w))
  have hR2 := one_le_realHeight (expDiag w)
  have hH : realHeight (expDiag (padv (n := m + k) w)) ^ A * realHeight (expDiag w) ^ B ≤
      (2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
        Real.exp (((A : ℝ) + B) * m * ∑ i, |dW w i|) := by
    have h1 : realHeight (expDiag (padv (n := m + k) w)) ≤
        (2 * ((m + k : ℕ) : ℝ) + 1) * Real.exp (∑ j, |w j|) := by
      have := realHeight_expDiag_le (padv (n := m + k) w)
      rwa [sum_abs_padv] at this
    have h2 := realHeight_expDiag_le w
    calc _ ≤ ((2 * ((m + k : ℕ) : ℝ) + 1) * Real.exp (∑ j, |w j|)) ^ A *
          ((2 * (m : ℝ) + 1) * Real.exp (∑ j, |w j|)) ^ B :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1 A) (pow_le_pow_left₀ (by linarith) h2 B)
            (pow_nonneg (by linarith) B) (pow_nonneg (by positivity) A)
      _ = (2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
          Real.exp (((A : ℝ) + B) * ∑ j, |w j|) := by
          rw [mul_pow, mul_pow, add_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hS (by positivity)
  have hfac : ∀ i : Fin m, Real.exp (acf σ m i * dW w i + ((A : ℝ) + B) * m * |dW w i|) /
      (1 + Real.exp (dW w i)) ^ M ≤ Real.exp (-(1 * |dW w i|)) := by
    intro i
    have hge := acf_ge (m := m) (σ := σ) (by linarith) i
    have hle := acf_le (m := m) (σ := σ) (by linarith) i.2
    exact one_dim_bound (by linarith) (by linarith) (dW w i)
  have hmain : Real.exp (σ * ∑ j, w j - rhoB w) *
      ((2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
        Real.exp (((A : ℝ) + B) * m * ∑ i, |dW w i|)) /
      ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M ≤
      (2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B * Real.exp (-∑ i, |dW w i|) := by
    have e2 : Real.exp (σ * ∑ j, w j - rhoB w) *
        ((2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
          Real.exp (((A : ℝ) + B) * m * ∑ i, |dW w i|)) /
        ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M =
        (2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
          (Real.exp (∑ i : Fin m, (acf σ m i * dW w i + ((A : ℝ) + B) * m * |dW w i|)) /
            ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M) := by
      rw [sum_add_distrib, ← mul_sum, Real.exp_add, exp_arg_eq]
      ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [Real.exp_sum, ← prod_div_distrib]
    calc ∏ i : Fin m, Real.exp (acf σ m i * dW w i + ((A : ℝ) + B) * m * |dW w i|) /
          (1 + Real.exp (dW w i)) ^ M ≤ ∏ i : Fin m, Real.exp (-(1 * |dW w i|)) :=
          prod_le_prod₀ (fun i _ => by positivity) fun i _ => hfac i
      _ = Real.exp (-∑ i, |dW w i|) := by
          rw [← Real.exp_sum, ← sum_neg_distrib]
          simp
  have hexp : Real.exp (-∑ i, |dW w i|) ≤
      (1 + 2 / ((m : ℝ) + 1)⁻¹ ^ 2) ^ m * ∏ j, (1 + w j ^ 2)⁻¹ := by
    have h1 : ((m : ℝ) + 1)⁻¹ * ∑ j, |w j| ≤ ∑ i, |dW w i| := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    calc Real.exp (-∑ i, |dW w i|) ≤ Real.exp (-(((m : ℝ) + 1)⁻¹ * ∑ j, |w j|)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ j, Real.exp (-(((m : ℝ) + 1)⁻¹ * |w j|)) := by
          rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ j, ((1 + 2 / ((m : ℝ) + 1)⁻¹ ^ 2) * (1 + w j ^ 2)⁻¹) :=
          prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => exp_neg_abs_le hε0 (w j)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hdec := decW_pad_ge hk M w
  calc _ ≤ Real.exp (σ * ∑ j, w j - rhoB w) *
        ((2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
          Real.exp (((A : ℝ) + B) * m * ∑ i, |dW w i|)) /
        decW (m + k) M (padv (n := m + k) w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
          (decW_pos _ _ _).le
    _ ≤ Real.exp (σ * ∑ j, w j - rhoB w) *
        ((2 * ((m + k : ℕ) : ℝ) + 1) ^ A * (2 * (m : ℝ) + 1) ^ B *
          Real.exp (((A : ℝ) + B) * m * ∑ i, |dW w i|)) /
        ∏ i : Fin m, (1 + Real.exp (dW w i)) ^ M :=
        div_le_div_of_nonneg_left (by positivity) hP0 hdec
    _ ≤ _ := hmain
    _ ≤ _ := by
        rw [mul_assoc _ ((1 + 2 / ((m : ℝ) + 1)⁻¹ ^ 2) ^ m)]
        exact mul_le_mul_of_nonneg_left hexp hC0

theorem lintegral_J_lt_top {k : ℕ} (hk : 0 < k) (A B : ℕ) {σ : ℝ}
    (hσ : ((A : ℝ) + B) * m + m ≤ σ) {M : ℕ} (hM : (m : ℝ) * (σ + m) + ((A : ℝ) + B) * m + 1 ≤ M) :
    ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (Real.exp (σ * ∑ j, w j - rhoB w) *
      (realHeight (expDiag (padv (n := m + k) w)) ^ A * realHeight (expDiag w) ^ B) /
        decW (m + k) M (padv (n := m + k) w)) < ∞ := by
  obtain ⟨K, hK⟩ := J_pt hk A B hσ hM
  have hI : Integrable (fun w : Fin m → ℝ => K * ∏ j, (1 + w j ^ 2)⁻¹) := by
    refine Integrable.const_mul ?_ K
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
  calc _ ≤ ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (K * ∏ j, (1 + w j ^ 2)⁻¹) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hK w)
    _ < ∞ := hI.lintegral_lt_top

end height

section pad

open Selberg.Automorphic.RS (padv whit WhitOK)
open Selberg.Automorphic.Cusp (Fn IsCuspForm)
open scoped Matrix

variable {k : ℕ}

theorem blk_expDiag (w : Fin m → ℝ) : blk ℝ m k (expDiag w) = expDiag (padv (n := m + k) w) := by
  refine Units.ext ?_
  rw [coe_blk, coe_expDiag, coe_expDiag]
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [blkM_cc, Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp [padv]
  · rw [blkM_cn, Matrix.diagonal_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [blkM_nc, Matrix.diagonal_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [blkM_nn, Matrix.one_apply, Matrix.diagonal_apply]
    simp [padv]

theorem blkM_transpose {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R) :
    (blkM R m k A)ᵀ = blkM R m k Aᵀ := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Matrix.transpose_apply, blkM_cc, blkM_cc, Matrix.transpose_apply]
  · rw [Matrix.transpose_apply, blkM_nc, blkM_cn]
  · rw [Matrix.transpose_apply, blkM_cn, blkM_nc]
  · rw [Matrix.transpose_apply, blkM_nn, blkM_nn, ← Matrix.transpose_apply (1 : Matrix (Fin k) (Fin k) R),
      Matrix.transpose_one]

theorem blk_mem_Ksub {g : GL (Fin m) ℝ} (hg : g ∈ Ksub m) : blk ℝ m k g ∈ Ksub (m + k) := by
  have hg' : ((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)ᵀ * g = 1 := hg
  change ((blk ℝ m k g : GL (Fin (m + k)) ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)ᵀ *
    (blk ℝ m k g : GL (Fin (m + k)) ℝ) = 1
  rw [coe_blk, blkM_transpose, ← map_mul, hg', map_one]

theorem abs_det_Ksub {g : GL (Fin m) ℝ} (hg : g ∈ Ksub m) :
    |((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det| = 1 := by
  have hg' : ((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)ᵀ * g = 1 := hg
  have h := congrArg Matrix.det hg'
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> simp [h1]

def padT (k : ℕ) (t : PosQ m) : PosQ (m + k) :=
  ⟨fun i => if h : (i : ℕ) < m then t.1 ⟨i, h⟩ else 1, fun i => by
    by_cases h : (i : ℕ) < m
    · simp only [h, ↓reduceDIte]
      exact t.2 _
    · simp only [h, ↓reduceDIte]
      exact one_pos⟩

theorem blk_dP (t : PosQ m) : blk ℚ m k (dP t) = dP (padT k t) := by
  refine Units.ext ?_
  rw [coe_blk, coe_dP, coe_dP]
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [blkM_cc, Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp [padT]
  · rw [blkM_cn, Matrix.diagonal_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [blkM_nc, Matrix.diagonal_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [blkM_nn, Matrix.one_apply, Matrix.diagonal_apply]
    simp [padT]

theorem blk_ratGL_dP (t : PosQ m) :
    blk FiniteAdeles m k (ratGL m (dP t)) = ratGL (m + k) (dP (padT k t)) := by
  rw [← blk_dP]
  refine Units.ext ?_
  rw [coe_blk]
  change blkM FiniteAdeles m k ((dP t : Matrix (Fin m) (Fin m) ℚ).map (algebraMap ℚ FiniteAdeles)) =
    (blkM ℚ m k (dP t : Matrix (Fin m) (Fin m) ℚ)).map (algebraMap ℚ FiniteAdeles)
  rw [blkM_map]

theorem htQ_padT (t : PosQ m) : htQ (padT k t) = htQ t := by
  unfold htQ
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp [padT]

theorem iota_dP_smul (t : PosQ m) (w : Fin m → ℝ) (g : GL (Fin m) ℝ) (κ : GL (Fin m) FiniteAdeles) :
    iota m k (dP t • ((expDiag w * g, κ) : AdelicGL m)) =
      (expDiag (padv (n := m + k) (logT t + w)) * blk ℝ m k g,
        ratGL (m + k) (dP (padT k t)) * blk FiniteAdeles m k κ) := by
  rw [dP_smul, ← mul_assoc, expDiag_add]
  change (blk ℝ m k (expDiag (logT t + w) * g), blk FiniteAdeles m k (ratGL m (dP t) * κ)) = _
  rw [map_mul, map_mul, blk_expDiag, blk_ratGL_dP]

theorem whit_iota_bound_of {φ : Fn (m + k)} (hφ : WordOK φ) : ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : PosQ m) (w : Fin m → ℝ) (g : GL (Fin m) ℝ), g ∈ Ksub m → ∀ κ ∈ Kf m,
        ‖whit φ (iota m k (dP t • ((expDiag w * g, κ) : AdelicGL m)))‖ ≤
          C * (htQ t : ℝ) ^ N * realHeight (expDiag (padv (n := m + k) (logT t + w))) ^ N /
            decW (m + k) M (padv (n := m + k) (logT t + w)) := by
  obtain ⟨N, hN⟩ := whit_decay_dP_of hφ
  refine ⟨N, fun M => ?_⟩
  obtain ⟨C, hC⟩ := hN M
  refine ⟨max C 0, le_max_right _ _, fun t w g hg κ hκ => ?_⟩
  rw [iota_dP_smul, le_div_iff₀ (decW_pos _ _ _), ← htQ_padT (k := k) t]
  refine (hC (padT k t) _ _ (blk_mem_Ksub hg) _ (blk_mem_Kf hκ)).trans ?_
  have h1 := one_le_realHeight (expDiag (padv (n := m + k) (logT t + w)))
  have h2 : (0 : ℝ) ≤ (htQ (padT k t) : ℝ) ^ N := by positivity
  have h3 : (0 : ℝ) ≤ realHeight (expDiag (padv (n := m + k) (logT t + w))) ^ N :=
    pow_nonneg (by linarith) N
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h2) h3

end pad

section tsum

def nxt (t : PosQ m) (i : Fin m) : ℚ := if h : (i : ℕ) + 1 < m then t.1 ⟨i + 1, h⟩ else 1

theorem nxt_pos (t : PosQ m) (i : Fin m) : 0 < nxt t i := by
  unfold nxt
  split_ifs
  · exact t.2 _
  · exact one_pos

def SuppL (L : ℕ) (t : PosQ m) : Prop :=
  ∀ i : Fin m, ∃ z : ℕ, 0 < z ∧ (L : ℚ) * (t.1 i / nxt t i) = z

theorem fin_down {P : Fin m → Prop}
    (h : ∀ i : Fin m, (∀ hi : (i : ℕ) + 1 < m, P ⟨i + 1, hi⟩) → P i) (i : Fin m) : P i := by
  have H : ∀ d : ℕ, ∀ j : Fin m, (j : ℕ) + d + 1 = m → P j := by
    intro d
    induction d with
    | zero => exact fun j hj => h j fun hj' => absurd hj' (by omega)
    | succ d ih =>
      exact fun j hj => h j fun hj' => ih _ (by show (j : ℕ) + 1 + d + 1 = m; omega)
  exact H (m - i - 1) i (by have := i.2; omega)

theorem supp_int {L : ℕ} {t : PosQ m} (ht : SuppL L t) (i : Fin m) :
    ∃ a : ℕ, (L : ℚ) ^ (m - (i : ℕ)) * t.1 i = a := by
  refine fin_down (P := fun i => ∃ a : ℕ, (L : ℚ) ^ (m - (i : ℕ)) * t.1 i = a)
    (fun i ih => ?_) i
  obtain ⟨z, -, hz⟩ := ht i
  by_cases hi : (i : ℕ) + 1 < m
  · obtain ⟨a, ha⟩ := ih hi
    dsimp only at ha
    have hn : nxt t i = t.1 ⟨i + 1, hi⟩ := by simp [nxt, hi]
    rw [hn] at hz
    have h0 : t.1 ⟨i + 1, hi⟩ ≠ 0 := (t.2 _).ne'
    have e2 : (L : ℚ) * t.1 i = z * t.1 ⟨i + 1, hi⟩ := by
      rw [← hz]
      field_simp
    have e : m - (i : ℕ) = (m - ((i : ℕ) + 1)) + 1 := by omega
    refine ⟨z * a, ?_⟩
    rw [e, pow_succ, mul_assoc, e2, Nat.cast_mul, ← ha]
    ring
  · have hn : nxt t i = 1 := by simp [nxt, hi]
    rw [hn, div_one] at hz
    have e : m - (i : ℕ) = 1 := by have := i.2; omega
    exact ⟨z, by rw [e, pow_one, hz]⟩

theorem supp_inj {t t' : PosQ m} (h : ∀ i, t.1 i / nxt t i = t'.1 i / nxt t' i) : t = t' := by
  have H : ∀ i, t.1 i = t'.1 i := fun i => by
    refine fin_down (P := fun i => t.1 i = t'.1 i) (fun i ih => ?_) i
    have hi := h i
    by_cases hc : (i : ℕ) + 1 < m
    · have ih' : t.1 ⟨i + 1, hc⟩ = t'.1 ⟨i + 1, hc⟩ := ih hc
      have e1 : nxt t i = t.1 ⟨i + 1, hc⟩ := by simp [nxt, hc]
      have e2 : nxt t' i = t'.1 ⟨i + 1, hc⟩ := by simp [nxt, hc]
      rw [e1, e2, ih'] at hi
      exact (div_left_inj' (t'.2 _).ne').mp hi
    · have e1 : nxt t i = 1 := by simp [nxt, hc]
      have e2 : nxt t' i = 1 := by simp [nxt, hc]
      rwa [e1, e2, div_one, div_one] at hi
  exact Subtype.ext (funext H)

theorem htQ_le_of_int {D : ℕ} (hD : 0 < D) {t : PosQ m}
    (ht : ∀ i, ∃ a : ℕ, (D : ℚ) * t.1 i = a) :
    (htQ t : ℝ) ≤ ((D : ℝ) ^ 2) ^ m * ∏ i, (t.1 i : ℝ) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hden : ∀ i, (t.1 i).den ≤ D := by
    intro i
    obtain ⟨a, ha⟩ := ht i
    have hq : t.1 i = Rat.divInt (a : ℤ) (D : ℤ) := by
      rw [Rat.divInt_eq_div]
      push_cast
      rw [← ha]
      field_simp
    have h := Rat.den_dvd (a : ℤ) (D : ℤ)
    rw [← hq] at h
    exact Nat.le_of_dvd hD (by exact_mod_cast h)
  have hnum : ∀ i, (((t.1 i).num.natAbs : ℕ) : ℝ) ≤ (t.1 i : ℝ) * D := by
    intro i
    have h3 : (((t.1 i).num.natAbs : ℕ) : ℚ) = t.1 i * (t.1 i).den := by
      rw [natAbs_num_cast, Rat.mul_den_eq_num]
    have e : (((t.1 i).num.natAbs : ℕ) : ℝ) = (t.1 i : ℝ) * (t.1 i).den := by
      rw [show (((t.1 i).num.natAbs : ℕ) : ℝ) = ((((t.1 i).num.natAbs : ℕ) : ℚ) : ℝ) from
        (Rat.cast_natCast _).symm, h3]
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hden i) (by exact_mod_cast (t.2 i).le)
  unfold htQ
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  calc (∏ i, (((t.1 i).num.natAbs : ℕ) : ℝ)) * ∏ i, (((t.1 i).den : ℕ) : ℝ)
      ≤ (∏ i, ((t.1 i : ℝ) * D)) * ∏ _i : Fin m, (D : ℝ) := by
        refine mul_le_mul (prod_le_prod₀ (fun i _ => by positivity) fun i _ => hnum i)
          (prod_le_prod₀ (fun i _ => by positivity) fun i _ => by exact_mod_cast hden i)
          (by positivity) (prod_nonneg fun i _ => mul_nonneg (by exact_mod_cast (t.2 i).le)
            (by positivity))
    _ = _ := by
        simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        ring

theorem supp_bound {L : ℕ} (hL : 0 < L) (N : ℕ) {σ : ℝ} (hσ : (N : ℝ) + m + 1 ≤ σ) {t : PosQ m}
    (ht : SuppL L t) {r : Fin m → ℕ} (hr : ∀ i, 0 < r i ∧ (L : ℚ) * (t.1 i / nxt t i) = r i) :
    (htQ t : ℝ) ^ N * Real.exp (-(σ * ∑ i, logT t i) + rhoB (logT t)) ≤
      (((L : ℝ) ^ m) ^ 2) ^ (m * N) * Real.exp ((m : ℝ) * (m * (σ - N + m)) * Real.log L) *
        ∏ i, ((r i : ℝ) ^ 2)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hint : ∀ i, ∃ a : ℕ, ((L ^ m : ℕ) : ℚ) * t.1 i = a := by
    intro i
    obtain ⟨a, ha⟩ := supp_int ht i
    refine ⟨L ^ (i : ℕ) * a, ?_⟩
    have e : (L : ℚ) ^ m = (L : ℚ) ^ (i : ℕ) * (L : ℚ) ^ (m - (i : ℕ)) := by
      rw [← pow_add]
      congr 1
      have := i.2
      omega
    push_cast
    rw [e, mul_assoc, ha]
  have hH := htQ_le_of_int (pow_pos hL m) hint
  have hprod : ∏ i, (t.1 i : ℝ) = Real.exp (∑ i, logT t i) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (by exact_mod_cast t.2 i)).symm
  rw [hprod] at hH
  push_cast at hH
  have hH' : (htQ t : ℝ) ^ N ≤ (((L : ℝ) ^ m) ^ 2) ^ (m * N) * Real.exp (N * ∑ i, logT t i) := by
    calc (htQ t : ℝ) ^ N ≤ ((((L : ℝ) ^ m) ^ 2) ^ m * Real.exp (∑ i, logT t i)) ^ N :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hH N
      _ = _ := by rw [mul_pow, ← pow_mul, Real.exp_nat_mul]
  have hdW : ∀ i, dW (logT t) i = Real.log (r i) - Real.log L := by
    intro i
    have hri := (hr i).2
    have hR : (L : ℝ) * ((t.1 i : ℝ) / (nxt t i : ℝ)) = r i := by exact_mod_cast hri
    have hnx : Real.log (nxt t i : ℝ) =
        if h : (i : ℕ) + 1 < m then logT t ⟨i + 1, h⟩ else 0 := by
      unfold nxt
      split_ifs with h
      · rfl
      · simp
    have ht0 : (0 : ℝ) < t.1 i := by exact_mod_cast t.2 i
    have hn0 : (0 : ℝ) < nxt t i := by exact_mod_cast nxt_pos t i
    rw [dW, ← hnx, ← hR, Real.log_mul hL0.ne' (div_pos ht0 hn0).ne', Real.log_div ht0.ne' hn0.ne',
      logT]
    ring
  have hexp : N * ∑ i, logT t i + (-(σ * ∑ i, logT t i) + rhoB (logT t)) =
      ∑ i : Fin m, acf (σ - N) m i * (Real.log L - Real.log (r i)) := by
    have h1 := exp_arg_eq (σ - N) (logT t)
    simp only [hdW] at h1
    have e2 : ∑ i : Fin m, acf (σ - N) m i * (Real.log L - Real.log (r i)) =
        -∑ i : Fin m, acf (σ - N) m i * (Real.log (r i) - Real.log L) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e2, ← h1]
    ring
  have hterm : ∀ i : Fin m, acf (σ - N) m i * (Real.log L - Real.log (r i)) ≤
      m * (σ - N + m) * Real.log L + -(2 * Real.log (r i)) := by
    intro i
    have hge := acf_ge (m := m) (σ := σ - N) (by linarith) i
    have hle := acf_le (m := m) (σ := σ - N) (by linarith) i.2
    have hr1 : 0 ≤ Real.log (r i) := Real.log_nonneg (by exact_mod_cast (hr i).1)
    nlinarith [mul_le_mul_of_nonneg_right hle hL1,
      mul_le_mul_of_nonneg_right (show 2 ≤ acf (σ - N) m i by linarith) hr1]
  have e3 : ∀ i, Real.exp (-(2 * Real.log (r i))) = ((r i : ℝ) ^ 2)⁻¹ := by
    intro i
    have hr0 : (0 : ℝ) < r i := by exact_mod_cast (hr i).1
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hr0, sq]
  calc (htQ t : ℝ) ^ N * Real.exp (-(σ * ∑ i, logT t i) + rhoB (logT t))
      ≤ (((L : ℝ) ^ m) ^ 2) ^ (m * N) * Real.exp (N * ∑ i, logT t i) *
          Real.exp (-(σ * ∑ i, logT t i) + rhoB (logT t)) :=
        mul_le_mul_of_nonneg_right hH' (Real.exp_pos _).le
    _ = (((L : ℝ) ^ m) ^ 2) ^ (m * N) *
          Real.exp (∑ i : Fin m, acf (σ - N) m i * (Real.log L - Real.log (r i))) := by
        rw [mul_assoc, ← Real.exp_add, hexp]
    _ ≤ (((L : ℝ) ^ m) ^ 2) ^ (m * N) *
          Real.exp (∑ i : Fin m, (m * (σ - N + m) * Real.log L + -(2 * Real.log (r i)))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_le_sum fun i _ => hterm i))
          (by positivity)
    _ = _ := by
        have e1 : (m : ℝ) * (m * (σ - N + m) * Real.log L) = (m : ℝ) * (m * (σ - N + m)) * Real.log L := by
          ring
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add,
          Real.exp_sum, e1, ← mul_assoc]
        simp only [e3]

theorem tsum_pi_prod (g : ℕ → ℝ≥0∞) : ∀ n : ℕ, ∑' z : Fin n → ℕ, ∏ i, g (z i) = (∑' a, g a) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq, ENNReal.tsum_prod', pow_succ',
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    have e : ∀ b : Fin n → ℕ, ∏ i, g ((Fin.consEquiv fun _ : Fin (n + 1) => ℕ) (a, b) i) =
        g a * ∏ i, g (b i) := fun b => by
      rw [Fin.prod_univ_succ]
      rfl
    simp only [e]
    rw [ENNReal.tsum_mul_left, tsum_pi_prod g n]

theorem tsum_inv_sq_lt_top (n : ℕ) :
    ∑' z : Fin n → ℕ, ∏ i, ENNReal.ofReal (((z i : ℝ) ^ 2)⁻¹) < ∞ := by
  rw [tsum_pi_prod (fun a : ℕ => ENNReal.ofReal (((a : ℝ) ^ 2)⁻¹))]
  refine ENNReal.pow_lt_top ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (Real.summable_nat_pow_inv.mpr one_lt_two)]
  exact ENNReal.ofReal_lt_top

theorem tsum_supp_lt_top {L : ℕ} (hL : 0 < L) (N : ℕ) {σ : ℝ} (hσ : (N : ℝ) + m + 1 ≤ σ) :
    ∑' t : {t : PosQ m // SuppL L t}, ENNReal.ofReal ((htQ t.1 : ℝ) ^ N *
      Real.exp (-(σ * ∑ i, logT t.1 i) + rhoB (logT t.1))) < ∞ := by
  choose r hr using fun (t : {t : PosQ m // SuppL L t}) (i : Fin m) => t.2 i
  have hinj : Function.Injective r := by
    intro t t' h
    refine Subtype.ext (supp_inj fun i => ?_)
    have h1 := (hr t i).2
    have h2 := (hr t' i).2
    rw [h, ← h2] at h1
    exact mul_left_cancel₀ (by exact_mod_cast hL.ne') h1
  calc _ ≤ ∑' t : {t : PosQ m // SuppL L t},
        ENNReal.ofReal ((((L : ℝ) ^ m) ^ 2) ^ (m * N) *
          Real.exp ((m : ℝ) * (m * (σ - N + m)) * Real.log L)) *
          ∏ i, ENNReal.ofReal (((r t i : ℝ) ^ 2)⁻¹) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (supp_bound hL N hσ t.2 fun i => hr t i)
    _ = ENNReal.ofReal ((((L : ℝ) ^ m) ^ 2) ^ (m * N) *
          Real.exp ((m : ℝ) * (m * (σ - N + m)) * Real.log L)) *
          ∑' t : {t : PosQ m // SuppL L t}, ∏ i, ENNReal.ofReal (((r t i : ℝ) ^ 2)⁻¹) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((((L : ℝ) ^ m) ^ 2) ^ (m * N) *
          Real.exp ((m : ℝ) * (m * (σ - N + m)) * Real.log L)) *
          ∑' z : Fin m → ℕ, ∏ i, ENNReal.ofReal (((z i : ℝ) ^ 2)⁻¹) := by
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun z => ∏ i, ENNReal.ofReal (((z i : ℝ) ^ 2)⁻¹))
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_inv_sq_lt_top m)

end tsum

section assemble

open Selberg.Automorphic.RS (padv whit WhitOK measurable_whit)
open Selberg.Automorphic.Cusp (Fn IsCuspForm)

variable {k : ℕ}

theorem jF_unip_norm {W : AdelicGL (m + k) → ℂ} {W' : AdelicGL m → ℂ} {s : ℂ}
    (hRn : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      ‖W (iota m k (u * y, g))‖ * ‖W' (u * y, g)‖ = ‖W (iota m k (y, g))‖ * ‖W' (y, g)‖)
    (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles) (hu : UnipU u) :
    ‖jF m k W W' s (u * y, g)‖ = ‖jF m k W W' s (y, g)‖ := by
  have hN : adNorm ((u * y, g) : AdelicGL m) = adNorm ((y, g) : AdelicGL m) := by
    simp only [adNorm, Units.val_mul, Matrix.det_mul, det_eq_one_of_unipU hu, one_mul]
  simp only [jF, norm_mul, Complex.norm_conj]
  rw [hRn u y g hu, hN]

theorem norm_jF_dP (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ) (t : PosQ m)
    (w : Fin m → ℝ) {g : GL (Fin m) ℝ} (hg : g ∈ Ksub m) {κ : GL (Fin m) FiniteAdeles}
    (hκ : κ ∈ Kf m) :
    ‖jF m k W W' s (dP t • ((expDiag w * g, κ) : AdelicGL m))‖ =
      ‖W (iota m k (dP t • ((expDiag w * g, κ) : AdelicGL m)))‖ *
        ‖W' (dP t • ((expDiag w * g, κ) : AdelicGL m))‖ * Real.exp ((s.re - k / 2) * ∑ j, w j) := by
  have hN : adNorm (dP t • ((expDiag w * g, κ) : AdelicGL m)) = Real.exp (∑ j, w j) := by
    rw [smul_def, adNorm_mul, adNorm_rationalPoint, one_mul,
      adNorm_of_mem_Kf (x := ((expDiag w * g, κ) : AdelicGL m)) hκ]
    simp only [Units.val_mul, Matrix.det_mul, coe_expDiag, Matrix.det_diagonal, abs_mul,
      abs_det_Ksub hg, mul_one]
    rw [abs_of_pos (prod_pos fun i _ => Real.exp_pos _), ← Real.exp_sum]
  simp only [jF]
  rw [norm_mul, norm_mul, Complex.norm_conj, hN, Real.log_exp, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

def Jf (m k N1 N2 M : ℕ) (σ : ℝ) (v : Fin m → ℝ) : ℝ :=
  Real.exp (σ * ∑ j, v j - rhoB v) *
    (realHeight (expDiag (padv (n := m + k) v)) ^ N1 * realHeight (expDiag v) ^ N2) /
      decW (m + k) M (padv (n := m + k) v)

theorem lintegral_boxA_le {W : AdelicGL (m + k) → ℂ} {W' : AdelicGL m → ℂ} {s : ℂ}
    (hmeas : Measurable (jF m k W W' s))
    (hRn : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      ‖W (iota m k (u * y, g))‖ * ‖W' (u * y, g)‖ = ‖W (iota m k (y, g))‖ * ‖W' (y, g)‖)
    {N1 N2 M : ℕ} {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hb1 : ∀ (t : PosQ m) (w : Fin m → ℝ) (g : GL (Fin m) ℝ), g ∈ Ksub m → ∀ κ ∈ Kf m,
      ‖W (iota m k (dP t • ((expDiag w * g, κ) : AdelicGL m)))‖ ≤
        C1 * (htQ t : ℝ) ^ N1 * realHeight (expDiag (padv (n := m + k) (logT t + w))) ^ N1 /
          decW (m + k) M (padv (n := m + k) (logT t + w)))
    (hb2 : ∀ (t : PosQ m) (w : Fin m → ℝ) (g : GL (Fin m) ℝ), g ∈ Ksub m → ∀ κ ∈ Kf m,
      ‖W' (dP t • ((expDiag w * g, κ) : AdelicGL m))‖ ≤
        C2 * (htQ t : ℝ) ^ N2 * realHeight (expDiag (logT t + w)) ^ N2)
    (t : PosQ m) :
    ∫⁻ x in boxA m, ‖jF m k W W' s (dP t • x)‖ₑ ∂haarA m ≤
      (iwC (haarB m) : ℝ≥0∞) * ENNReal.ofReal (C1 * C2) *
        ENNReal.ofReal ((htQ t : ℝ) ^ (N1 + N2) *
          Real.exp (-((s.re - k / 2) * ∑ i, logT t i) + rhoB (logT t))) *
        ∫⁻ v, ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) v) := by
  have hΦ : Measurable fun x : AdelicGL m => ‖jF m k W W' s (dP t • x)‖ₑ :=
    (hmeas.comp (measurable_const_smul (dP t))).enorm
  have hinv : ∀ (u y : GL (Fin m) ℝ) κ, UnipU u →
      ‖jF m k W W' s (dP t • ((u * y, κ) : AdelicGL m))‖ₑ =
        ‖jF m k W W' s (dP t • ((y, κ) : AdelicGL m))‖ₑ := by
    intro u y κ hu
    rw [dP_smul, dP_smul]
    set D := expDiag (logT t)
    have hD : D = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (dP t) := (map_dP t).symm
    have hc : UnipU (D * u * D⁻¹) := by
      rw [hD, dP, map_diagGL]
      exact conj_mem_unipSub _ hu
    rw [show D * (u * y) = D * u * D⁻¹ * (D * y) by group, ← ofReal_norm, ← ofReal_norm,
      jF_unip_norm hRn _ _ _ hc]
  rw [lintegral_boxA hΦ hinv]
  set Ct : ℝ := C1 * C2 * ((htQ t : ℝ) ^ (N1 + N2) *
    Real.exp (-((s.re - k / 2) * ∑ i, logT t i) + rhoB (logT t))) with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  have hpt : ∀ κ ∈ (Kf m : Set (GL (Fin m) FiniteAdeles)), ∀ (w : Fin m → ℝ) (g : Ksub m),
      ENNReal.ofReal (Real.exp (-rhoB w)) *
        ‖jF m k W W' s (dP t • ((iwPt (w, g), κ) : AdelicGL m))‖ₑ ≤
        ENNReal.ofReal Ct * ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) (logT t + w)) := by
    intro κ hκ w g
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hCt0]
    refine ENNReal.ofReal_le_ofReal ?_
    change Real.exp (-rhoB w) * ‖jF m k W W' s (dP t • ((expDiag w * (g : GL (Fin m) ℝ), κ) :
      AdelicGL m))‖ ≤ _
    rw [norm_jF_dP W W' s t w g.2 hκ]
    have h1 := hb1 t w g g.2 κ hκ
    have h2 := hb2 t w g g.2 κ hκ
    have he : Real.exp (-rhoB w) * Real.exp ((s.re - k / 2) * ∑ j, w j) =
        Real.exp ((s.re - k / 2) * ∑ j, (logT t + w) j - rhoB (logT t + w)) *
          Real.exp (-((s.re - k / 2) * ∑ i, logT t i) + rhoB (logT t)) := by
      rw [← Real.exp_add, ← Real.exp_add, rhoB_add]
      congr 1
      simp only [Pi.add_apply, sum_add_distrib]
      ring
    calc Real.exp (-rhoB w) * (‖W (iota m k (dP t • ((expDiag w * (g : GL (Fin m) ℝ), κ) :
          AdelicGL m)))‖ * ‖W' (dP t • ((expDiag w * (g : GL (Fin m) ℝ), κ) : AdelicGL m))‖ *
          Real.exp ((s.re - k / 2) * ∑ j, w j))
        ≤ Real.exp (-rhoB w) * ((C1 * (htQ t : ℝ) ^ N1 *
            realHeight (expDiag (padv (n := m + k) (logT t + w))) ^ N1 /
              decW (m + k) M (padv (n := m + k) (logT t + w))) *
            (C2 * (htQ t : ℝ) ^ N2 * realHeight (expDiag (logT t + w)) ^ N2) *
            Real.exp ((s.re - k / 2) * ∑ j, w j)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (Real.exp (-rhoB w) * Real.exp ((s.re - k / 2) * ∑ j, w j)) *
            ((C1 * (htQ t : ℝ) ^ N1 *
              realHeight (expDiag (padv (n := m + k) (logT t + w))) ^ N1 /
                decW (m + k) M (padv (n := m + k) (logT t + w))) *
              (C2 * (htQ t : ℝ) ^ N2 * realHeight (expDiag (logT t + w)) ^ N2)) := by ring
      _ = Ct * Jf m k N1 N2 M (s.re - k / 2) (logT t + w) := by
          rw [he, hCt, pow_add]
          unfold Jf
          ring
  have hJ : ∀ κ ∈ (Kf m : Set (GL (Fin m) FiniteAdeles)),
      ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) *
        ‖jF m k W W' s (dP t • ((iwPt p, κ) : AdelicGL m))‖ₑ ∂iwMeas m ≤
        ENNReal.ofReal Ct * ∫⁻ v, ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) v) := by
    intro κ hκ
    calc _ ≤ ∫⁻ w, ENNReal.ofReal Ct *
          ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) (logT t + w)) :=
          lintegral_iwMeas_le fun w g => hpt κ hκ w g
      _ = ENNReal.ofReal Ct * ∫⁻ w, ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) (logT t + w)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
          rw [lintegral_add_left_eq_self (fun v => ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) v))
            (logT t)]
  calc _ ≤ ∫⁻ _κ in (Kf m : Set (GL (Fin m) FiniteAdeles)), (iwC (haarB m) : ℝ≥0∞) *
        (ENNReal.ofReal Ct * ∫⁻ v, ENNReal.ofReal (Jf m k N1 N2 M (s.re - k / 2) v)) ∂haarF m :=
        setLIntegral_mono' isOpen_Kf.measurableSet fun κ hκ => mul_le_mul_right (hJ κ hκ) _
    _ = _ := by
        rw [setLIntegral_const, haarF_Kf, mul_one, hCt, ENNReal.ofReal_mul (by positivity)]
        ring

theorem lintegral_boxA_zero {W : AdelicGL (m + k) → ℂ} {W' : AdelicGL m → ℂ} {s : ℂ}
    {t : PosQ m} (h0 : ∀ x ∈ boxA m, W (iota m k (dP t • x)) = 0) :
    ∫⁻ x in boxA m, ‖jF m k W W' s (dP t • x)‖ₑ ∂haarA m = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  calc _ ≤ ∫⁻ _x in boxA m, (0 : ℝ≥0∞) ∂haarA m :=
        setLIntegral_mono' measurableSet_boxA fun x hx => by simp [jF, h0 x hx]
    _ = 0 := lintegral_zero

theorem whit_supp {φ : Fn (m + k)} (hφ : WhitOK φ) (hk : 0 < k) : ∃ L : ℕ, 0 < L ∧
    ∀ (t : PosQ m) (y : GL (Fin m) ℝ) (κ : GL (Fin m) FiniteAdeles), κ ∈ Kf m →
      whit φ (iota m k (dP t • ((y, κ) : AdelicGL m))) ≠ 0 → SuppL L t := by
  obtain ⟨L, hL, hS⟩ := whit_dP_support hφ
  refine ⟨L, hL, fun t y κ hκ hW i => ?_⟩
  have e : iota m k (dP t • ((y, κ) : AdelicGL m)) =
      (blk ℝ m k (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (dP t) * y),
        ratGL (m + k) (dP (padT k t)) * blk FiniteAdeles m k κ) := by
    change (_, blk FiniteAdeles m k (ratGL m (dP t) * κ)) = _
    rw [map_mul (blk FiniteAdeles m k), blk_ratGL_dP]
    rfl
  rw [e] at hW
  have hi : (i : ℕ) + 1 < m + k := by omega
  obtain ⟨z, hz0, hz⟩ := hS (padT k t) _ _ (blk_mem_Kf hκ) hW (Fin.castAdd k i) ⟨i + 1, hi⟩
    (by simp)
  refine ⟨z, hz0, ?_⟩
  have h1 : (padT k t).1 (Fin.castAdd k i) = t.1 i := by simp [padT]
  have h2 : (padT k t).1 ⟨i + 1, hi⟩ = nxt t i := by simp [padT, nxt]
  rw [h1, h2] at hz
  exact hz

theorem lintegral_domD_lt_top_of (hk : 0 < k) {φ : Fn (m + k)} (hφ : WordOK φ) {W' : AdelicGL m → ℂ}
    (hmeas : ∀ s, Measurable (jF m k (whit φ) W' s))
    (hRn : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      ‖whit φ (iota m k (u * y, g))‖ * ‖W' (u * y, g)‖ =
        ‖whit φ (iota m k (y, g))‖ * ‖W' (y, g)‖)
    {N2 : ℕ} {C2 : ℝ} (hC2 : 0 ≤ C2)
    (hb2 : ∀ (t : PosQ m) (w : Fin m → ℝ) (g : GL (Fin m) ℝ), g ∈ Ksub m → ∀ κ ∈ Kf m,
      ‖W' (dP t • ((expDiag w * g, κ) : AdelicGL m))‖ ≤
        C2 * (htQ t : ℝ) ^ N2 * realHeight (expDiag (logT t + w)) ^ N2) :
    ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ ≤ s.re →
      ∫⁻ x in domD m, ‖jF m k (whit φ) W' s x‖ₑ ∂haarA m < ∞ := by
  have hok : WhitOK φ := hφ.whitOK
  obtain ⟨N1, hN1⟩ := whit_iota_bound_of (k := k) hφ
  obtain ⟨L, hL, hsupp⟩ := whit_supp (k := k) hok hk
  refine ⟨k / 2 + ((N1 : ℝ) + N2) * (m + 1) + m + 1, fun s hs => ?_⟩
  have hN0 : (0 : ℝ) ≤ (N1 : ℝ) + N2 := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hσ1 : ((N1 : ℝ) + N2) * m + m ≤ s.re - k / 2 := by nlinarith
  have hσ2 : ((N1 + N2 : ℕ) : ℝ) + m + 1 ≤ s.re - k / 2 := by push_cast; nlinarith
  obtain ⟨C1, hC1, hb1⟩ := hN1 ⌈(m : ℝ) * (s.re - k / 2 + m) + ((N1 : ℝ) + N2) * m + 1⌉₊
  have hJ := lintegral_J_lt_top hk N1 N2 hσ1
    (Nat.le_ceil ((m : ℝ) * (s.re - k / 2 + m) + ((N1 : ℝ) + N2) * m + 1))
  rw [domD, lintegral_iUnion (fun t => measurableSet_boxA.const_smul (dP t)) pairwise_disjoint_domD]
  set J := ∫⁻ v, ENNReal.ofReal (Jf m k N1 N2
    ⌈(m : ℝ) * (s.re - k / 2 + m) + ((N1 : ℝ) + N2) * m + 1⌉₊ (s.re - k / 2) v) with hJdef
  set B : PosQ m → ℝ≥0∞ := fun t => ENNReal.ofReal ((htQ t : ℝ) ^ (N1 + N2) *
    Real.exp (-((s.re - k / 2) * ∑ i, logT t i) + rhoB (logT t))) with hBdef
  have hterm : ∀ t : PosQ m, ∫⁻ x in dP t • boxA m, ‖jF m k (whit φ) W' s x‖ₑ ∂haarA m ≤
      {t | SuppL L t}.indicator (fun t => (iwC (haarB m) : ℝ≥0∞) * ENNReal.ofReal (C1 * C2) *
        B t * J) t := by
    intro t
    rw [setLIntegral_smul (haarA m) (dP t) (boxA m)]
    by_cases ht : SuppL L t
    · rw [Set.indicator_of_mem (show t ∈ {t | SuppL L t} from ht)]
      exact lintegral_boxA_le (hmeas s) hRn hC1 hC2 hb1 hb2 t
    · rw [Set.indicator_of_notMem (show t ∉ {t | SuppL L t} from ht),
        lintegral_boxA_zero fun x hx => ?_]
      by_contra hne
      exact ht (hsupp t x.1 x.2 hx.2 hne)
  calc ∑' t : PosQ m, ∫⁻ x in dP t • boxA m, ‖jF m k (whit φ) W' s x‖ₑ ∂haarA m
      ≤ ∑' t : PosQ m, {t | SuppL L t}.indicator (fun t => (iwC (haarB m) : ℝ≥0∞) *
          ENNReal.ofReal (C1 * C2) * B t * J) t := ENNReal.tsum_le_tsum hterm
    _ = ∑' t : {t : PosQ m // SuppL L t}, (iwC (haarB m) : ℝ≥0∞) * ENNReal.ofReal (C1 * C2) *
          B t.1 * J := (tsum_subtype {t | SuppL L t} _).symm
    _ = (iwC (haarB m) : ℝ≥0∞) * ENNReal.ofReal (C1 * C2) *
          (∑' t : {t : PosQ m // SuppL L t}, B t.1) * J := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
          ENNReal.ofReal_lt_top) ?_) hJ
        exact tsum_supp_lt_top hL (N1 + N2) hσ2

theorem integrableOn_whit_rpow_of (hk : 0 < k) {φ : Fn (m + k)} (hφ : WordOK φ) :
    ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a → IntegrableOn (fun h => ‖whit φ (iota m k h)‖ * adNorm h ^ a)
      (fundH (unipSub ℚ m)) (haarA m) := by
  have hok : WhitOK φ := hφ.whitOK
  have hmeas : ∀ s, Measurable (jF m k (whit φ) (fun _ => (1 : ℂ)) s) := fun s => by
    unfold jF
    refine (((measurable_whit hok).comp (continuous_iota m k).measurable).mul
      measurable_const).mul ?_
    exact Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_adNorm)))
  have hRn : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      ‖whit φ (iota m k (u * y, g))‖ * ‖(fun _ => (1 : ℂ)) ((u * y, g) : AdelicGL m)‖ =
        ‖whit φ (iota m k (y, g))‖ * ‖(fun _ => (1 : ℂ)) ((y, g) : AdelicGL m)‖ := by
    intro u y g hu
    simp only [norm_one, mul_one]
    rw [← nU_offC_of_unipU hu]
    have h := inv_nU (F := fun y => ((‖whit φ (iota m k (y, g))‖ : ℝ) : ℂ))
      (fun c a y => by simp only [whit_iota_colGL hok, norm_mul, norm_chi, one_mul])
      (offC (u : Matrix (Fin m) (Fin m) ℝ)) y
    exact_mod_cast h
  obtain ⟨σ₀, hσ₀⟩ := lintegral_domD_lt_top_of hk hφ hmeas hRn (N2 := 0) zero_le_one
    (fun t w g hg κ hκ => by simp)
  refine ⟨σ₀ - k / 2, fun a ha => ?_⟩
  have hG : (fun h => ‖whit φ (iota m k h)‖ * adNorm h ^ a) = fun h =>
      ‖jF m k (whit φ) (fun _ => (1 : ℂ)) ((a : ℂ) + k / 2) h‖ := by
    funext h
    simp only [jF, map_one, mul_one, norm_mul, norm_expF]
    congr 2
    simp
  have hinv : ∀ n ∈ unipSub ℚ m, ∀ x : AdelicGL m,
      ‖whit φ (iota m k (n • x))‖ * adNorm (n • x) ^ a =
        ‖whit φ (iota m k x)‖ * adNorm x ^ a := by
    intro n hn x
    rw [← Hj_zero_eq_unipSub] at hn
    rw [adNorm_smul, ← blk_smul_iota, whit_Hj0 hok (blk_mem_Hj0 hn)]
  refine ((isFundamentalDomain_fundH _ _).integrableOn_iff (isFundamentalDomain_domD _)
    fun n x => hinv n n.2 x).mpr ?_
  rw [hG]
  refine ⟨(hmeas _).norm.aestronglyMeasurable, ?_⟩
  show ∫⁻ x in domD m, ‖‖jF m k (whit φ) (fun _ => (1 : ℂ)) ((a : ℂ) + k / 2) x‖‖ₑ ∂haarA m < ∞
  simp only [enorm_norm]
  exact hσ₀ _ (by simp; linarith)

end assemble

end Selberg.Automorphic.JPSS
