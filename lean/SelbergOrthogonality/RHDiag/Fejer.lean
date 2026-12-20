module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

noncomputable section

open Finset Metric

namespace Selberg

def fejerPoly (m : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range m, (1 - ((j + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * w ^ (j + 1)

def fejerCoeff (m k : ℕ) : ℂ :=
  (1 - ((k + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * (-(3 / 2 : ℂ)) ^ k / (k.factorial : ℂ)

def fejerMean (m : ℕ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  ∑ k ∈ range m, fejerCoeff m k * iteratedDeriv k f c

def fejerKernel (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range m, (1 - ((k : ℝ) + 1) / ((m : ℝ) + 1)) * z ^ k / (k.factorial : ℝ)

def fejerAux (m : ℕ) (w : ℂ) : ℂ := ∑ j ∈ range m, ((m : ℂ) - j) * w ^ (j + 1)

theorem fejerAux_eq (m : ℕ) (w : ℂ) : fejerAux m w = ((m : ℂ) + 1) * fejerPoly m w := by
  unfold fejerAux fejerPoly
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : ((m : ℂ) + 1) ≠ 0 := by norm_cast
  push_cast
  field_simp
  ring

theorem pow_mul_pow_of_mul_eq_one {R : Type*} [CommRing R] {w v : R} (hwv : w * v = 1) {n j : ℕ}
    (hj : j ≤ n) : w ^ n * v ^ j = w ^ (n - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hwv, one_pow, one_mul]

theorem geom_mul_reflect {R : Type*} [CommRing R] {w v : R} (hwv : w * v = 1) (m : ℕ) :
    w ^ (m + 1) * ∑ j ∈ range (m + 1), v ^ j = ∑ j ∈ range (m + 1), w ^ (j + 1) := by
  rw [mul_sum]
  rw [← sum_range_reflect (fun j => w ^ (j + 1))]
  refine sum_congr rfl fun j hj => ?_
  rw [pow_mul_pow_of_mul_eq_one hwv (by simp at hj; omega)]
  congr 1
  simp at hj
  omega

theorem fejer_identity {R : Type*} [CommRing R] {w v : R} (hwv : w * v = 1) (m : ℕ) :
    ((m : R) + 1) + ∑ j ∈ range m, ((m : R) - j) * w ^ (j + 1) +
        ∑ j ∈ range m, ((m : R) - j) * v ^ (j + 1) =
      (∑ j ∈ range (m + 1), w ^ j) * ∑ j ∈ range (m + 1), v ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hvw : v * w = 1 := by rw [mul_comm]; exact hwv
    have key (x : R) : ∑ j ∈ range (m + 1), (((m + 1 : ℕ) : R) - j) * x ^ (j + 1) =
        ∑ j ∈ range m, ((m : R) - j) * x ^ (j + 1) + ∑ j ∈ range (m + 1), x ^ (j + 1) := by
      have hh : ∀ j ∈ range (m + 1), (((m + 1 : ℕ) : R) - j) * x ^ (j + 1) =
          ((m : R) - j) * x ^ (j + 1) + x ^ (j + 1) := fun j _ => by push_cast; ring
      rw [sum_congr rfl hh, sum_add_distrib, sum_range_succ (fun j => ((m : R) - j) * x ^ (j + 1))]
      simp
    rw [key w, key v, sum_range_succ (fun j => w ^ j), sum_range_succ (fun j => v ^ j)]
    have e1 := geom_mul_reflect hwv m
    have e2 := geom_mul_reflect hvw m
    have e3 : w ^ (m + 1) * v ^ (m + 1) = 1 := by rw [← mul_pow, hwv, one_pow]
    push_cast
    linear_combination ih - e1 - e2 - e3

theorem fejerPoly_re_ge_sphere (m : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    -(1 / 2 : ℝ) ≤ (fejerPoly m w).re := by
  have hwv : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have h := fejer_identity hwv m
  have hc : ∑ j ∈ range (m + 1), (starRingEnd ℂ) w ^ j =
      (starRingEnd ℂ) (∑ j ∈ range (m + 1), w ^ j) := by simp [map_sum]
  have hc2 : ∑ j ∈ range m, ((m : ℂ) - j) * (starRingEnd ℂ) w ^ (j + 1) =
      (starRingEnd ℂ) (fejerAux m w) := by simp [fejerAux, map_sum]
  rw [hc, Complex.mul_conj, hc2] at h
  have h' := congrArg Complex.re h
  rw [← fejerAux] at h'
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at h'
  rw [fejerAux_eq] at h'
  have hre : (((m : ℂ) + 1) * fejerPoly m w).re = ((m : ℝ) + 1) * (fejerPoly m w).re := by
    simp [Complex.mul_re]
  rw [hre] at h'
  simp only [Complex.natCast_re, Complex.one_re] at h'
  have hn : 0 ≤ Complex.normSq (∑ j ∈ range (m + 1), w ^ j) := Complex.normSq_nonneg _
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  nlinarith

theorem fejerPoly_re_ge (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) : -(1 / 2 : ℝ) ≤ (fejerPoly m w).re := by
  have hd : Differentiable ℂ (fun z => Complex.exp (-fejerPoly m z)) := by
    unfold fejerPoly
    fun_prop
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
    isBounded_ball hd.diffContOnCl (C := Real.exp (1 / 2)) (z := w) ?_ ?_
  · rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re] at hb
    linarith
  · intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re]
    linarith [fejerPoly_re_ge_sphere m hz]
  · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact hw

theorem fejer_weight_mem (m : ℕ) {j : ℕ} (hj : j < m) :
    0 ≤ 1 - ((j : ℝ) + 1) / ((m : ℝ) + 1) ∧ 1 - ((j : ℝ) + 1) / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hjm : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by norm_cast; omega
  constructor
  · rw [sub_nonneg, div_le_one hm]; exact hjm
  · have : 0 ≤ ((j : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
    linarith

theorem fejer_weight_cast (m j : ℕ) :
    (1 - ((j + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) = ((1 - ((j : ℝ) + 1) / ((m : ℝ) + 1) : ℝ) : ℂ) := by
  push_cast
  ring

theorem norm_fejerPoly_le (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖fejerPoly m w‖ ≤ 2 * ‖w‖ := by
  unfold fejerPoly
  have h0 : 0 ≤ ‖w‖ := norm_nonneg _
  calc ‖∑ j ∈ range m, (1 - ((j + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * w ^ (j + 1)‖
      ≤ ∑ j ∈ range m, ‖w‖ * (1 / 2) ^ j := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
        rw [mem_range] at hj
        obtain ⟨h1, h2⟩ := fejer_weight_mem m hj
        rw [fejer_weight_cast, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1,
          pow_succ, mul_comm (‖w‖ ^ j), ← mul_assoc]
        calc (1 - ((j : ℝ) + 1) / ((m : ℝ) + 1)) * ‖w‖ * ‖w‖ ^ j ≤ 1 * ‖w‖ * (1 / 2) ^ j := by
              gcongr
          _ = ‖w‖ * (1 / 2) ^ j := by ring
    _ = ‖w‖ * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ ‖w‖ * 2 := by
        gcongr
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (x := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)
        rw [range_eq_Ico]
        norm_num at this ⊢
        linarith
    _ = 2 * ‖w‖ := by ring

theorem prod_neg_one_sub (k : ℕ) :
    ∏ i ∈ range k, (((-1 : ℤ) : ℂ) - i) = (-1) ^ k * (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

theorem iteratedDeriv_inv_sub (k : ℕ) (c ρ : ℂ) :
    iteratedDeriv k (fun s => (s - ρ)⁻¹) c = (-1) ^ k * (k.factorial : ℂ) * ((c - ρ) ^ (k + 1))⁻¹ := by
  have h1 : (fun s : ℂ => (s - ρ)⁻¹) = fun s => (s - ρ) ^ (-1 : ℤ) := by
    funext s; simp
  have h2 := congrFun (iteratedDeriv_comp_sub_const k (fun y : ℂ => y ^ (-1 : ℤ)) ρ) c
  beta_reduce at h2
  rw [h1, h2, iteratedDeriv_eq_iterate, iter_deriv_zpow, prod_neg_one_sub]
  congr 1
  rw [show (-1 : ℤ) - (k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

theorem fejerMean_inv_sub (m : ℕ) {c ρ : ℂ} (h : c ≠ ρ) :
    fejerMean m (fun s => (s - ρ)⁻¹) c = (2 / 3 : ℂ) * fejerPoly m ((3 / 2 : ℂ) / (c - ρ)) := by
  unfold fejerMean fejerPoly
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_inv_sub k c ρ]
  have hz : c - ρ ≠ 0 := sub_ne_zero.mpr h
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have e : (-(3 / 2 : ℂ)) ^ k * (-1) ^ k = (3 / 2) ^ k := by rw [← mul_pow]; norm_num
  unfold fejerCoeff
  set W := (1 - ((k + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ))
  calc W * (-(3 / 2 : ℂ)) ^ k / (k.factorial : ℂ) * ((-1) ^ k * (k.factorial : ℂ) * ((c - ρ) ^ (k + 1))⁻¹)
      = W * ((-(3 / 2 : ℂ)) ^ k * (-1) ^ k) * ((c - ρ) ^ (k + 1))⁻¹ := by field_simp
    _ = W * (3 / 2 : ℂ) ^ k * ((c - ρ) ^ (k + 1))⁻¹ := by rw [e]
    _ = 2 / 3 * (W * ((3 / 2 : ℂ) / (c - ρ)) ^ (k + 1)) := by
        rw [div_pow (3 / 2 : ℂ) (c - ρ) (k + 1), div_eq_mul_inv ((3 / 2 : ℂ) ^ (k + 1)), pow_succ (3 / 2 : ℂ) k]
        ring

theorem norm_fejerCoeff_le (m k : ℕ) (hk : k < m) :
    ‖fejerCoeff m k‖ ≤ (3 / 2 : ℝ) ^ k / (k.factorial : ℝ) := by
  unfold fejerCoeff
  obtain ⟨h1, h2⟩ := fejer_weight_mem m hk
  rw [fejer_weight_cast, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1,
    norm_neg, Complex.norm_natCast]
  have : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  rw [this]
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  gcongr
  calc (1 - ((k : ℝ) + 1) / ((m : ℝ) + 1)) * (3 / 2) ^ k ≤ 1 * (3 / 2) ^ k := by gcongr
    _ = (3 / 2) ^ k := one_mul _

theorem norm_fejerMean_le (m : ℕ) {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : DiffContOnCl ℂ f (ball c 2)) (hM : ∀ z ∈ sphere c 2, ‖f z‖ ≤ M) :
    ‖fejerMean m f c‖ ≤ 4 * M := by
  have hM0 : 0 ≤ M := by
    have hz : c + 2 ∈ sphere c 2 := by simp
    exact (norm_nonneg _).trans (hM _ hz)
  unfold fejerMean
  calc ‖∑ k ∈ range m, fejerCoeff m k * iteratedDeriv k f c‖
      ≤ ∑ k ∈ range m, M * (3 / 4 : ℝ) ^ k := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [mem_range] at hk
        rw [norm_mul]
        have h1 := norm_fejerCoeff_le m k hk
        have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) hf hM
        have hf0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
        calc ‖fejerCoeff m k‖ * ‖iteratedDeriv k f c‖
            ≤ ((3 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * ((k.factorial : ℝ) * M / 2 ^ k) := by
              gcongr
          _ = M * (3 / 4 : ℝ) ^ k := by
              have e : (3 / 4 : ℝ) ^ k = (3 / 2) ^ k / 2 ^ k := by rw [← div_pow]; norm_num
              rw [e]
              field_simp
    _ = M * ∑ k ∈ range m, (3 / 4 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ M * 4 := by
        gcongr
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (x := (3 / 4 : ℝ)) (by norm_num)
          (by norm_num)
        rw [range_eq_Ico]
        norm_num at this ⊢
        linarith
    _ = 4 * M := by ring

theorem fejerMean_congr (m : ℕ) {f g : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[nhds c] g) :
    fejerMean m f c = fejerMean m g c := by
  unfold fejerMean
  exact sum_congr rfl fun k _ => by rw [h.iteratedDeriv_eq]

theorem fejerMean_add (m : ℕ) {f g : ℂ → ℂ} {c : ℂ} (hf : ContDiffAt ℂ ⊤ f c)
    (hg : ContDiffAt ℂ ⊤ g c) : fejerMean m (fun s => f s + g s) c = fejerMean m f c + fejerMean m g c := by
  unfold fejerMean
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  congr 1
  exact iteratedDeriv_add (hf.of_le le_top) (hg.of_le le_top)

theorem fejerMean_neg (m : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    fejerMean m (fun s => -f s) c = -fejerMean m f c := by
  unfold fejerMean
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_fun_neg]
  ring

theorem fejerMean_const_mul (m : ℕ) {f : ℂ → ℂ} {c : ℂ} (a : ℂ) :
    fejerMean m (fun s => a * f s) c = a * fejerMean m f c := by
  unfold fejerMean
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field]
  ring

theorem fejerMean_sum (m : ℕ) {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ}
    (hf : ∀ i ∈ S, ContDiffAt ℂ ⊤ (f i) c) :
    fejerMean m (fun s => ∑ i ∈ S, f i s) c = ∑ i ∈ S, fejerMean m (f i) c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [fejerMean]
  | insert a S ha ih =>
    simp only [sum_insert ha]
    rw [fejerMean_add m (hf a (mem_insert_self a S)), ih fun i hi => hf i (mem_insert_of_mem hi)]
    exact ContDiffAt.sum fun i hi => hf i (mem_insert_of_mem hi)

theorem fejerKernel_term_le (m : ℕ) {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : k < m) :
    (1 - ((k : ℝ) + 1) / ((m : ℝ) + 1)) * z ^ k / (k.factorial : ℝ) ≤ z ^ k / (k.factorial : ℝ) := by
  obtain ⟨h1, h2⟩ := fejer_weight_mem m hk
  have : 0 ≤ z ^ k / (k.factorial : ℝ) := by positivity
  rw [mul_div_assoc]
  nlinarith

theorem fejerKernel_nonneg (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ fejerKernel m z := by
  unfold fejerKernel
  refine sum_nonneg fun k hk => ?_
  rw [mem_range] at hk
  obtain ⟨h1, h2⟩ := fejer_weight_mem m hk
  positivity

theorem fejerKernel_le_exp (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : fejerKernel m z ≤ Real.exp z := by
  unfold fejerKernel
  refine (sum_le_sum fun k hk => fejerKernel_term_le m hz (mem_range.mp hk)).trans ?_
  exact Real.sum_le_exp_of_nonneg hz m

theorem fejerKernel_le_pow (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    fejerKernel m z ≤ 8 ^ m * Real.exp (z / 8) := by
  unfold fejerKernel
  refine (sum_le_sum fun k hk => fejerKernel_term_le m hz (mem_range.mp hk)).trans ?_
  calc ∑ k ∈ range m, z ^ k / (k.factorial : ℝ) ≤ ∑ k ∈ range m, 8 ^ m * ((z / 8) ^ k / k.factorial) := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        have h8 : (8 : ℝ) ^ k ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hk.le
        have hpos : (0 : ℝ) < 8 ^ k := by positivity
        have e : 8 ^ m * ((z / 8) ^ k / (k.factorial : ℝ)) =
            (8 ^ m / 8 ^ k) * (z ^ k / (k.factorial : ℝ)) := by rw [div_pow]; ring
        rw [e]
        have h1 : 1 ≤ (8 : ℝ) ^ m / 8 ^ k := by rw [le_div_iff₀ hpos]; linarith
        have h2 : 0 ≤ z ^ k / (k.factorial : ℝ) := by positivity
        nlinarith
    _ = 8 ^ m * ∑ k ∈ range m, (z / 8) ^ k / k.factorial := by rw [mul_sum]
    _ ≤ 8 ^ m * Real.exp (z / 8) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) m

theorem hasSum_exp_real (z : ℝ) : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem hasSum_mul_exp_real (z : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * (z ^ k / (k.factorial : ℝ))) (z * Real.exp z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert (hasSum_exp_real z).mul_left z using 1
  funext k
  rw [Nat.factorial_succ]
  push_cast
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  ring

theorem exp_mul_le_fejerKernel (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Real.exp z * (1 - (z + 1) / ((m : ℝ) + 1)) ≤ fejerKernel m z := by
  set u : ℕ → ℝ := fun k => (1 - ((k : ℝ) + 1) / ((m : ℝ) + 1)) * (z ^ k / (k.factorial : ℝ))
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : HasSum u (Real.exp z * (1 - (z + 1) / ((m : ℝ) + 1))) := by
    have h1 := hasSum_exp_real z
    have h2 := hasSum_mul_exp_real z
    have h3 := (h1.add h2).div_const ((m : ℝ) + 1)
    have h4 := h1.sub h3
    convert h4 using 1
    · funext k
      simp only [u]
      field_simp
      ring
    · field_simp
      ring
  have hk : fejerKernel m z = ∑ k ∈ range m, u k := by
    unfold fejerKernel
    exact sum_congr rfl fun k _ => by simp only [u]; ring
  rw [hk]
  have hsplit := hs.summable.sum_add_tsum_nat_add m
  rw [hs.tsum_eq] at hsplit
  rw [← hsplit]
  have htail : ∑' k, u (k + m) ≤ 0 := by
    refine tsum_nonpos fun k => ?_
    simp only [u]
    have hw : 1 - (((k + m : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hm]
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have : 0 ≤ z ^ (k + m) / ((k + m).factorial : ℝ) := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg hw this
  linarith

end Selberg
