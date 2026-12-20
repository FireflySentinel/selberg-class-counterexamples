module

public import SelbergOrthogonality.Radial.Bounds
public import SelbergOrthogonality.ShortPrimes.Main
public import SelbergOrthogonality.Interpolation.ULevels

@[expose] public section

noncomputable section

open Finset Real Filter Chebyshev
open scoped Classical

namespace Selberg.Radial

open Selberg.Interpolation Selberg.ShortPrimes

theorem badDelta_gen {P w s a : ℝ} (hP : 3 ≤ P) (ha : 0 ≤ a) (ha4 : a ≤ 1 / 4)
    (hL1 : 8 * Real.log (2 * P) ^ 2 ≤ √P) (hL2 : 8 * (2 * Real.log (2 * P) ^ 2 + 1) ≤ w)
    (hs : P ≤ s) (hsw : s + w ≤ 2 * P)
    (hbad : (primeCount s (s + w) : ℝ) < a * w / Real.log P) :
    Delta (Set.Ioc s (s + w - 1)) ≤ -(w / 4) := by
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hL0 : 0 ≤ Real.log (2 * P) := Real.log_nonneg (by linarith)
  have hw8 : 8 ≤ w := by nlinarith
  have hs2 : 2 ≤ s := by linarith
  have hst : s ≤ s + w - 1 := by linarith
  rw [delta_Ioc (by linarith) hst]
  have hθ := theta_sub_le_count (s := s) (t := s + w) (by linarith) (by linarith)
  have hpp := pp_diff hs2 hst
  have hlogt : 0 ≤ Real.log (s + w) := Real.log_nonneg (by linarith)
  have hlt2 : Real.log (s + w) ≤ 2 * Real.log P := by
    rw [← Real.log_rpow hP0]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  have hθ2 : θ (s + w - 1) - θ s ≤ w / 2 := by
    refine hθ.trans ?_
    have h0 : (((Finset.Ico ⌈s⌉₊ ⌈s + w⌉₊).filter Nat.Prime).card : ℝ) < a * w / Real.log P := hbad
    have h1 : (((Finset.Ico ⌈s⌉₊ ⌈s + w⌉₊).filter Nat.Prime).card : ℝ) * Real.log (s + w) ≤
        a * w / Real.log P * Real.log (s + w) :=
      mul_le_mul_of_nonneg_right h0.le hlogt
    have h2 : a * w / Real.log P * Real.log (s + w) ≤ a * w / Real.log P * (2 * Real.log P) :=
      mul_le_mul_of_nonneg_left hlt2 (by positivity)
    have h3 : a * w / Real.log P * (2 * Real.log P) = 2 * a * w := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right ha4 (show 0 ≤ w by linarith)]
  have hlb : Real.log (s + w - 1) ≤ Real.log (2 * P) := Real.log_le_log (by linarith) (by linarith)
  have hlb0 : 0 ≤ Real.log (s + w - 1) := Real.log_nonneg (by linarith)
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsq : √P ≤ √s := Real.sqrt_le_sqrt hs
  have hfrac : (s + w - 1 - s) / (2 * √s) ≤ w / (2 * √P) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ w by linarith)]
  have hpp2 : (ψ (s + w - 1) - θ (s + w - 1)) - (ψ s - θ s) ≤ w / 4 - 1 := by
    refine hpp.trans ?_
    set l := Real.log (s + w - 1)
    have hll : l ^ 2 ≤ Real.log (2 * P) ^ 2 := pow_le_pow_left₀ hlb0 hlb 2
    have e1 : 2 * l * ((s + w - 1 - s) / (2 * √s) + 1) * l =
        2 * l ^ 2 * ((s + w - 1 - s) / (2 * √s)) + 2 * l ^ 2 := by ring
    rw [e1]
    have hf0 : 0 ≤ (s + w - 1 - s) / (2 * √s) := div_nonneg (by linarith) (by positivity)
    have t1 : 2 * l ^ 2 * ((s + w - 1 - s) / (2 * √s)) ≤ w / 8 := by
      calc 2 * l ^ 2 * ((s + w - 1 - s) / (2 * √s))
          ≤ 2 * (√P / 8) * (w / (2 * √P)) := by
            have : l ^ 2 ≤ √P / 8 := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hfrac hf0 (by positivity)
        _ = w / 8 := by field_simp
    have t2 : 2 * l ^ 2 ≤ w / 8 - 1 := by linarith
    linarith
  linarith

theorem logsq_ev {δ : ℝ} (hδ : 0 < δ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ P : ℝ in atTop, K * (Real.log (2 * P) ^ 2 + 1) ≤ P ^ δ := by
  have ev1 := (isLittleO_log_rpow_atTop (show 0 < δ / 4 by positivity)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have ev2 := (tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).eventually_ge_atTop (2 * K)
  filter_upwards [ev1, ev2, eventually_ge_atTop (2 : ℝ)] with P e1 e2 e3
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogP, abs_of_pos (rpow_pos_of_pos hP0 _)] at e1
  have hl2 : Real.log (2 * P) ≤ 2 * Real.log P := by
    rw [← Real.log_rpow hP0]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  have hl0 : 0 ≤ Real.log (2 * P) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * P) ≤ P ^ (δ / 4) := by linarith
  have hL2 : Real.log (2 * P) ^ 2 ≤ P ^ (δ / 2) := by
    calc Real.log (2 * P) ^ 2 ≤ (P ^ (δ / 4)) ^ 2 := pow_le_pow_left₀ hl0 hL 2
      _ = P ^ (δ / 2) := by
          rw [← rpow_natCast, ← rpow_mul hP0.le]
          congr 1
          push_cast
          ring
  have h1 : 1 ≤ P ^ (δ / 2) := one_le_rpow (by linarith) (by positivity)
  have hsplit : P ^ δ = P ^ (δ / 2) * P ^ (δ / 2) := by
    rw [← rpow_add hP0]
    congr 1
    ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hL2 hK, mul_le_mul_of_nonneg_left h1 hK,
    mul_le_mul_of_nonneg_left e2 (show 0 ≤ P ^ (δ / 2) by positivity)]

theorem third_bounds (D : Levels) {P : ℝ} (hP : 0 < P) (i j : ℕ) {r : ℕ} (hr : r < D.k) :
    D.left P i j ≤ D.third P i j r ∧
      D.third P i j r + D.len P i / (3 * D.k) ≤ D.left P i j + D.len P i := by
  have hk : (0 : ℝ) < D.k := by
    have := D.two_le
    exact_mod_cast (show 0 < D.k by omega)
  have hr' : (r : ℝ) + 1 ≤ D.k := by exact_mod_cast hr
  have hH := D.len_pos hP i
  unfold Levels.third
  constructor
  · have : 0 ≤ (r : ℝ) * D.len P i / D.k := by positivity
    have : 0 ≤ D.len P i / (3 * D.k) := by positivity
    linarith
  · have e : D.left P i j + r * D.len P i / D.k + D.len P i / (3 * D.k) + D.len P i / (3 * D.k) =
        D.left P i j + D.len P i * ((3 * r + 2) / (3 * D.k)) := by
      ring
    rw [e]
    have hq : (3 * (r : ℝ) + 2) / (3 * D.k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_left hq hH.le
    linarith

def badSetGen (D : Levels) (P : ℝ) (i j : ℕ) : Set ℝ :=
  if h : ∃ r, r < D.k ∧ (primeCount (D.third P i j r) (D.third P i j r + D.len P i / (3 * D.k)) : ℝ) <
      D.c * D.len P i / Real.log P then
    Set.Ioc (D.third P i j h.choose) (D.third P i j h.choose + D.len P i / (3 * D.k) - 1)
  else ∅

theorem badSetGen_sub (D : Levels) {P : ℝ} (hP : 0 < P) (i j : ℕ) :
    (badSetGen D P i j).OrdConnected ∧
      badSetGen D P i j ⊆ Set.Icc (P + j * D.len P i) (P + (j + 1) * D.len P i) := by
  unfold badSetGen
  split_ifs with h
  · obtain ⟨hr, -⟩ := h.choose_spec
    obtain ⟨b1, b2⟩ := third_bounds D hP i j hr
    have hl : D.left P i j = P + j * D.len P i := rfl
    refine ⟨Set.ordConnected_Ioc, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hx
    constructor <;> nlinarith
  · exact ⟨Set.ordConnected_empty, Set.empty_subset _⟩

theorem badSq_gen (D : Levels) {P : ℝ} (hP : 3 ≤ P) (hL1 : 8 * Real.log (2 * P) ^ 2 ≤ √P)
    {i j : ℕ} (hj : j < D.count P i)
    (hL2 : 8 * (2 * Real.log (2 * P) ^ 2 + 1) ≤ D.len P i / (3 * D.k))
    (hna : ¬ D.Admissible P i j) :
    (D.len P i / (12 * D.k)) ^ 2 ≤ Delta (badSetGen D P i j) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hk : (0 : ℝ) < D.k := by
    have := D.two_le
    exact_mod_cast (show 0 < D.k by omega)
  have hex : ∃ r, r < D.k ∧
      (primeCount (D.third P i j r) (D.third P i j r + D.len P i / (3 * D.k)) : ℝ) <
        D.c * D.len P i / Real.log P := by
    by_contra hc
    apply hna
    unfold Levels.Admissible
    intro r hr
    exact not_lt.mp fun h => hc ⟨r, hr, h⟩
  unfold badSetGen
  rw [dite_eq_left hex]
  obtain ⟨hr, hb⟩ := hex.choose_spec
  generalize hex.choose = r at hr hb ⊢
  obtain ⟨b1, b2⟩ := third_bounds D hP0 i j hr
  have hck : D.c * (12 * D.k) < 1 := by
    have := D.c_lt
    rwa [lt_div_iff₀ (by positivity)] at this
  have hc0 := D.c_pos
  have e : D.c * D.len P i / Real.log P =
      (3 * D.k * D.c) * (D.len P i / (3 * D.k)) / Real.log P := by
    field_simp
  rw [e] at hb
  have hd := badDelta_gen hP (a := 3 * D.k * D.c) (by positivity) (by nlinarith) hL1 hL2
    ((D.left_ge hP0 i j).trans b1) (b2.trans (D.right_le hP0 hj)) hb
  have e2 : D.len P i / (12 * D.k) = D.len P i / (3 * D.k) / 4 := by
    ring
  rw [e2]
  have h0 : 0 ≤ D.len P i / (3 * D.k) / 4 := by
    have := D.len_pos hP0 i
    positivity
  have h1 : D.len P i / (3 * D.k) / 4 ≤ -Delta (Set.Ioc (D.third P i j r)
      (D.third P i j r + D.len P i / (3 * D.k) - 1)) := by linarith
  calc (D.len P i / (3 * D.k) / 4) ^ 2 ≤ (-Delta (Set.Ioc (D.third P i j r)
      (D.third P i j r + D.len P i / (3 * D.k) - 1))) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = _ := neg_sq _

theorem badCard_gen (D : Levels) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∃ P₀ : ℝ, 3 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ i ≤ D.M,
      (((range (D.count P i)).filter (fun j => ¬ D.Admissible P i j)).card : ℝ) *
        (D.len P i / (12 * D.k)) ^ 2 ≤ Ct * P * Real.log P ^ 4 := by
  obtain ⟨C, hC⟩ := delta_tiling_le (c₁ := 1) (c₂ := 2) one_pos one_lt_two
  have hk : (0 : ℝ) < D.k := by
    have := D.two_le
    exact_mod_cast (show 0 < D.k by omega)
  have hδ : 0 < 1 - D.u D.M := by linarith [D.last]
  have ev := (logsq_ev hδ (48 * D.k) (by positivity)).and
    ((logsq_ev (show (0 : ℝ) < 1 / 2 by norm_num) 8 (by norm_num)).and
      (eventually_ge_atTop (3 : ℝ)))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp ev
  refine ⟨max C 0, le_max_right _ _, max P₀ 3, le_max_right _ _, fun P hP i hi => ?_⟩
  obtain ⟨hA, hB, h3⟩ := hP₀ P ((le_max_left _ _).trans hP)
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hHP : D.len P i ≤ P := by
    unfold Levels.len
    exact div_le_self hP0.le (one_le_pow₀ (by norm_num))
  have hHge : P ^ (1 - D.u D.M) ≤ D.len P i := by
    refine le_trans ?_ (len_ge hP1 i)
    apply rpow_le_rpow_of_exponent_le hP1
    have := D.mono.monotone hi
    linarith
  have hL1 : 8 * Real.log (2 * P) ^ 2 ≤ √P := by
    rw [Real.sqrt_eq_rpow]
    nlinarith
  have hL2 : 8 * (2 * Real.log (2 * P) ^ 2 + 1) ≤ D.len P i / (3 * D.k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.log (2 * P))]
  have hH1 : 1 ≤ D.len P i := by
    have : 1 ≤ 48 * (D.k : ℝ) := by
      have : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
      linarith
    nlinarith [mul_nonneg hk.le (sq_nonneg (Real.log (2 * P)))]
  have hcl := D.count_mul_len (P := P) i
  have hT := hC P (D.len P i) P (D.count P i) (by linarith) hH1 hHP (by linarith) (by linarith)
    (badSetGen D P i) (fun k _ => badSetGen_sub D hP0 i k)
  have hl4 : 0 ≤ Real.log P ^ 4 := by positivity
  calc (((range (D.count P i)).filter (fun j => ¬ D.Admissible P i j)).card : ℝ) *
        (D.len P i / (12 * D.k)) ^ 2
      = ∑ j ∈ (range (D.count P i)).filter (fun j => ¬ D.Admissible P i j),
          (D.len P i / (12 * D.k)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ (range (D.count P i)).filter (fun j => ¬ D.Admissible P i j),
          Delta (badSetGen D P i j) ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_filter, mem_range] at hj
        exact badSq_gen D h3 hL1 hj.1 hL2 hj.2
    _ ≤ ∑ j ∈ range (D.count P i), Delta (badSetGen D P i j) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ C * P * Real.log P ^ 4 := hT
    _ ≤ max C 0 * P * Real.log P ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le) hl4

theorem retainedCard_gen (D : Levels) {P : ℝ} {i : ℕ} (hi : i < D.M) :
    ((range (D.count P i)).filter (D.Retained P i)).card ≤
      ((range (D.count P (i + 1))).filter (fun j => ¬ D.Admissible P (i + 1) j)).card := by
  have hsub : (range (D.count P i)).filter (D.Retained P i) ⊆
      ((range (D.count P (i + 1))).filter (fun j => ¬ D.Admissible P (i + 1) j)).image
        (fun j' => j' / 2 ^ D.gap P i) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨-, -, hns⟩ := hj.2
    by_contra hcon
    apply hns hi
    unfold Levels.Splits
    intro j' hj' hdiv
    by_contra hna
    exact hcon (mem_image.mpr ⟨j', mem_filter.mpr ⟨mem_range.mpr hj', hna⟩, hdiv⟩)
  exact (card_le_card hsub).trans card_image_le

theorem ulevels_arith {P u u' k Ct nb H' : ℝ} (hP : 0 < P) (hk : 0 < k) (hnb : 0 ≤ nb)
    (hH' : P ^ (1 - u') ≤ H') (hb : nb * (H' / (12 * k)) ^ 2 ≤ Ct * P * Real.log P ^ 4) :
    nb * (2 * P ^ (1 - u)) ≤ 288 * k ^ 2 * Ct * P ^ (2 * u' - u) * Real.log P ^ 4 := by
  have hA0 : 0 < P ^ (1 - u') := rpow_pos_of_pos hP _
  have hA2 : 0 < (P ^ (1 - u')) ^ 2 := by positivity
  have hnbA : nb * (P ^ (1 - u')) ^ 2 ≤ 144 * k ^ 2 * (Ct * P * Real.log P ^ 4) := by
    have h1 : (P ^ (1 - u')) ^ 2 ≤ H' ^ 2 := pow_le_pow_left₀ hA0.le hH' 2
    have h2 : nb * H' ^ 2 = 144 * k ^ 2 * (nb * (H' / (12 * k)) ^ 2) := by
      field_simp
      ring
    calc nb * (P ^ (1 - u')) ^ 2 ≤ nb * H' ^ 2 := mul_le_mul_of_nonneg_left h1 hnb
      _ = 144 * k ^ 2 * (nb * (H' / (12 * k)) ^ 2) := h2
      _ ≤ 144 * k ^ 2 * (Ct * P * Real.log P ^ 4) := mul_le_mul_of_nonneg_left hb (by positivity)
  have e : P * P ^ (1 - u) = P ^ (2 * u' - u) * (P ^ (1 - u')) ^ 2 := by
    have e1 : P * P ^ (1 - u) = P ^ (1 + (1 - u)) := by rw [rpow_add hP, rpow_one]
    rw [e1, ← rpow_natCast (P ^ (1 - u')) 2, ← rpow_mul hP.le, ← rpow_add hP]
    congr 1
    push_cast
    ring
  have hm : nb * (2 * P ^ (1 - u)) * (P ^ (1 - u')) ^ 2 ≤
      288 * k ^ 2 * Ct * P ^ (2 * u' - u) * Real.log P ^ 4 * (P ^ (1 - u')) ^ 2 := by
    calc nb * (2 * P ^ (1 - u)) * (P ^ (1 - u')) ^ 2
        = 2 * P ^ (1 - u) * (nb * (P ^ (1 - u')) ^ 2) := by ring
      _ ≤ 2 * P ^ (1 - u) * (144 * k ^ 2 * (Ct * P * Real.log P ^ 4)) :=
          mul_le_mul_of_nonneg_left hnbA (by positivity)
      _ = 288 * k ^ 2 * Ct * Real.log P ^ 4 * (P * P ^ (1 - u)) := by ring
      _ = _ := by rw [e]; ring
  exact le_of_mul_le_mul_right hm hA2

end Selberg.Radial
