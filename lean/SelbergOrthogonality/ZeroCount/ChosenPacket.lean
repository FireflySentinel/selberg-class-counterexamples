module

public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Complex Filter Topology Set Finset
open Selberg.RadialEuler

namespace Selberg.ZeroCount

theorem summable_exp_neg_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) ∧
      ∑' n : ℤ, Real.exp (-(c * |(n : ℝ)|)) ≤ 2 / (1 - Real.exp (-c)) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have e1 : ∀ n : ℕ, Real.exp (-(c * |((n : ℤ) : ℝ)|)) = Real.exp (-c) ^ n := by
    intro n
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]
    congr 1
    ring
  have e2 : ∀ n : ℕ, Real.exp (-(c * |((-((n : ℤ) + 1) : ℤ) : ℝ)|)) =
      Real.exp (-c) * Real.exp (-c) ^ n := by
    intro n
    rw [show ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) by push_cast; ring, abs_neg,
      abs_of_nonneg (by positivity), ← pow_succ', ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs1 : Summable fun n : ℕ => Real.exp (-(c * |((n : ℤ) : ℝ)|)) := by
    simp_rw [e1]; exact summable_geometric_of_lt_one hr0 hr1
  have hs2 : Summable fun n : ℕ => Real.exp (-(c * |((-((n : ℤ) + 1) : ℤ) : ℝ)|)) := by
    simp_rw [e2]; exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine ⟨Summable.of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) hs1 hs2,
    ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) hs1 hs2]
  simp_rw [e1, e2]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 0 < 1 - Real.exp (-c) := by linarith
  rw [show (1 - Real.exp (-c))⁻¹ + Real.exp (-c) * (1 - Real.exp (-c))⁻¹ =
    (1 + Real.exp (-c)) / (1 - Real.exp (-c)) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) h1r.le

theorem summable_exp_shift {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Summable (fun j : ℤ => Real.exp (-(c * |x - j|))) ∧
      ∑' j : ℤ, Real.exp (-(c * |x - j|)) ≤ 2 * Real.exp c / (1 - Real.exp (-c)) := by
  obtain ⟨hs, ht⟩ := summable_exp_neg_int hc
  have h0 : 0 ≤ x - ⌊x⌋ := sub_nonneg.mpr (Int.floor_le x)
  have h1 : x - ⌊x⌋ < 1 := by linarith [Int.lt_floor_add_one x]
  have hb : ∀ n : ℤ, Real.exp (-(c * |x - ((n + ⌊x⌋ : ℤ) : ℝ)|)) ≤
      Real.exp c * Real.exp (-(c * |(n : ℝ)|)) := by
    intro n
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn : |(n : ℝ)| ≤ |x - ((n + ⌊x⌋ : ℤ) : ℝ)| + 1 := by
      push_cast
      have ha := le_abs_self (x - ((n : ℝ) + ⌊x⌋))
      have hb' := neg_abs_le (x - ((n : ℝ) + ⌊x⌋))
      rw [abs_le]
      constructor <;> linarith
    have := mul_le_mul_of_nonneg_left hn hc.le
    linarith
  have hg : Summable fun n : ℤ => Real.exp (-(c * |x - ((n + ⌊x⌋ : ℤ) : ℝ)|)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hb (hs.mul_left _)
  have hf : Summable (fun j : ℤ => Real.exp (-(c * |x - j|))) :=
    (Equiv.addRight ⌊x⌋).summable_iff.mp hg
  refine ⟨hf, ?_⟩
  rw [← (Equiv.addRight ⌊x⌋).tsum_eq]
  calc ∑' n : ℤ, Real.exp (-(c * |x - ((Equiv.addRight ⌊x⌋ n : ℤ) : ℝ)|))
        ≤ ∑' n : ℤ, Real.exp c * Real.exp (-(c * |(n : ℝ)|)) :=
          hg.tsum_le_tsum hb (hs.mul_left _)
    _ = Real.exp c * ∑' n : ℤ, Real.exp (-(c * |(n : ℝ)|)) := tsum_mul_left
    _ ≤ Real.exp c * (2 / (1 - Real.exp (-c))) :=
          mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = 2 * Real.exp c / (1 - Real.exp (-c)) := by ring

theorem natAbs_cast_real (j : ℤ) : (j.natAbs : ℝ) = |(j : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem mem_dyadicRange_of {j : ℤ} {i : ℕ} (h1 : (2 : ℝ) ^ i ≤ 1 + |(j : ℝ)|)
    (h2 : 1 + |(j : ℝ)| < 2 * (2 : ℝ) ^ i) : j ∈ dyadicRange ((2 : ℝ) ^ i) := by
  unfold dyadicRange
  rw [Finset.mem_filter, Finset.mem_Icc]
  have hc := Int.le_ceil (2 * (2 : ℝ) ^ i)
  have ha := le_abs_self (j : ℝ)
  have hb := neg_abs_le (j : ℝ)
  refine ⟨⟨?_, ?_⟩, h1, h2⟩
  · have : ((-⌈2 * (2 : ℝ) ^ i⌉ : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (j : ℝ) ≤ ((⌈2 * (2 : ℝ) ^ i⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

theorem dd_le_sqrt {dd : ℤ → ℝ} {A η : ℝ} (hdd0 : ∀ j, 0 ≤ dd j) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hsumd : ∀ i : ℕ, ∑ j ∈ dyadicRange (2 ^ i), dd j ≤ A * (2 ^ i : ℝ) ^ (1 / 2 - η)) (j : ℤ) :
    dd j ≤ A * Real.sqrt (1 + |(j : ℝ)|) := by
  set n := 1 + j.natAbs with hn
  have hn0 : n ≠ 0 := by omega
  have hp1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hp2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnR : (n : ℝ) = 1 + |(j : ℝ)| := by rw [hn]; push_cast; rw [natAbs_cast_real]
  have hr1 : (2 : ℝ) ^ Nat.log 2 n ≤ 1 + |(j : ℝ)| := by rw [← hnR]; exact_mod_cast hp1
  have hr2 : 1 + |(j : ℝ)| < 2 * (2 : ℝ) ^ Nat.log 2 n := by
    rw [← hnR, ← pow_succ']; exact_mod_cast hp2
  have hmem := mem_dyadicRange_of hr1 hr2
  have hle := Finset.single_le_sum (fun i _ => hdd0 i) hmem
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 n := one_le_pow₀ (by norm_num)
  have h3 : ((2 : ℝ) ^ Nat.log 2 n) ^ (1 / 2 - η) ≤ Real.sqrt (1 + |(j : ℝ)|) := by
    calc ((2 : ℝ) ^ Nat.log 2 n) ^ (1 / 2 - η) ≤ ((2 : ℝ) ^ Nat.log 2 n) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = Real.sqrt ((2 : ℝ) ^ Nat.log 2 n) := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (1 + |(j : ℝ)|) := Real.sqrt_le_sqrt hr1
  calc dd j ≤ _ := hle
    _ ≤ _ := hsumd _
    _ ≤ A * Real.sqrt (1 + |(j : ℝ)|) := mul_le_mul_of_nonneg_left h3 hA

theorem sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

theorem dd_exp_far {dd : ℤ → ℝ} {A η : ℝ} (hdd0 : ∀ j, 0 ≤ dd j) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hsumd : ∀ i : ℕ, ∑ j ∈ dyadicRange (2 ^ i), dd j ≤ A * (2 ^ i : ℝ) ^ (1 / 2 - η))
    (y : ℝ) {M : ℝ} (j : ℤ) (hM : M ≤ |y - j|) :
    dd j * Real.exp (-|y - j|) ≤
      A * Real.sqrt (1 + |y|) * Real.exp (-(M / 4)) * Real.exp (-(1 / 4 * |y - j|)) := by
  have h1 := dd_le_sqrt hdd0 hA hη hsumd j
  have h2 : 1 + |(j : ℝ)| ≤ (1 + |y|) * Real.exp |y - j| := by
    have e1 : |(j : ℝ)| ≤ |y| + |y - j| := by
      have := abs_sub_abs_le_abs_sub (j : ℝ) y
      rw [abs_sub_comm (j : ℝ) y] at this
      linarith
    have e2 := Real.add_one_le_exp |y - j|
    have e3 : 0 ≤ |y| * |y - j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [abs_nonneg y]
  have h3 : Real.sqrt (1 + |(j : ℝ)|) ≤ Real.sqrt (1 + |y|) * Real.exp (|y - j| / 2) := by
    rw [← sqrt_exp_half, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h2
  have h4 : dd j ≤ A * (Real.sqrt (1 + |y|) * Real.exp (|y - j| / 2)) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 hA)
  have h5 : Real.exp (|y - j| / 2) * Real.exp (-|y - j|) =
      Real.exp (-(|y - j| / 4)) * Real.exp (-(1 / 4 * |y - j|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h6 : Real.exp (-(|y - j| / 4)) ≤ Real.exp (-(M / 4)) := Real.exp_le_exp.mpr (by linarith)
  calc dd j * Real.exp (-|y - j|) ≤
        A * (Real.sqrt (1 + |y|) * Real.exp (|y - j| / 2)) * Real.exp (-|y - j|) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = A * Real.sqrt (1 + |y|) * (Real.exp (-(|y - j| / 4)) * Real.exp (-(1 / 4 * |y - j|))) := by
        rw [← h5]; ring
    _ ≤ A * Real.sqrt (1 + |y|) * (Real.exp (-(M / 4)) * Real.exp (-(1 / 4 * |y - j|))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = _ := by ring

theorem norm_pY_disc (j y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5)
    (hs : |s.im - y| ≤ 1) : ‖pY j s‖ ≤ 4 * Real.exp 1 * Real.exp (-|y - j|) := by
  have hp := norm_pY_le j h0 h1
  have : -|s.im - j| ≤ 1 + -|y - j| := by
    have := abs_sub_le y s.im j
    rw [abs_sub_comm y s.im] at this
    linarith
  calc ‖pY j s‖ ≤ 4 * Real.exp (-|s.im - j|) := hp
    _ ≤ 4 * Real.exp (1 + -|y - j|) := by gcongr
    _ = 4 * Real.exp 1 * Real.exp (-|y - j|) := by rw [Real.exp_add]; ring

def cQ : ℝ := 2 * Real.exp (1 / 4) / (1 - Real.exp (-(1 / 4)))

theorem cQ_nonneg : 0 ≤ cQ := by
  unfold cQ
  have : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have := Real.exp_pos (1 / 4)
  apply div_nonneg (by positivity) (by linarith)

theorem norm_zPacket_le {dd : ℤ → ℝ} {A η : ℝ} (hdd0 : ∀ j, 0 ≤ dd j) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hsumd : ∀ i : ℕ, ∑ j ∈ dyadicRange (2 ^ i), dd j ≤ A * (2 ^ i : ℝ) ^ (1 / 2 - η))
    (S : Finset ℤ) {y M : ℝ} (hM : ∀ j ∉ S, M ≤ |y - j|) {s : ℂ} (h0 : -2 / 5 ≤ s.re)
    (h1 : s.re ≤ 7 / 5) (hs : |s.im - y| ≤ 1) :
    ‖zPacket dd s‖ ≤ 4 * Real.exp 1 * (∑ j ∈ S, dd j * Real.exp (-|y - j|) +
      A * Real.sqrt (1 + |y|) * Real.exp (-(M / 4)) * cQ) := by
  set K := A * Real.sqrt (1 + |y|) * Real.exp (-(M / 4)) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨hsum, htsum⟩ := summable_exp_shift (c := 1 / 4) (by norm_num) y
  have hnear : HasSum (fun j : ℤ => if j ∈ S then dd j * Real.exp (-|y - j|) else 0)
      (∑ j ∈ S, dd j * Real.exp (-|y - j|)) := by
    have h0' : HasSum (fun j : ℤ => if j ∈ S then dd j * Real.exp (-|y - j|) else 0)
        (∑ j ∈ S, if j ∈ S then dd j * Real.exp (-|y - j|) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => ite_eq_right hj)
    rwa [Finset.sum_congr rfl (fun j hj => ite_eq_left hj)] at h0'
  have hall := ((hnear.add (hsum.hasSum.mul_left K)).mul_left (4 * Real.exp 1))
  have hb := tsum_of_norm_bounded hall (f := fun j : ℤ => (dd j : ℂ) * pY j s) (fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdd0 j)]
    have hp := norm_pY_disc j y h0 h1 hs
    have hpe : dd j * ‖pY j s‖ ≤ 4 * Real.exp 1 * (dd j * Real.exp (-|y - j|)) := by
      calc dd j * ‖pY j s‖ ≤ dd j * (4 * Real.exp 1 * Real.exp (-|y - j|)) :=
            mul_le_mul_of_nonneg_left hp (hdd0 j)
        _ = _ := by ring
    have hk : 0 ≤ K * Real.exp (-(1 / 4 * |y - j|)) := mul_nonneg hK0 (Real.exp_pos _).le
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      nlinarith [Real.exp_pos 1]
    · rw [ite_eq_right hj]
      have := dd_exp_far hdd0 hA hη hsumd y j (hM j hj)
      rw [← hK] at this
      nlinarith [Real.exp_pos 1])
  have hcq : ∑' j : ℤ, Real.exp (-(1 / 4 * |y - j|)) ≤ cQ := htsum
  calc ‖zPacket dd s‖ ≤ _ := hb
    _ ≤ 4 * Real.exp 1 * (∑ j ∈ S, dd j * Real.exp (-|y - j|) + K * cQ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_left hcq hK0
        linarith

theorem sum_exp_side {ι : Type*} (S : Finset ι) (v : ι → ℝ) (hv : ∀ u ∈ S, 0 ≤ v u)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → 1 ≤ |v u - v u'|) :
    ∑ u ∈ S, Real.exp (-v u) ≤ 1 / (1 - Real.exp (-1)) := by
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hinj : Set.InjOn (fun u => ⌊v u⌋₊) S := by
    intro u hu u' hu' he
    by_contra hne
    have h := hsep u hu u' hu' hne
    have a1 := Nat.floor_le (hv u hu)
    have a2 := Nat.lt_floor_add_one (v u)
    have b1 := Nat.floor_le (hv u' hu')
    have b2 := Nat.lt_floor_add_one (v u')
    simp only at he
    rw [he] at a1 a2
    have : |v u - v u'| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hpt : ∀ u ∈ S, Real.exp (-v u) ≤ Real.exp (-1) ^ ⌊v u⌋₊ := by
    intro u hu
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := Nat.floor_le (hv u hu)
    linarith
  calc ∑ u ∈ S, Real.exp (-v u) ≤ ∑ u ∈ S, Real.exp (-1) ^ ⌊v u⌋₊ := Finset.sum_le_sum hpt
    _ = ∑ n ∈ S.image (fun u => ⌊v u⌋₊), Real.exp (-1) ^ n := (Finset.sum_image hinj).symm
    _ ≤ ∑' n : ℕ, Real.exp (-1) ^ n :=
        Summable.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n) (summable_geometric_of_lt_one hr0 hr1)
    _ = 1 / (1 - Real.exp (-1)) := by rw [tsum_geometric_of_lt_one hr0 hr1, one_div]

theorem sum_exp_sep {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → 1 ≤ |t u - t u'|) (x : ℝ) :
    ∑ u ∈ S, Real.exp (-|t u - x|) ≤ 2 / (1 - Real.exp (-1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => x ≤ t u)]
  have h1 : ∑ u ∈ S.filter (fun u => x ≤ t u), Real.exp (-|t u - x|) ≤
      1 / (1 - Real.exp (-1)) := by
    rw [Finset.sum_congr rfl (fun u hu => by
      rw [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hu).2)])]
    apply sum_exp_side _ (fun u => t u - x)
    · intro u hu; exact sub_nonneg.mpr (Finset.mem_filter.mp hu).2
    · intro u hu u' hu' hne
      have := hsep u (Finset.mem_filter.mp hu).1 u' (Finset.mem_filter.mp hu').1 hne
      simp only [sub_sub_sub_cancel_right]; exact this
  have h2 : ∑ u ∈ S.filter (fun u => ¬ x ≤ t u), Real.exp (-|t u - x|) ≤
      1 / (1 - Real.exp (-1)) := by
    rw [Finset.sum_congr rfl (fun u hu => by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [not_le.mp (Finset.mem_filter.mp hu).2])])]
    apply sum_exp_side _ (fun u => x - t u)
    · intro u hu; linarith [not_le.mp (Finset.mem_filter.mp hu).2]
    · intro u hu u' hu' hne
      have := hsep u (Finset.mem_filter.mp hu).1 u' (Finset.mem_filter.mp hu').1 hne
      simp only [sub_sub_sub_cancel_left]; rw [abs_sub_comm]; exact this
  have : 2 / (1 - Real.exp (-1)) = 1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) := by ring
  linarith

end Selberg.ZeroCount
