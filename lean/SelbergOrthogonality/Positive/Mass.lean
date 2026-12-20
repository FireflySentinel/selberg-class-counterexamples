module

public import SelbergDefinitions.Positive.Mass
public import SelbergOrthogonality.Positive.Signed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral

namespace Selberg.Positive

theorem SM.K_nonneg {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) : 0 ≤ K := by
  have := (abs_nonneg _).trans (h.dens1 1 le_rfl)
  simpa using this

theorem SM.coef' {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (n : ℕ) (hn : 1 ≤ n) :
    |c n| ≤ K * (n : ℝ) ^ (1/100 : ℝ) := by
  refine (h.coef n).trans (mul_le_mul_of_nonneg_left ?_ h.K_nonneg)
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h.eps_le

theorem SM.dens1' {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (m : ℝ) (hm : 1 ≤ m) :
    |ρ m| ≤ K * m ^ (1/100 : ℝ) := by
  refine (h.dens1 m hm).trans (mul_le_mul_of_nonneg_left ?_ h.K_nonneg)
  exact rpow_le_rpow_of_exponent_le hm h.eps_le

theorem card_Ioc_floor_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor hab)]
  have h1 := Nat.floor_le (ha.trans hab)
  have h2 := Nat.lt_floor_add_one a
  linarith

theorem sInt_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun m => ρ m * φ m) volume a b)
    (hψ : IntervalIntegrable (fun m => ρ m * ψ m) volume a b) :
    sInt c ρ a b (fun m => φ m + ψ m) = sInt c ρ a b φ + sInt c ρ a b ψ := by
  unfold sInt
  simp only [mul_add]
  rw [intervalIntegral.integral_add hφ hψ, sum_add_distrib]
  ring

theorem sInt_sub {c : ℕ → ℝ} {ρ : ℝ → ℝ} {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun m => ρ m * φ m) volume a b)
    (hψ : IntervalIntegrable (fun m => ρ m * ψ m) volume a b) :
    sInt c ρ a b (fun m => φ m - ψ m) = sInt c ρ a b φ - sInt c ρ a b ψ := by
  unfold sInt
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub hφ hψ, sum_sub_distrib]
  ring

theorem sInt_const_mul (c : ℕ → ℝ) (ρ : ℝ → ℝ) (a b k : ℝ) (φ : ℝ → ℝ) :
    sInt c ρ a b (fun m => k * φ m) = k * sInt c ρ a b φ := by
  unfold sInt
  have : ∀ m, ρ m * (k * φ m) = k * (ρ m * φ m) := fun m => by ring
  simp only [this, intervalIntegral.integral_const_mul]
  rw [mul_sub, mul_sum]
  congr 1
  exact sum_congr rfl fun n _ => by ring

theorem sInt_neg (c : ℕ → ℝ) (ρ : ℝ → ℝ) (a b : ℝ) (φ : ℝ → ℝ) :
    sInt c ρ a b (fun m => -φ m) = -sInt c ρ a b φ := by
  have := sInt_const_mul c ρ a b (-1) φ
  simpa using this

theorem sInt_sum {c : ℕ → ℝ} {ρ : ℝ → ℝ} {a b : ℝ} {ι : Type*} (s : Finset ι) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i ∈ s, IntervalIntegrable (fun m => ρ m * φ i m) volume a b) :
    sInt c ρ a b (fun m => ∑ i ∈ s, φ i m) = ∑ i ∈ s, sInt c ρ a b (φ i) := by
  unfold sInt
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum hφ, sum_comm, ← sum_sub_distrib]

theorem sInt_congr {c : ℕ → ℝ} {ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {φ ψ : ℝ → ℝ}
    (h : ∀ m, a < m → m ≤ b → φ m = ψ m) : sInt c ρ a b φ = sInt c ρ a b ψ := by
  unfold sInt
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have ha : a < n := by
      rcases lt_or_ge a 0 with h0 | h0
      · exact lt_of_lt_of_le h0 (Nat.cast_nonneg n)
      · exact (Nat.floor_lt h0).mp hn.1
    have hb : (n : ℝ) ≤ b := by
      have h0 : 0 ≤ b := by
        rcases lt_or_ge b 0 with h0 | h0
        · exfalso
          have : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        · exact h0
      exact (Nat.le_floor_iff h0).mp hn.2
    rw [h n ha hb]
  · refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun m hm => ?_
    rw [Set.uIoc_of_le hab] at hm
    rw [h m hm.1 hm.2]

theorem abs_sInt_le_abs {c : ℕ → ℝ} {ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {φ G : ℝ → ℝ}
    (_hφ : IntervalIntegrable (fun m => ρ m * φ m) volume a b)
    (hG : IntervalIntegrable (fun m => |ρ m| * G m) volume a b)
    (hφG : ∀ m, a < m → m ≤ b → |φ m| ≤ G m) :
    |sInt c ρ a b φ| ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, |c n| * G n + ∫ m in a..b, |ρ m| * G m := by
  unfold sInt
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    rw [abs_mul]
    rw [Finset.mem_Ioc] at hn
    have ha : a < n := by
      rcases lt_or_ge a 0 with h0 | h0
      · exact lt_of_lt_of_le h0 (Nat.cast_nonneg n)
      · exact (Nat.floor_lt h0).mp hn.1
    have hb : (n : ℝ) ≤ b := by
      have h0 : 0 ≤ b := by
        rcases lt_or_ge b 0 with h0 | h0
        · exfalso
          have : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        · exact h0
      exact (Nat.le_floor_iff h0).mp hn.2
    exact mul_le_mul_of_nonneg_left (hφG n ha hb) (abs_nonneg _)
  · rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hG
    refine Filter.Eventually.of_forall fun m hm => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hφG m hm.1 hm.2) (abs_nonneg _)

theorem intInt_of_bound {ρ : ℝ → ℝ} {β K : ℝ} (hρ : ContinuousOn ρ (Set.Ioi 0))
    (h0 : ∀ m : ℝ, 0 < m → m ≤ 1 → |ρ m| ≤ K * m ^ (-β))
    (h1 : ∀ m : ℝ, 1 ≤ m → |ρ m| ≤ K * m ^ (1/100 : ℝ))
    {s C : ℝ} (hs0 : 0 ≤ s) (hs : s + β < 1) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Ioi 0))
    (hφb : ∀ m : ℝ, 0 < m → |φ m| ≤ C * m ^ (-s)) {P : ℝ} (hP : 0 ≤ P) :
    IntervalIntegrable (fun m => ρ m * φ m) volume 0 P := by
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (h1 1 le_rfl)
    simpa using this
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hφb 1 one_pos)
    simpa using this
  have hcont : ContinuousOn (fun m => ρ m * φ m) (Set.Ioi 0) := hρ.mul hφc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP]
  have hmeas : AEStronglyMeasurable (fun m => ρ m * φ m) (volume.restrict (Set.Ioc 0 P)) :=
    (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  set D : ℝ := K * C * (max 1 P) ^ (1/100 : ℝ)
  have hbound : ∀ m ∈ Set.Ioc (0:ℝ) P, ‖ρ m * φ m‖ ≤ D * m ^ (-(s + β)) + D := by
    intro m hm
    have hm0 : 0 < m := hm.1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hφm := hφb m hm0
    have hD0 : 0 ≤ D := by positivity
    rcases le_or_gt m 1 with hm1 | hm1
    · have hρm := h0 m hm0 hm1
      have hmax : 1 ≤ (max 1 P) ^ (1/100 : ℝ) := one_le_rpow (le_max_left _ _) (by norm_num)
      calc |ρ m| * |φ m| ≤ (K * m ^ (-β)) * (C * m ^ (-s)) :=
            mul_le_mul hρm hφm (abs_nonneg _) (by positivity)
        _ = K * C * m ^ (-(s + β)) := by
            rw [neg_add, rpow_add hm0]; ring
        _ ≤ D * m ^ (-(s + β)) := by
            unfold D
            have : 0 ≤ K * C * m ^ (-(s + β)) := by positivity
            nlinarith [rpow_nonneg hm0.le (-(s + β))]
        _ ≤ D * m ^ (-(s + β)) + D := by linarith
    · have hρm := h1 m hm1.le
      have hms : m ^ (-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hm1.le (by linarith)
      have hmP : m ^ (1/100 : ℝ) ≤ (max 1 P) ^ (1/100 : ℝ) :=
        rpow_le_rpow hm0.le (hm.2.trans (le_max_right _ _)) (by norm_num)
      calc |ρ m| * |φ m| ≤ (K * m ^ (1/100 : ℝ)) * (C * 1) := by
            refine mul_le_mul hρm (hφm.trans ?_) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hms hC
        _ ≤ D := by
            unfold D
            rw [mul_one]
            have : K * m ^ (1/100 : ℝ) * C = K * C * m ^ (1/100 : ℝ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hmP (by positivity)
        _ ≤ D * m ^ (-(s + β)) + D := by
            have : 0 ≤ D * m ^ (-(s + β)) := by positivity
            linarith
  have hint : IntegrableOn (fun m : ℝ => D * m ^ (-(s + β)) + D) (Set.Ioc 0 P) := by
    refine Integrable.add ?_ (integrableOn_const (by simp))
    refine Integrable.const_mul ?_ D
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  exact hint.mono' hmeas ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall hbound))

theorem SM.intInt {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    {s C : ℝ} (hs0 : 0 ≤ s) (hs : s + β < 1) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Ioi 0))
    (hφb : ∀ m : ℝ, 0 < m → |φ m| ≤ C * m ^ (-s)) {P : ℝ} (hP : 0 ≤ P) :
    IntervalIntegrable (fun m => ρ m * φ m) volume 0 P :=
  intInt_of_bound h.cont h.dens0 h.dens1' hs0 hs hφc hφb hP

theorem SM.absInt {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    {s C : ℝ} (hs0 : 0 ≤ s) (hs : s + β < 1) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Ioi 0))
    (hφb : ∀ m : ℝ, 0 < m → |φ m| ≤ C * m ^ (-s)) {P : ℝ} (hP : 0 ≤ P) :
    IntervalIntegrable (fun m => |ρ m| * φ m) volume 0 P :=
  intInt_of_bound (ρ := fun m => |ρ m|) h.cont.abs (fun m h1 h2 => by rw [abs_abs]; exact h.dens0 m h1 h2)
    (fun m h1 => by rw [abs_abs]; exact h.dens1' m h1) hs0 hs hφc hφb hP

theorem integral_rpow_zero_one {r : ℝ} (hr : -1 < r) : ∫ m in (0:ℝ)..1, m ^ r = 1 / (r + 1) := by
  rw [integral_rpow (Or.inl hr)]
  rw [zero_rpow (by linarith), one_rpow]
  ring

theorem SM.mass0 {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s + β < 1) {P : ℝ} (hP : 1 ≤ P) :
    ∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-s) + ∫ m in (0:ℝ)..P, |ρ m| * m ^ (-s) ≤
      K * (2 + 1 / (1 - β - s)) * P ^ (1 + 1/100 : ℝ) := by
  have hK := h.K_nonneg
  have hP0 : 0 < P := by linarith
  have hPp : P ^ (1 + 1/100 : ℝ) = P * P ^ (1/100 : ℝ) := by
    rw [rpow_add hP0, rpow_one]
  have hP1 : 1 ≤ P ^ (1 + 1/100 : ℝ) := one_le_rpow hP (by norm_num)
  have hsum : ∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-s) ≤ K * P ^ (1 + 1/100 : ℝ) := by
    have hb : ∀ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-s) ≤ K * P ^ (1/100 : ℝ) := by
      intro n hn
      rw [Nat.floor_zero, Finset.mem_Ioc] at hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn.1
      have hnP : (n:ℝ) ≤ P := (Nat.le_floor_iff hP0.le).mp hn.2
      calc |c n| * (n:ℝ) ^ (-s) ≤ (K * (n:ℝ) ^ (1/100 : ℝ)) * 1 :=
            mul_le_mul (h.coef' n (by exact_mod_cast hn1)) (rpow_le_one_of_one_le_of_nonpos hn1 (by linarith))
              (by positivity) (by positivity)
        _ ≤ K * P ^ (1/100 : ℝ) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) hnP (by norm_num)) hK
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc := card_Ioc_floor_le le_rfl hP0.le
    rw [Nat.floor_zero] at hc ⊢
    have hc' : ((Finset.Ioc 0 ⌊P⌋₊).card : ℝ) ≤ P := by
      rw [Nat.card_Ioc, Nat.sub_zero]
      exact Nat.floor_le hP0.le
    rw [hPp]
    have : 0 ≤ K * P ^ (1/100 : ℝ) := by positivity
    nlinarith
  have hcont : ContinuousOn (fun m : ℝ => m ^ (-s)) (Set.Ioi 0) :=
    fun m hm => (continuousAt_rpow_const m (-s) (Or.inl (ne_of_gt hm))).continuousWithinAt
  have hbd : ∀ m : ℝ, 0 < m → |m ^ (-s)| ≤ 1 * m ^ (-s) := fun m hm => by
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hI : ∀ Y, 0 ≤ Y → IntervalIntegrable (fun m => |ρ m| * m ^ (-s)) volume 0 Y :=
    fun Y hY => h.absInt hs0 hs hcont hbd hY
  have hI1P : IntervalIntegrable (fun m => |ρ m| * m ^ (-s)) volume 1 P :=
    (hI P hP0.le).mono_set (by
      rw [Set.uIcc_of_le hP, Set.uIcc_of_le hP0.le]
      exact Set.Icc_subset_Icc_left zero_le_one)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 1 zero_le_one) hI1P]
  have hA : ∫ m in (0:ℝ)..1, |ρ m| * m ^ (-s) ≤ K * (1 / (1 - β - s)) := by
    have hr : -1 < -(β + s) := by linarith
    have hint : IntervalIntegrable (fun m : ℝ => K * m ^ (-(β + s))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' hr).const_mul K
    calc ∫ m in (0:ℝ)..1, |ρ m| * m ^ (-s) ≤ ∫ m in (0:ℝ)..1, K * m ^ (-(β + s)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hI 1 zero_le_one) hint ?_
          intro m hm
          have hm0 : 0 < m := hm.1
          calc |ρ m| * m ^ (-s) ≤ (K * m ^ (-β)) * m ^ (-s) :=
                mul_le_mul_of_nonneg_right (h.dens0 m hm0 hm.2.le) (by positivity)
            _ = K * m ^ (-(β + s)) := by rw [neg_add, rpow_add hm0]; ring
      _ = K * (1 / (1 - β - s)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow_zero_one hr]
          congr 2
          ring
  have hB : ∫ m in (1:ℝ)..P, |ρ m| * m ^ (-s) ≤ K * P ^ (1 + 1/100 : ℝ) := by
    calc ∫ m in (1:ℝ)..P, |ρ m| * m ^ (-s) ≤ ∫ m in (1:ℝ)..P, K * P ^ (1/100 : ℝ) := by
          refine intervalIntegral.integral_mono_on hP hI1P intervalIntegrable_const ?_
          intro m hm
          have hm1 : 1 ≤ m := hm.1
          calc |ρ m| * m ^ (-s) ≤ (K * m ^ (1/100 : ℝ)) * 1 :=
                mul_le_mul (h.dens1' m hm1) (rpow_le_one_of_one_le_of_nonpos hm1 (by linarith))
                  (by positivity) (by positivity)
            _ ≤ K * P ^ (1/100 : ℝ) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) hm.2 (by norm_num)) hK
      _ = (P - 1) * (K * P ^ (1/100 : ℝ)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ K * P ^ (1 + 1/100 : ℝ) := by
          rw [hPp]
          have : 0 ≤ K * P ^ (1/100 : ℝ) := by positivity
          nlinarith
  have hbs : 0 ≤ 1 / (1 - β - s) := by
    have : 0 < 1 - β - s := by linarith
    positivity
  calc _ ≤ K * P ^ (1 + 1/100 : ℝ) + (K * (1 / (1 - β - s)) + K * P ^ (1 + 1/100 : ℝ)) := by
        linarith
    _ ≤ K * (2 + 1 / (1 - β - s)) * P ^ (1 + 1/100 : ℝ) := by
        have : K * (1 / (1 - β - s)) ≤ K * (1 / (1 - β - s)) * P ^ (1 + 1/100 : ℝ) := by
          have : 0 ≤ K * (1 / (1 - β - s)) := by positivity
          nlinarith
        nlinarith

end Selberg.Positive
