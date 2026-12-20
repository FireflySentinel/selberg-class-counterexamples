module

public import SelbergOrthogonality.Positive.Interp
public import SelbergOrthogonality.Positive.Mass
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
open Real Set Finset Filter MeasureTheory
open scoped Topology

namespace Selberg.Positive

private def primesIoc (L : ℝ) (i : ℕ) : Finset ℕ := (Finset.Ioc ⌊Xs L i⌋₊ ⌊Xs L (i + 1)⌋₊).filter Nat.Prime

private theorem mem_primesIoc {L : ℝ} (hL : 1 ≤ L) {i p : ℕ} :
    p ∈ primesIoc L i ↔ p.Prime ∧ Xs L i < p ∧ (p : ℝ) ≤ Xs L (i + 1) := by
  have h0 : 0 ≤ Xs L i := by linarith [one_le_Xs hL i]
  have h1 : 0 ≤ Xs L (i + 1) := by linarith [one_le_Xs hL (i + 1)]
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc]
  rw [Nat.floor_lt h0, Nat.le_floor_iff h1]
  tauto

def cth (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

theorem sum_cth_Ioc {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, cth n = Chebyshev.theta b - Chebyshev.theta a := by
  have h : ∀ x : ℕ, Chebyshev.theta x = ∑ n ∈ Finset.Ioc 0 x, cth n := by
    intro x
    rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
    rfl
  rw [h, h, eq_sub_iff_add_eq, add_comm, Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]

theorem cumul_cth {X t : ℝ} (_hX : 0 ≤ X) (hXt : X ≤ t) :
    cumul cth (fun _ => 1) X t = (Chebyshev.theta t - t) - (Chebyshev.theta X - X) := by
  unfold cumul
  rw [sum_cth_Ioc (Nat.floor_le_floor hXt), intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h1 : Chebyshev.theta (⌊t⌋₊ : ℝ) = Chebyshev.theta t := by
    simp [Chebyshev.theta]
  have h2 : Chebyshev.theta (⌊X⌋₊ : ℝ) = Chebyshev.theta X := by
    simp [Chebyshev.theta]
  rw [h1, h2]
  ring

private theorem sum_primes_vv_log {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (m : ℕ) {Cθ : ℝ}
    (hθ : ∀ x : ℝ, 1 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * x ^ (51/100 : ℝ)) :
    |∑ p ∈ primesIoc L i, vv L i p ^ m * Real.log p - Hs L i / (m + 1)| ≤
      4 * Cθ * (2 * Xs L i) ^ (51/100 : ℝ) := by
  set X := Xs L i
  set H := Hs L i
  have hX : 1 ≤ X := one_le_Xs hL i
  have hH : 1 ≤ H := one_le_Hs hL i
  have hHX : H ≤ X := Hs_le_Xs hL i
  have hb : Xs L (i + 1) = X + H := Xs_succ L i
  set φ : ℝ → ℝ := fun t => ((t - X) / H) ^ m
  set φ' : ℝ → ℝ := fun t => m * ((t - X) / H) ^ (m - 1) * (1 / H)
  have hφ : ∀ t ∈ Icc X (X + H), HasDerivAt φ (φ' t) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).sub_const X).div_const H
    exact (hasDerivAt_pow m ((t - X) / H)).comp t h1
  have hφc : ContinuousOn φ' (Icc X (X + H)) := by
    unfold φ'; fun_prop
  have hCθ : 0 ≤ Cθ := by
    have := (abs_nonneg _).trans (hθ 1 le_rfl)
    simpa using this
  set S := 2 * Cθ * (2 * X) ^ (51/100 : ℝ)
  have hS : ∀ t ∈ Icc X (X + H), |cumul cth (fun _ => 1) X t| ≤ S := by
    intro t ht
    rw [cumul_cth (X := X) (by linarith) ht.1]
    have h1 := hθ t (by linarith [ht.1])
    have h2 := hθ X hX
    have h3 : Cθ * t ^ (51/100 : ℝ) ≤ Cθ * (2 * X) ^ (51/100 : ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by norm_num)) hCθ
    have h4 : Cθ * X ^ (51/100 : ℝ) ≤ Cθ * (2 * X) ^ (51/100 : ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) (by linarith) (by norm_num)) hCθ
    calc |(Chebyshev.theta t - t) - (Chebyshev.theta X - X)|
        ≤ |Chebyshev.theta t - t| + |Chebyshev.theta X - X| := abs_sub _ _
      _ ≤ S := by unfold S; linarith
  have hsI := abs_sInt_le (c := cth) (ρ := fun _ => 1) continuousOn_const (by linarith) (by linarith)
    hφ hφc hS
  have hφb : |φ (X + H)| = 1 := by
    simp only [φ, add_sub_cancel_left, div_self (by linarith : H ≠ 0), one_pow, abs_one]
  have hvar : ∫ t in X..X + H, |φ' t| ≤ 1 := by
    have heq : ∫ t in X..X + H, |φ' t| = ∫ t in X..X + H, φ' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have : 0 ≤ (t - X) / H := div_nonneg (by linarith [ht.1]) (by linarith)
      exact abs_of_nonneg (by unfold φ'; positivity)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hφ t (by rwa [Set.uIcc_of_le (by linarith)] at ht))
      (hφc.intervalIntegrable_of_Icc (by linarith))]
    simp only [φ, add_sub_cancel_left, sub_self, zero_div, div_self (by linarith : H ≠ 0), one_pow]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [zero_pow h.ne']; norm_num
  have hint : ∫ t in X..X + H, (fun _ => (1:ℝ)) t * φ t = H / (m + 1) := by
    simp only [one_mul, φ]
    rw [intervalIntegral.integral_comp_sub_right (fun t => (t / H) ^ m) X]
    simp only [add_sub_cancel_left, sub_self]
    have : ∫ t in (0:ℝ)..H, (t / H) ^ m = ∫ t in (0:ℝ)..H, (H⁻¹ ^ m) * t ^ m := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [div_eq_mul_inv, mul_pow, mul_comm]
    rw [this, intervalIntegral.integral_const_mul, integral_pow]
    have hH0 : H ≠ 0 := by linarith
    rw [zero_pow (Nat.succ_ne_zero m), sub_zero, pow_succ, inv_pow]
    field_simp
  have hsum : ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊, cth k * φ k =
      ∑ p ∈ primesIoc L i, vv L i p ^ m * Real.log p := by
    rw [primesIoc, hb, Finset.sum_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold cth
    split_ifs <;> simp [φ, vv, X, H, mul_comm]
  have := hsI
  rw [sInt, hsum, hint, hφb] at this
  calc |∑ p ∈ primesIoc L i, vv L i p ^ m * Real.log p - H / (m + 1)| ≤ S * (1 + ∫ t in X..X + H, |φ' t|) :=
        this
    _ ≤ S * (1 + 1) := by
        gcongr
    _ = 4 * Cθ * (2 * X) ^ (51/100 : ℝ) := by unfold S; ring

private theorem card_primesIoc_le' {L : ℝ} (hL : 1 ≤ L) (i : ℕ) :
    ((primesIoc L i).card : ℝ) ≤ 2 * Hs L i := by
  have h0 : 0 ≤ Xs L i := by linarith [one_le_Xs hL i]
  have := card_Ioc_floor_le h0 (Xs_lt_succ hL i).le
  rw [Xs_succ] at this
  have hc : (primesIoc L i).card ≤ (Finset.Ioc ⌊Xs L i⌋₊ ⌊Xs L i + Hs L i⌋₊).card := by
    rw [primesIoc, Xs_succ]; exact Finset.card_filter_le _ _
  have hH := one_le_Hs hL i
  calc ((primesIoc L i).card : ℝ) ≤ (Finset.Ioc ⌊Xs L i⌋₊ ⌊Xs L i + Hs L i⌋₊).card := by
        exact_mod_cast hc
    _ ≤ 2 * Hs L i := by linarith

private theorem gram_entry_bound {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (m : ℕ) {Cθ : ℝ}
    (hθ : ∀ x : ℝ, 1 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * x ^ (51/100 : ℝ)) :
    |Real.log (Xs L i) / Hs L i * (∑ p ∈ primesIoc L i, vv L i p ^ m) - 1 / (m + 1)| ≤
      (8 * Cθ + 2) * Xs L i ^ (-(3/25) : ℝ) := by
  set X := Xs L i
  set H := Hs L i
  have hX : 1 ≤ X := one_le_Xs hL i
  have hH : 1 ≤ H := one_le_Hs hL i
  have hHX : H ≤ X := Hs_le_Xs hL i
  have hCθ : 0 ≤ Cθ := by
    have := (abs_nonneg _).trans (hθ 1 le_rfl)
    simpa using this
  have hT := sum_primes_vv_log hL i m hθ
  set T := ∑ p ∈ primesIoc L i, vv L i p ^ m * Real.log p
  set Sm := ∑ p ∈ primesIoc L i, vv L i p ^ m
  have hdiff : |T - Real.log X * Sm| ≤ 2 * H * (H / X) := by
    have : T - Real.log X * Sm = ∑ p ∈ primesIoc L i, vv L i p ^ m * (Real.log p - Real.log X) := by
      simp only [T, Sm, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => by ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ p ∈ primesIoc L i, |vv L i p ^ m * (Real.log p - Real.log X)| ≤ H / X := by
      intro p hp
      obtain ⟨_, hp1, hp2⟩ := (mem_primesIoc hL).mp hp
      have hv := vv_mem hL hp1.le hp2
      rw [Xs_succ] at hp2
      have hXp : 0 < X := by linarith
      have hlp : 0 ≤ Real.log p - Real.log X := by
        have := Real.log_le_log hXp hp1.le
        linarith
      have hlp' : Real.log p - Real.log X ≤ H / X := by
        rw [← Real.log_div (ne_of_gt (by linarith : (0:ℝ) < p)) hXp.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hXp)).trans ?_
        rw [div_sub_one hXp.ne', div_le_div_iff_of_pos_right hXp]
        linarith
      rw [abs_mul, abs_pow, abs_of_nonneg hv.1, abs_of_nonneg hlp]
      calc vv L i p ^ m * (Real.log p - Real.log X) ≤ 1 * (H / X) :=
            mul_le_mul (pow_le_one₀ hv.1 hv.2) hlp' hlp zero_le_one
        _ = H / X := one_mul _
    calc ∑ p ∈ primesIoc L i, |vv L i p ^ m * (Real.log p - Real.log X)|
        ≤ ∑ p ∈ primesIoc L i, H / X := sum_le_sum hb
      _ = (primesIoc L i).card * (H / X) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * H * (H / X) := by
          gcongr
          exact card_primesIoc_le' hL i
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := by linarith
  have key : Real.log X / H * Sm - 1 / (m + 1) = (T - H / (m + 1)) / H - (T - Real.log X * Sm) / H := by
    field_simp
    ring
  rw [key]
  have hHr : H = X ^ ex88 := rfl
  have e1 : (2 * X) ^ (51/100 : ℝ) / H ≤ 2 * X ^ (-(3/25) : ℝ) := by
    rw [hHr, mul_rpow (by norm_num) hXpos.le, div_le_iff₀ (by positivity), mul_assoc,
      ← rpow_add hXpos]
    have h2 : (2:ℝ) ^ (51/100 : ℝ) ≤ 2 := by
      calc (2:ℝ) ^ (51/100 : ℝ) ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have h3 : X ^ (51/100 : ℝ) ≤ X ^ (-(3/25) + ex88) :=
      rpow_le_rpow_of_exponent_le hX (by norm_num [ex88])
    have h4 : 0 ≤ X ^ (51/100 : ℝ) := by positivity
    nlinarith
  have e2 : 2 * H * (H / X) / H ≤ 2 * X ^ (-(3/25) : ℝ) := by
    have h1 : 2 * H * (H / X) / H = 2 * (H / X) := by field_simp
    rw [h1, hHr, div_eq_mul_inv, ← rpow_neg_one, ← rpow_add hXpos]
    norm_num [ex88]
  calc |(T - H / (m + 1)) / H - (T - Real.log X * Sm) / H|
      ≤ |(T - H / (m + 1)) / H| + |(T - Real.log X * Sm) / H| := abs_sub _ _
    _ ≤ 4 * Cθ * (2 * X) ^ (51/100 : ℝ) / H + 2 * H * (H / X) / H := by
        rw [abs_div, abs_div, abs_of_pos hHpos]
        gcongr
    _ = 4 * Cθ * ((2 * X) ^ (51/100 : ℝ) / H) + 2 * H * (H / X) / H := by ring
    _ ≤ 4 * Cθ * (2 * X ^ (-(3/25) : ℝ)) + 2 * X ^ (-(3/25) : ℝ) := by
        gcongr
    _ = (8 * Cθ + 2) * X ^ (-(3/25) : ℝ) := by ring

private theorem paper_sum_diff_le {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (m : ℕ) :
    |(∑ p ∈ primesIn L i, vv L i p ^ m) - ∑ p ∈ primesIoc L i, vv L i p ^ m| ≤ 2 := by
  let a := primesIn L i
  let b := primesIoc L i
  let v := fun p : ℕ => vv L i p ^ m
  have ha : (a \ b).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {p q} hp hq => ?_
    have hleft (r : ℕ) (hr : r ∈ a \ b) : (r : ℝ) = Xs L i := by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨hp, hL₁, hR₁⟩ := mem_primesIn.mp h1
      by_contra hh
      exact h2 ((mem_primesIoc hL).mpr ⟨hp, lt_of_le_of_ne hL₁ (Ne.symm hh), hR₁.le⟩)
    exact_mod_cast (hleft p hp).trans (hleft q hq).symm
  have hb : (b \ a).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {p q} hp hq => ?_
    have hright (r : ℕ) (hr : r ∈ b \ a) : (r : ℝ) = Xs L (i + 1) := by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨hp, hL₁, hR₁⟩ := (mem_primesIoc hL).mp h1
      by_contra hh
      exact h2 (mem_primesIn.mpr ⟨hp, hL₁.le, lt_of_le_of_ne hR₁ hh⟩)
    exact_mod_cast (hright p hp).trans (hright q hq).symm
  have heq : (∑ p ∈ a, v p) - (∑ p ∈ b, v p) =
      (∑ p ∈ a \ b, v p) - ∑ p ∈ b \ a, v p := by
    have h1 := Finset.sum_sdiff (f := v) (s₁ := a ∩ b) (s₂ := a) Finset.inter_subset_left
    have h2 := Finset.sum_sdiff (f := v) (s₁ := a ∩ b) (s₂ := b) Finset.inter_subset_right
    have ea : a \ (a ∩ b) = a \ b := by ext p; simp
    have eb : b \ (a ∩ b) = b \ a := by ext p; simp
    rw [ea] at h1
    rw [eb] at h2
    linarith
  rw [heq]
  have hv : ∀ p ∈ a ∪ b, |v p| ≤ 1 := by
    intro p hp
    have hbounds : Xs L i ≤ (p : ℝ) ∧ (p : ℝ) ≤ Xs L (i+1) := by
      rcases Finset.mem_union.mp hp with h | h
      · exact ⟨(mem_primesIn.mp h).2.1, (mem_primesIn.mp h).2.2.le⟩
      · exact ⟨((mem_primesIoc hL).mp h).2.1.le, ((mem_primesIoc hL).mp h).2.2⟩
    obtain ⟨h0, h1⟩ := vv_mem hL hbounds.1 hbounds.2
    dsimp only [v]
    rw [abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_one₀ h0 h1
  have ha₁ : |∑ p ∈ a \ b, v p| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp =>
      hv p (Finset.mem_union_left _ (Finset.mem_sdiff.mp hp).1)).trans ?_)
    simpa using (show ((a \ b).card : ℝ) ≤ 1 by exact_mod_cast ha)
  have hb₁ : |∑ p ∈ b \ a, v p| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp =>
      hv p (Finset.mem_union_right _ (Finset.mem_sdiff.mp hp).1)).trans ?_)
    simpa using (show ((b \ a).card : ℝ) ≤ 1 by exact_mod_cast hb)
  linarith [abs_sub (∑ p ∈ a \ b, v p) (∑ p ∈ b \ a, v p)]

theorem good_of_theta {C : ℝ}
    (hC : ∀ x : ℝ, 1 ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ (51/100 : ℝ)) : ∀ᶠ L : ℝ in atTop, 1 < L ∧ ∀ i, Good L i := by
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 1 le_rfl)
  have hsmall : ∀ᶠ X : ℝ in atTop, (8 * C + 2) * X ^ (-(3/25 : ℝ)) < epsH / 2 := by
    have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/25)).const_mul (8 * C + 2)
    apply h0.eventually_lt_const
    simpa using (half_pos epsH_pos)
  have hlog : ∀ᶠ X : ℝ in atTop, 2 * (Real.log X / X ^ ex88) < epsH / 2 := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show 0 < ex88 by norm_num [ex88])).tendsto_div_nhds_zero
    have h1 := h0.const_mul (2 : ℝ)
    have hb := h1.eventually_lt_const (show (2 : ℝ) * 0 < epsH / 2 by simpa using half_pos epsH_pos)
    filter_upwards [hb] with X hX
    simpa using hX
  obtain ⟨XL, hXL⟩ := eventually_atTop.mp hsmall
  obtain ⟨XR, hXR⟩ := eventually_atTop.mp hlog
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop XL, eventually_ge_atTop XR]
    with L hL hLL hLR
  refine ⟨hL, fun i r s => ?_⟩
  let X := Xs L i
  let H := Hs L i
  let m := (r : ℕ) + s
  let a := ∑ p ∈ primesIn L i, vv L i p ^ m
  let b := ∑ p ∈ primesIoc L i, vv L i p ^ m
  have hX := hL.trans_le (L_le_Xs hL.le i)
  have hH : 0 < H := by linarith [one_le_Hs hL.le i]
  have hh : Hil r s = 1 / (m + 1 : ℝ) := by
    simp only [Hil, momentMatrix, Matrix.of_apply, mul_one]
    rw [integral_pow]
    push_cast
    simp [m]
  change |Real.log X / H * a - Hil r s| < epsH
  rw [hh]
  have hdiff := paper_sum_diff_le hL.le i m
  have hb := gram_entry_bound hL.le i m hC
  have hK := hXL X (hLL.trans (L_le_Xs hL.le i))
  have hlog' := hXR X (hLR.trans (L_le_Xs hL.le i))
  have hc : 0 ≤ Real.log X / H := div_nonneg (Real.log_nonneg hX.le) hH.le
  calc |Real.log X / H * a - 1 / (m + 1 : ℝ)|
      = |Real.log X / H * (a-b) + (Real.log X / H * b - 1 / (m + 1 : ℝ))| := by
          congr 1
          ring
    _ ≤ |Real.log X / H * (a-b)| + |Real.log X / H * b - 1 / (m + 1 : ℝ)| := abs_add_le _ _
    _ < epsH / 2 + epsH / 2 := by
      apply add_lt_add ?_ (hb.trans_lt hK)
      rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left hdiff hc).trans_lt (by rw [mul_comm]; exact hlog')
    _ = _ := by ring

end Selberg.Positive
