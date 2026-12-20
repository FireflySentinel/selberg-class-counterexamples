module

public import SelbergOrthogonality.Radial.Concrete
public import SelbergOrthogonality.ShortPrimes.Pointwise

@[expose] public section

noncomputable section
open Real Set Chebyshev
namespace Selberg.Radial

theorem theta_sub_le_count {s t : ℝ} (hs : 0 ≤ s) (hst : s + 1 ≤ t) :
    θ (t - 1) - θ s ≤ ((Finset.Ico ⌈s⌉₊ ⌈t⌉₊).filter Nat.Prime).card * Real.log t := by
  have hfl : ⌊s⌋₊ ≤ ⌊t - 1⌋₊ := Nat.floor_le_floor (by linarith)
  unfold Chebyshev.theta
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl,
    add_sub_cancel_left, ← Finset.sum_filter]
  calc ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊t - 1⌋₊).filter Nat.Prime, Real.log p
      ≤ ∑ p ∈ (Finset.Ico ⌈s⌉₊ ⌈t⌉₊).filter Nat.Prime, Real.log p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
        · rw [Finset.mem_filter, Finset.mem_Ioc] at hp
          rw [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
          have h1 : s < p := by
            have := Nat.lt_floor_add_one s
            have h2 : ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp.1.1
            push_cast at h2
            linarith
          have h3 : (p : ℝ) ≤ t - 1 := by
            have := Nat.floor_le (show 0 ≤ t - 1 by linarith)
            have h4 : (p : ℝ) ≤ ⌊t - 1⌋₊ := by exact_mod_cast hp.1.2
            linarith
          exact ⟨⟨h1.le, by linarith⟩, hp.2⟩
        · exact Real.log_natCast_nonneg p
    _ ≤ ∑ p ∈ (Finset.Ico ⌈s⌉₊ ⌈t⌉₊).filter Nat.Prime, Real.log t := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter, Finset.mem_Ico, Nat.lt_ceil] at hp
        exact Real.log_le_log (by exact_mod_cast hp.2.pos) hp.1.2.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def sl (x : ℝ) : ℝ := √x * Real.log (x + 2) ^ 2 + 1

theorem sl_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : sl x ≤ sl y := by
  unfold sl
  have h1 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have h2 : Real.log (x + 2) ≤ Real.log (y + 2) := Real.log_le_log (by linarith) (by linarith)
  gcongr

theorem sl_nonneg (x : ℝ) : 0 ≤ sl x := by unfold sl; positivity

theorem count_window {B s h : ℝ} (hB : ∀ t : ℝ, 0 ≤ t → |θ t - t| ≤ B * sl t) (hs : 0 ≤ s)
    (hh : 2 * (1 + 2 * B * sl (s + h)) ≤ h) (hB0 : 0 ≤ B) :
    h / 2 ≤ ((Finset.Ico ⌈s⌉₊ ⌈s + h⌉₊).filter Nat.Prime).card * Real.log (s + h) := by
  have hsl := sl_nonneg (s + h)
  have hh1 : 1 ≤ h := by nlinarith
  have e1 := theta_sub_le_count hs (show s + 1 ≤ s + h by linarith)
  have e2 := hB (s + h - 1) (by linarith)
  have e3 := hB s hs
  have m1 : sl (s + h - 1) ≤ sl (s + h) := sl_mono (by linarith) (by linarith)
  have m2 : sl s ≤ sl (s + h) := sl_mono hs (by linarith)
  have a2 := (abs_le.mp e2).1
  have a3 := (abs_le.mp e3).2
  have b1 : B * sl (s + h - 1) ≤ B * sl (s + h) := mul_le_mul_of_nonneg_left m1 hB0
  have b2 : B * sl s ≤ B * sl (s + h) := mul_le_mul_of_nonneg_left m2 hB0
  nlinarith

theorem sl_le_rpow {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → A * sl (3 * x) + 1 ≤ x ^ (1 / 2 + δ) := by
  set K : ℝ := A * (√3 * (4 / δ) ^ 2 * 5 ^ (δ / 2)) + A + 1
  have hK : 1 ≤ K := by
    have : 0 ≤ A * (√3 * (4 / δ) ^ 2 * 5 ^ (δ / 2)) := by positivity
    linarith
  refine ⟨max 2 (K ^ (2 / δ)), le_max_left _ _, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxK : K ^ (2 / δ) ≤ x := (le_max_right _ _).trans hx
  have hlog : Real.log (3 * x + 2) ≤ (4 / δ) * (5 * x) ^ (δ / 4) := by
    have := Real.log_le_rpow_div (show 0 ≤ 3 * x + 2 by linarith) (show 0 < δ / 4 by positivity)
    calc Real.log (3 * x + 2) ≤ (3 * x + 2) ^ (δ / 4) / (δ / 4) := this
      _ ≤ (5 * x) ^ (δ / 4) / (δ / 4) := by gcongr; linarith
      _ = (4 / δ) * (5 * x) ^ (δ / 4) := by field_simp
  have hl0 : 0 ≤ Real.log (3 * x + 2) := Real.log_nonneg (by linarith)
  have hsq : Real.log (3 * x + 2) ^ 2 ≤ (4 / δ) ^ 2 * 5 ^ (δ / 2) * x ^ (δ / 2) := by
    calc Real.log (3 * x + 2) ^ 2 ≤ ((4 / δ) * (5 * x) ^ (δ / 4)) ^ 2 := by gcongr
      _ = (4 / δ) ^ 2 * ((5 * x) ^ (δ / 4)) ^ 2 := by ring
      _ = (4 / δ) ^ 2 * 5 ^ (δ / 2) * x ^ (δ / 2) := by
        have : ((5 * x) ^ (δ / 4)) ^ 2 = 5 ^ (δ / 2) * x ^ (δ / 2) := by
          rw [← rpow_natCast ((5 * x) ^ (δ / 4)) 2, ← rpow_mul (by positivity),
            mul_rpow (by norm_num) hx0.le]
          norm_num
          ring_nf
        rw [this]; ring
  have hsqrt : √(3 * x) = √3 * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x]
  have hxa : (1:ℝ) ≤ x ^ (1 / 2 + δ / 2) := one_le_rpow (by linarith) (by positivity)
  have hmain : A * sl (3 * x) + 1 ≤ K * x ^ (1 / 2 + δ / 2) := by
    unfold sl
    rw [hsqrt]
    have e : √3 * x ^ (1 / 2 : ℝ) * Real.log (3 * x + 2) ^ 2 ≤
        (√3 * (4 / δ) ^ 2 * 5 ^ (δ / 2)) * x ^ (1 / 2 + δ / 2) := by
      calc √3 * x ^ (1 / 2 : ℝ) * Real.log (3 * x + 2) ^ 2 ≤
          √3 * x ^ (1 / 2 : ℝ) * ((4 / δ) ^ 2 * 5 ^ (δ / 2) * x ^ (δ / 2)) := by gcongr
        _ = (√3 * (4 / δ) ^ 2 * 5 ^ (δ / 2)) * (x ^ (1 / 2 : ℝ) * x ^ (δ / 2)) := by ring
        _ = _ := by rw [← rpow_add hx0]
    have e2 : A * (√3 * x ^ (1 / 2 : ℝ) * Real.log (3 * x + 2) ^ 2) ≤
        A * ((√3 * (4 / δ) ^ 2 * 5 ^ (δ / 2)) * x ^ (1 / 2 + δ / 2)) :=
      mul_le_mul_of_nonneg_left e hA
    have e3 : A ≤ A * x ^ (1 / 2 + δ / 2) := le_mul_of_one_le_right hA hxa
    calc A * (√3 * x ^ (1 / 2 : ℝ) * Real.log (3 * x + 2) ^ 2 + 1) + 1
        = A * (√3 * x ^ (1 / 2 : ℝ) * Real.log (3 * x + 2) ^ 2) + A + 1 := by ring
      _ ≤ A * ((√3 * (4 / δ) ^ 2 * 5 ^ (δ / 2)) * x ^ (1 / 2 + δ / 2)) +
          A * x ^ (1 / 2 + δ / 2) + x ^ (1 / 2 + δ / 2) := by linarith
      _ = K * x ^ (1 / 2 + δ / 2) := by simp only [K]; ring
  have hKx : K ≤ x ^ (δ / 2) := by
    calc K = (K ^ (2 / δ)) ^ (δ / 2) := by
          rw [← rpow_mul (by linarith)]; field_simp; simp
      _ ≤ x ^ (δ / 2) := by gcongr
  calc A * sl (3 * x) + 1 ≤ K * x ^ (1 / 2 + δ / 2) := hmain
    _ ≤ x ^ (δ / 2) * x ^ (1 / 2 + δ / 2) := by gcongr
    _ = x ^ (1 / 2 + δ) := by rw [← rpow_add hx0]; ring_nf

open Selberg.Interpolation

theorem len_ge {D : Levels} {P : ℝ} (hP : 1 ≤ P) (i : ℕ) : P ^ (1 - D.u i) ≤ D.len P i := by
  have hP0 : 0 < P := by linarith
  have h := D.rpow_expo_le hP i
  unfold Levels.len
  rw [le_div_iff₀ (by positivity), rpow_sub hP0, rpow_one]
  calc P / P ^ D.u i * 2 ^ D.expo P i ≤ P / P ^ D.u i * P ^ D.u i := by gcongr
    _ = P := by field_simp

theorem count_of_theta {D : Levels} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, 0 ≤ t → |θ t - t| ≤ B * sl t) {s h L : ℝ} (hs : 0 ≤ s)
    (hh : 6 * D.k * (1 + 2 * B) * sl (s + h) ≤ h) (hL : 0 < Real.log (s + h))
    (hLL : Real.log (s + h) ≤ 2 * L) (hcY : D.c * (3 * D.k * h) ≤ h / 4) (hk : (1:ℝ) ≤ D.k) :
    D.c * (3 * D.k * h) / L ≤ ((Finset.Ico ⌈s⌉₊ ⌈s + h⌉₊).filter Nat.Prime).card := by
  have hsl := sl_nonneg (s + h)
  have hsl1 : 1 ≤ sl (s + h) := by
    unfold sl
    have : 0 ≤ √(s + h) * Real.log (s + h + 2) ^ 2 := by positivity
    linarith
  have hw : 2 * (1 + 2 * B * sl (s + h)) ≤ h := by
    have p1 : 1 ≤ (D.k:ℝ) * sl (s + h) := one_le_mul_of_one_le_of_one_le hk hsl1
    have p2 : B * sl (s + h) ≤ D.k * (B * sl (s + h)) := le_mul_of_one_le_left (by positivity) hk
    have : 2 * (1 + 2 * B * sl (s + h)) ≤ 6 * D.k * (1 + 2 * B) * sl (s + h) := by
      have e : 6 * D.k * (1 + 2 * B) * sl (s + h) = 6 * (D.k * sl (s + h)) +
          12 * (D.k * (B * sl (s + h))) := by ring
      have hBs : 0 ≤ B * sl (s + h) := by positivity
      rw [e]; nlinarith
    linarith
  have e := count_window hB hs hw hB0
  have hL0 : 0 < L := by linarith
  rw [div_le_iff₀ hL0]
  have : h / 2 ≤ ((Finset.Ico ⌈s⌉₊ ⌈s + h⌉₊).filter Nat.Prime).card * (2 * L) :=
    e.trans (mul_le_mul_of_nonneg_left hLL (by positivity))
  nlinarith

theorem adm_of_theta (D : Levels) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, 0 ≤ t → |θ t - t| ≤ B * sl t) :
    ∃ P₀ : ℝ, 3 ≤ P₀ ∧ ∀ Ps : ℝ, P₀ ≤ Ps → InitAdm D Ps ∧ LevelAdm D Ps := by
  have hk1 : (1:ℝ) ≤ D.k := by have := D.two_le; exact_mod_cast (by omega : 1 ≤ D.k)
  have hk0 : (0:ℝ) < D.k := by linarith
  have hck : D.c * (12 * D.k) ≤ 1 := by
    have := D.c_lt
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hδ0 : 0 < 1 / 2 - D.u 0 := by linarith [D.first]
  obtain ⟨X₁, hX₁, h₁⟩ := sl_le_rpow hδ0 (18 * D.k ^ 2 * (1 + 2 * B)) (by positivity)
  obtain ⟨X₂, hX₂, h₂⟩ := sl_le_rpow (show (0:ℝ) < 1 / 2 by norm_num)
    (36 * D.k ^ 2 * (1 + 2 * B)) (by positivity)
  refine ⟨max 3 (max X₁ X₂), le_max_left _ _, fun Ps hPs => ⟨fun r hr => ?_, fun m j hj r hr => ?_⟩⟩
  · have hP3 : 3 ≤ Ps := (le_max_left _ _).trans hPs
    have hPX : X₂ ≤ Ps := (le_max_right _ _).trans ((le_max_right _ _).trans hPs)
    have hr' : (r:ℝ) + 1 ≤ D.k := by exact_mod_cast hr
    set s := third' D.k (Ps / 2) (Ps / 2) r
    set h := Ps / 2 / (3 * D.k)
    have hs0 : Ps / 2 ≤ s := by
      simp only [s, third']; have : 0 ≤ (r:ℝ) * (Ps / 2) / D.k := by positivity
      have : 0 ≤ Ps / 2 / (3 * D.k) := by positivity
      linarith
    have hsh : s + h ≤ Ps := by
      simp only [s, h, third']
      rw [show Ps / 2 + r * (Ps / 2) / D.k + Ps / 2 / (3 * D.k) + Ps / 2 / (3 * D.k) =
        Ps / 2 + (3 * r + 2) * (Ps / 2) / (3 * D.k) by field_simp; ring]
      have : (3 * r + 2) * (Ps / 2) / (3 * D.k) ≤ Ps / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hh0 : 0 < h := by positivity
    have hlog : 0 < Real.log (s + h) := Real.log_pos (by linarith)
    have hlogP : Real.log (s + h) ≤ 2 * Real.log Ps := by
      have := Real.log_le_log (by linarith) hsh
      have : 0 < Real.log Ps := Real.log_pos (by linarith)
      linarith
    have hX := h₂ Ps hPX
    have hsl : sl (s + h) ≤ sl (3 * Ps) := sl_mono (by linarith) (by linarith)
    have hh : 6 * D.k * (1 + 2 * B) * sl (s + h) ≤ h := by
      have e1 : 36 * D.k ^ 2 * (1 + 2 * B) * sl (s + h) ≤ Ps := by
        have : 36 * D.k ^ 2 * (1 + 2 * B) * sl (s + h) ≤ 36 * D.k ^ 2 * (1 + 2 * B) * sl (3 * Ps) :=
          mul_le_mul_of_nonneg_left hsl (by positivity)
        rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, rpow_one] at hX
        linarith
      simp only [h]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hc := count_of_theta hB0 hB (by linarith) hh hlog hlogP
      (by have := D.c_pos; nlinarith) hk1
    have e : D.c * (Ps / 2) / Real.log Ps = D.c * (3 * D.k * h) / Real.log Ps := by
      simp only [h]; field_simp
    rw [e]
    exact hc
  · have hP3 : 3 ≤ Ps := (le_max_left _ _).trans hPs
    have hPX : X₁ ≤ Ps := (le_max_left _ _).trans ((le_max_right _ _).trans hPs)
    set P := Ps * 2 ^ m
    have hPP : Ps ≤ P := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    have hP0 : 0 < P := by linarith
    have hr' : (r:ℝ) + 1 ≤ D.k := by exact_mod_cast hr
    have hlen := D.len_pos hP0 0
    have hleft := D.left_ge hP0 0 j
    have hright := D.right_le hP0 hj
    set s := D.third P 0 j r
    set h := D.len P 0 / (3 * D.k)
    have hs0 : P ≤ s := by
      simp only [s, Levels.third]
      have : 0 ≤ (r:ℝ) * D.len P 0 / D.k := by positivity
      have : 0 ≤ D.len P 0 / (3 * D.k) := by positivity
      linarith
    have hsh : s + h ≤ 2 * P := by
      simp only [s, h, Levels.third]
      rw [show D.left P 0 j + r * D.len P 0 / D.k + D.len P 0 / (3 * D.k) + D.len P 0 / (3 * D.k) =
        D.left P 0 j + (3 * r + 2) * D.len P 0 / (3 * D.k) by field_simp; ring]
      have : (3 * r + 2) * D.len P 0 / (3 * D.k) ≤ D.len P 0 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hh0 : 0 < h := by positivity
    have hlog : 0 < Real.log (s + h) := Real.log_pos (by linarith)
    have hlogP : Real.log (s + h) ≤ 2 * Real.log P := by
      have e : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP0.ne' hP0.ne']; ring
      rw [← e]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hX := h₁ P (hPX.trans hPP)
    have hsl : sl (s + h) ≤ sl (3 * P) := sl_mono (by linarith) (by linarith)
    have hlenP := len_ge (D := D) (show 1 ≤ P by linarith) 0
    have hh : 6 * D.k * (1 + 2 * B) * sl (s + h) ≤ h := by
      have e1 : 6 * D.k * (1 + 2 * B) * sl (s + h) ≤ 6 * D.k * (1 + 2 * B) * sl (3 * P) :=
        mul_le_mul_of_nonneg_left hsl (by positivity)
      have e2 : (1 / 2 + (1 / 2 - D.u 0)) = 1 - D.u 0 := by ring
      rw [e2] at hX
      have e3 : 18 * D.k ^ 2 * (1 + 2 * B) * sl (s + h) ≤ D.len P 0 := by
        have : 18 * D.k ^ 2 * (1 + 2 * B) * sl (s + h) ≤ 18 * D.k ^ 2 * (1 + 2 * B) * sl (3 * P) :=
          mul_le_mul_of_nonneg_left hsl (by positivity)
        linarith
      simp only [h]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hc := count_of_theta hB0 hB (by linarith) hh hlog hlogP
      (by have := D.c_pos; nlinarith) hk1
    have e : D.c * D.len P 0 / Real.log P = D.c * (3 * D.k * h) / Real.log P := by
      simp only [h]; field_simp
    rw [e]
    exact hc

end Selberg.Radial
