module

public import SelbergDefinitions.Radial.Cell
public import SelbergOrthogonality.Radial.Coordinates
public import SelbergOrthogonality.Radial.Interp
public import SelbergOrthogonality.Radial.Taylor

@[expose] public section

noncomputable section
open Real Set Matrix
namespace Selberg.Radial

namespace Cell

variable {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ}

theorem rad_mono {y z : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hy : 0 ≤ y) (hyz : y ≤ z) :
    rad d Q y ≤ rad d Q z :=
  rpow_le_rpow (div_nonneg hy hQ.le) (div_le_div_of_nonneg_right hyz hQ.le) (by positivity)

theorem rad_strict {y z : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hy : 0 ≤ y) (hyz : y < z) :
    rad d Q y < rad d Q z :=
  rpow_lt_rpow (div_nonneg hy hQ.le) (div_lt_div_of_pos_right hyz hQ) (by positivity)

theorem tr_mem (hd : 0 < d) (hQ : 0 < Q) (hc : Good d Q k c lam) {s : ℝ}
    (hs : s ∈ Icc (rad d Q c.a) (rad d Q c.b)) : c.tr d Q s ∈ Icc (0:ℝ) 1 := by
  have h0 := rad_strict hd hQ hc.a_nonneg hc.a_lt
  unfold tr
  constructor
  · exact div_nonneg (by linarith [hs.1]) (by linarith)
  · rw [div_le_one (by linarith)]; linarith [hs.2]

theorem wt_exact (hd : 0 < d) (hQ : 0 < Q) (hc : Good d Q k c lam) (s : ℝ) {j : ℕ} (hj : j < k) :
    ∑ p ∈ c.S, c.wt d Q k p s * (rad d Q p - rad d Q c.a) ^ j = (s - rad d Q c.a) ^ j := by
  set Δ := rad d Q c.b - rad d Q c.a
  have hM := MM_det hc.lam_pos hc.quad
  let cv : Fin k → ℝ := fun i => if (i:ℕ) = j then Δ ^ j else 0
  have hcv : ∀ τ : ℝ, cv ⬝ᵥ vv k τ = Δ ^ j * τ ^ j := fun τ => by
    simp only [cv, dotProduct, vv]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hne
      have : (i:ℕ) ≠ j := fun h => hne (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have he := AA_exact hM cv (c.tr d Q s)
  simp only [hcv] at he
  have hΔ : Δ ≠ 0 := (sub_pos.mpr (rad_strict hd hQ hc.a_nonneg hc.a_lt)).ne'
  have hr : ∀ y : ℝ, (y - rad d Q c.a) ^ j = Δ ^ j * c.tr d Q y ^ j := by
    intro y
    unfold tr
    rw [← mul_pow, mul_div_cancel₀ _ hΔ]
  rw [hr s, ← he]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hr (rad d Q p)]
  rfl

theorem sup_bound {ξ α B Δ t : ℝ} {k : ℕ} (hk : 1 ≤ k) (hξ : 0 ≤ ξ) (hξα : ξ ≤ α)
    (hαk : α ≤ k) (hB : 0 < B) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ht : 0 ≤ t) :
    (1 + t) ^ ξ * ((1 + B * t) ^ (-α) * min 1 ((Δ * t) ^ k)) ≤
      2 ^ ξ * Δ ^ (-ξ) * (Δ / B) ^ α := by
  have hα : 0 ≤ α := hξ.trans hξα
  have hR : 0 ≤ 2 ^ ξ * Δ ^ (-ξ) * (Δ / B) ^ α := by positivity
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [mul_zero, zero_pow (by omega : k ≠ 0), min_eq_right zero_le_one, mul_zero]
    exact hR
  have hBt : 0 < B * t := mul_pos hB ht'
  have h1 : (1 + B * t) ^ (-α) ≤ (B * t) ^ (-α) :=
    rpow_le_rpow_of_nonpos hBt (by linarith) (by linarith)
  rcases le_or_gt (Δ * t) 1 with hs | hs
  · have hm : min 1 ((Δ * t) ^ k) ≤ (Δ * t) ^ α := by
      refine (min_le_right _ _).trans ?_
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (by positivity) hs hαk
    have h2 : (1 + t) ^ ξ ≤ (2 / Δ) ^ ξ := by
      refine rpow_le_rpow (by linarith) ?_ hξ
      have : t ≤ 1 / Δ := by rw [le_div_iff₀ hΔ]; linarith
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ hΔ]; linarith
      calc 1 + t ≤ 1/Δ + 1/Δ := by linarith
        _ = 2 / Δ := by ring
    calc (1 + t) ^ ξ * ((1 + B * t) ^ (-α) * min 1 ((Δ * t) ^ k))
        ≤ (2 / Δ) ^ ξ * ((B * t) ^ (-α) * (Δ * t) ^ α) := by
          gcongr
      _ = 2 ^ ξ * Δ ^ (-ξ) * (Δ / B) ^ α := by
          rw [div_rpow (by norm_num) hΔ.le, rpow_neg hΔ.le, rpow_neg hBt.le,
            mul_rpow hB.le ht'.le, mul_rpow hΔ.le ht'.le, div_rpow hΔ.le hB.le]
          field_simp
  · have hm : min 1 ((Δ * t) ^ k) ≤ 1 := min_le_left _ _
    have ht1 : 1 / Δ < t := by rw [div_lt_iff₀ hΔ]; linarith
    have hΔt : 1 ≤ t := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ hΔ]; linarith
      linarith
    have h2 : (1 + t) ^ ξ ≤ (2 * t) ^ ξ := rpow_le_rpow (by linarith) (by linarith) hξ
    have h3 : t ^ (ξ - α) ≤ Δ ^ (α - ξ) := by
      calc t ^ (ξ - α) ≤ (1 / Δ) ^ (ξ - α) :=
            rpow_le_rpow_of_nonpos (by positivity) ht1.le (by linarith)
        _ = Δ ^ (α - ξ) := by
            rw [one_div, inv_rpow hΔ.le, ← rpow_neg hΔ.le, neg_sub]
    calc (1 + t) ^ ξ * ((1 + B * t) ^ (-α) * min 1 ((Δ * t) ^ k))
        ≤ (2 * t) ^ ξ * ((B * t) ^ (-α) * 1) := by
          gcongr
      _ = 2 ^ ξ * B ^ (-α) * t ^ (ξ - α) := by
          rw [mul_rpow (by norm_num) ht'.le, mul_rpow hB.le ht'.le, rpow_sub ht',
            rpow_neg ht'.le]
          field_simp
      _ ≤ 2 ^ ξ * B ^ (-α) * Δ ^ (α - ξ) := by gcongr
      _ = 2 ^ ξ * Δ ^ (-ξ) * (Δ / B) ^ α := by
          rw [div_rpow hΔ.le hB.le, rpow_sub hΔ, rpow_neg hΔ.le, rpow_neg hB.le]
          field_simp

theorem decay_mono {α u v : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) (huv : u ≤ v) :
    (1 + v) ^ (-α) ≤ (1 + u) ^ (-α) :=
  rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem jker_neg (d z : ℝ) : jker d (-z) = jker d z := by
  unfold jker; rw [neg_sq]

theorem ker_neg (s t : ℝ) : c.ker d Q k s (-t) = c.ker d Q k s t := by
  unfold ker
  rw [mul_neg, jker_neg]
  simp only [mul_neg, jker_neg]

theorem ker_abs (s t : ℝ) : c.ker d Q k s |t| = c.ker d Q k s t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact ker_neg s t

theorem ker_bound (hd : 3 ≤ d) (hk : 1 ≤ k) : ∃ C > 0, ∀ {Q : ℝ}, 0 < Q → ∀ {c : Cell} {lam : ℝ},
    Good d Q k c lam → ∀ {s : ℝ}, s ∈ Icc (rad d Q c.a) (rad d Q c.b) → ∀ t : ℝ,
    |c.ker d Q k s t| ≤ (1 + ∑ p ∈ c.S, |c.wt d Q k p s|) * C *
      ((1 + rad d Q c.a * |t|) ^ (-((d-1)/2)) *
        min 1 (((rad d Q c.b - rad d Q c.a) * |t|) ^ k)) := by
  have hd0 : 0 < d := by linarith
  have hα : 0 ≤ (d-1)/2 := by linarith
  obtain ⟨C0, hC0, h0⟩ := jker_deriv_bound hd 0
  obtain ⟨Ck, hCk, hk'⟩ := jker_deriv_bound hd k
  refine ⟨max C0 Ck, lt_max_of_lt_left hC0, fun {Q} hQ {c} {lam} hc {s} hs t' => ?_⟩
  rw [← ker_abs]
  set t := |t'|
  have ht : 0 ≤ t := abs_nonneg _
  set ra := rad d Q c.a
  set Δ := rad d Q c.b - rad d Q c.a
  set W := 1 + ∑ p ∈ c.S, |c.wt d Q k p s|
  set D := (1 + ra * t) ^ (-((d-1)/2))
  have hW : 1 ≤ W := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hra : 0 ≤ ra := rad_nonneg d hQ hc.a_nonneg
  have hD : 0 ≤ D := rpow_nonneg (by positivity) _
  have hjk : ∀ y : ℝ, ra ≤ y → |jker d (y * t)| ≤ C0 * D := fun y hy => by
    have := h0 (y * t)
    rw [iteratedDeriv_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left (decay_mono hα (by positivity) ?_) hC0.le)
    rw [abs_of_nonneg (mul_nonneg (hra.trans hy) ht)]
    exact mul_le_mul_of_nonneg_right hy ht
  have hP : ∀ p ∈ c.S, ra ≤ rad d Q p := fun p hp =>
    rad_mono hd0 hQ hc.a_nonneg (hc.mem p hp).1.le
  have triv : |c.ker d Q k s t| ≤ W * C0 * D := by
    unfold ker
    calc |jker d (s * t) - ∑ p ∈ c.S, c.wt d Q k p s * jker d (rad d Q p * t)|
        ≤ |jker d (s * t)| + ∑ p ∈ c.S, |c.wt d Q k p s| * |jker d (rad d Q p * t)| := by
          refine (abs_sub _ _).trans (add_le_add_right ?_ _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ C0 * D + ∑ p ∈ c.S, |c.wt d Q k p s| * (C0 * D) := by
          gcongr with p hp
          · exact hjk s hs.1
          · exact hjk _ (hP p hp)
      _ = W * C0 * D := by rw [← Finset.sum_mul]; ring
  have hrb : ra < rad d Q c.b := rad_strict hd0 hQ hc.a_nonneg hc.a_lt
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hgd : iteratedDeriv (n+1) (fun r => jker d (r * t)) =
      fun r => t ^ (n+1) * iteratedDeriv (n+1) (jker d) (t * r) := by
    have := iteratedDeriv_comp_const_mul (jker_contDiff hd0 (n+1)) t
    simp_rw [mul_comm _ t]
    exact this
  have hcd : ContDiff ℝ (n+1) (fun r => jker d (r * t)) :=
    (jker_contDiff hd0 (n+1)).comp (contDiff_id.mul contDiff_const)
  have taylor := interp_taylor (n := n) (g := fun r => jker d (r * t)) (α := ra)
    (β := rad d Q c.b) (C := t ^ (n+1) * (Ck * D)) hrb.le (by exact_mod_cast hcd.contDiffOn)
    (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hrb)
        (by exact_mod_cast hcd.contDiffAt) hy, hgd, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg ht _)]
      refine mul_le_mul_of_nonneg_left ((hk' (t*y)).trans
        (mul_le_mul_of_nonneg_left (decay_mono hα (by positivity) ?_) hCk.le)) (by positivity)
      rw [abs_of_nonneg (mul_nonneg ht (hra.trans hy.1)), mul_comm ra t]
      exact mul_le_mul_of_nonneg_left hy.1 ht)
    c.S (fun p => c.wt d Q (n+1) p s) (x := s) (fun p => rad d Q p) hs
    (fun p hp => ⟨hP p hp, rad_mono hd0 hQ (Nat.cast_nonneg p) (hc.mem p hp).2⟩)
    (fun j hj => wt_exact hd0 hQ hc s (by omega))
  simp only [smul_eq_mul, Real.norm_eq_abs] at taylor
  have tay : |c.ker d Q (n+1) s t| ≤ W * Ck * D * (Δ * t) ^ (n+1) := by
    unfold ker
    refine taylor.trans ?_
    have hf : (1:ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos n)
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr hrb.le
    calc W * (t ^ (n+1) * (Ck * D) * Δ ^ (n+1) / (n.factorial : ℝ))
        ≤ W * (t ^ (n+1) * (Ck * D) * Δ ^ (n+1)) := by
          gcongr
          exact div_le_self (by positivity) hf
      _ = W * Ck * D * (Δ * t) ^ (n+1) := by rw [mul_pow]; ring
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (triv.trans ?_) (tay.trans ?_)
  · gcongr; exact le_max_left _ _
  · rw [← mul_assoc]; gcongr; exact le_max_right _ _

end Cell

end Selberg.Radial
