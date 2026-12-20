module

public import SelbergOrthogonality.Automorphic.JPSS.Lattice
public import SelbergOrthogonality.Automorphic.Reduce.DetDecay
public import SelbergOrthogonality.Automorphic.Reduce.Umg
public import SelbergOrthogonality.Automorphic.Cusp.Central

@[expose] public section

noncomputable section

open Matrix Finset Set

namespace Selberg.Automorphic.JPSS

open Selberg Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp

variable {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

def dfac (x : ℝ) : ℝ := 1 + x ^ 2 + (x ^ 2)⁻¹

theorem one_le_dfac (x : ℝ) : 1 ≤ dfac x := by
  unfold dfac
  have := sq_nonneg x
  have := inv_nonneg.mpr this
  linarith

theorem aux_pow1 {a : ℝ} (b : ℝ) (ha : 0 < a) (k : ℕ) : a ^ (k + 1) * (b / a) ^ k = a * b ^ k := by
  have := ha.ne'
  rw [div_pow, pow_succ]
  field_simp

theorem aux_pow2 (a : ℝ) {b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (1 / b) ^ (k + 1) * (b / a) ^ k = (b * a ^ k)⁻¹ := by
  have := ha.ne'
  have := hb.ne'
  rw [div_pow, div_pow, one_pow, pow_succ]
  field_simp

end Selberg.Automorphic.JPSS

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.JPSS

variable {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

theorem IwData.sq_det (h : IwData g U d k) : g.det ^ 2 = ∏ i, d i := by
  rw [← sq_abs, h.abs_det, ← Finset.prod_pow]
  exact prod_congr rfl fun i _ => Real.sq_sqrt (h.pos i).le

theorem IwData.height_le' (h : IwData g U d k) (hn : 0 < n) :
    1 + absSum g + absSum g⁻¹ ≤ (n : ℝ) ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n *
      (1 + √(d ⟨0, hn⟩) + 1 / √(d ⟨n - 1, by omega⟩)) := by
  have hs0 := Real.sqrt_pos.mpr (h.pos ⟨0, hn⟩)
  have hsL := Real.sqrt_pos.mpr (h.pos ⟨n - 1, by omega⟩)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have e1 : ∀ q s, |g q s| ≤ n * 4 ^ n * √(d ⟨0, hn⟩) := by
    intro q s
    have h1 := h.abs_g_le q s
    have h2 := h.sqrt_d_le (i := ⟨0, hn⟩) (j := q) (by rw [Fin.le_def]; dsimp only; omega)
    calc |g q s| ≤ n * 2 ^ n * √(d q) := h1
      _ ≤ n * 2 ^ n * (2 ^ n * √(d ⟨0, hn⟩)) := by gcongr
      _ = n * 4 ^ n * √(d ⟨0, hn⟩) := by rw [h4]; ring
  have e2 : ∀ r p, |g⁻¹ r p| ≤ n * (n + 1 : ℝ) ^ n * 4 ^ n * (1 / √(d ⟨n - 1, by omega⟩)) := by
    intro r p
    have h1 := h.abs_inv_le r p
    have hsp := Real.sqrt_pos.mpr (h.pos p)
    have h2 := h.sqrt_d_le (i := p) (j := ⟨n - 1, by omega⟩) (by rw [Fin.le_def]; dsimp only; omega)
    have h3 : 1 / √(d p) ≤ 2 ^ n * (1 / √(d ⟨n - 1, by omega⟩)) := by
      rw [mul_one_div, div_le_div_iff₀ hsp hsL]
      linarith
    calc |g⁻¹ r p| ≤ n * (n + 1 : ℝ) ^ n * 2 ^ n / √(d p) := h1
      _ = n * (n + 1 : ℝ) ^ n * 2 ^ n * (1 / √(d p)) := by ring
      _ ≤ n * (n + 1 : ℝ) ^ n * 2 ^ n * (2 ^ n * (1 / √(d ⟨n - 1, by omega⟩))) := by gcongr
      _ = n * (n + 1 : ℝ) ^ n * 4 ^ n * (1 / √(d ⟨n - 1, by omega⟩)) := by rw [h4]; ring
  have a1 := absSum_le_of e1
  have a2 := absSum_le_of e2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ n := one_le_pow₀ (by linarith)
  have hc4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have hK : (1 : ℝ) ≤ (n : ℝ) ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n := by
    have := mul_le_mul hn3 hc1 zero_le_one (by positivity)
    have := mul_le_mul this hc4 zero_le_one (by positivity)
    simpa using this
  set K := (n : ℝ) ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n
  set X := √(d ⟨0, hn⟩)
  set Y := 1 / √(d ⟨n - 1, by omega⟩)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hK' : (n : ℝ) ^ 3 * 4 ^ n ≤ K := by
    have := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3 * 4 ^ n)
    calc (n : ℝ) ^ 3 * 4 ^ n = (n : ℝ) ^ 3 * 4 ^ n * 1 := by ring
      _ ≤ (n : ℝ) ^ 3 * 4 ^ n * (n + 1 : ℝ) ^ n := this
      _ = K := by ring
  have b1 : n * (n * (n * 4 ^ n * X)) ≤ K * X := by
    calc (n : ℝ) * (n * (n * 4 ^ n * X)) = ((n : ℝ) ^ 3 * 4 ^ n) * X := by ring
      _ ≤ K * X := mul_le_mul_of_nonneg_right hK' hX
  have b2 : n * (n * (n * (n + 1 : ℝ) ^ n * 4 ^ n * Y)) = K * Y := by ring
  calc 1 + absSum g + absSum g⁻¹ ≤ K + K * X + K * Y := by linarith
    _ = K * (1 + X + Y) := by ring

theorem IwData.sq_sqrt_d0 (h : IwData g U d k) (hn : 0 < n) :
    (√(d ⟨0, hn⟩)) ^ (2 * n) * (d ⟨n - 1, by omega⟩ / d ⟨0, hn⟩) ^ (n - 1) ≤
      4 ^ (n * (n - 1)) * g.det ^ 2 := by
  set a := d ⟨0, hn⟩
  set b := d ⟨n - 1, by omega⟩
  have ha := h.pos ⟨0, hn⟩
  have hb := h.pos ⟨n - 1, by omega⟩
  have e1 : (√a) ^ (2 * n) * (b / a) ^ (n - 1) = a * b ^ (n - 1) := by
    have : (√a) ^ (2 * n) = a ^ ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel hn, pow_mul, Real.sq_sqrt ha.le]
    rw [this, aux_pow1 b ha]
  rw [e1, h.sq_det, ← mul_prod_erase univ d (mem_univ ⟨0, hn⟩)]
  have hp : ∏ _i ∈ univ.erase (⟨0, hn⟩ : Fin n), (b / 4 ^ n) ≤ ∏ i ∈ univ.erase ⟨0, hn⟩, d i := by
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have := h.d_le (i := i) (j := ⟨n - 1, by omega⟩) (by rw [Fin.le_def]; dsimp only; omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, div_pow,
    ← pow_mul] at hp
  rw [div_le_iff₀ (by positivity)] at hp
  calc a * b ^ (n - 1) ≤ a * ((∏ i ∈ univ.erase ⟨0, hn⟩, d i) * 4 ^ (n * (n - 1))) :=
        mul_le_mul_of_nonneg_left hp ha.le
    _ = _ := by ring

theorem IwData.sq_inv_sqrt_dL (h : IwData g U d k) (hn : 0 < n) :
    (1 / √(d ⟨n - 1, by omega⟩)) ^ (2 * n) * (d ⟨n - 1, by omega⟩ / d ⟨0, hn⟩) ^ (n - 1) ≤
      4 ^ (n * (n - 1)) * (g.det ^ 2)⁻¹ := by
  set a := d ⟨0, hn⟩
  set b := d ⟨n - 1, by omega⟩
  have ha := h.pos ⟨0, hn⟩
  have hb := h.pos ⟨n - 1, by omega⟩
  have e1 : (1 / √b) ^ (2 * n) * (b / a) ^ (n - 1) = (b * a ^ (n - 1))⁻¹ := by
    have : (1 / √b) ^ (2 * n) = (1 / b) ^ ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel hn, pow_mul, div_pow, one_pow, Real.sq_sqrt hb.le, one_div]
    rw [this, aux_pow2 a ha hb]
  rw [e1, h.sq_det, ← mul_prod_erase univ d (mem_univ ⟨n - 1, by omega⟩)]
  have hp : ∏ i ∈ univ.erase (⟨n - 1, by omega⟩ : Fin n), d i ≤
      ∏ _i ∈ univ.erase (⟨n - 1, by omega⟩ : Fin n), (4 ^ n * a) := by
    refine prod_le_prod₀ (fun i _ => (h.pos i).le) fun i _ => ?_
    exact h.d_le (i := ⟨0, hn⟩) (j := i) (by rw [Fin.le_def]; dsimp only; omega)
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, mul_pow,
    ← pow_mul] at hp
  have hP : 0 < ∏ i ∈ univ.erase (⟨n - 1, by omega⟩ : Fin n), d i :=
    prod_pos fun i _ => h.pos i
  have h4 : (0 : ℝ) < 4 ^ (n * (n - 1)) := by positivity
  have han : 0 < a ^ (n - 1) := pow_pos ha _
  calc (b * a ^ (n - 1))⁻¹ = 4 ^ (n * (n - 1)) * (b * (4 ^ (n * (n - 1)) * a ^ (n - 1)))⁻¹ := by
        field_simp
    _ ≤ 4 ^ (n * (n - 1)) * (b * ∏ i ∈ univ.erase ⟨n - 1, by omega⟩, d i)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hb hP)
          (mul_le_mul_of_nonneg_left hp hb.le)) h4.le

theorem IwData.ratio_le (h : IwData g U d k) (hn : 0 < n) :
    d ⟨n - 1, by omega⟩ / d ⟨0, hn⟩ ≤ 4 ^ n := by
  rw [div_le_iff₀ (h.pos _)]
  exact h.d_le (by rw [Fin.le_def]; dsimp only; omega)

theorem IwData.S_bound (h : IwData g U d k) (hn : 0 < n) :
    (1 + √(d ⟨0, hn⟩) + 1 / √(d ⟨n - 1, by omega⟩)) ^ (2 * n) *
      (d ⟨n - 1, by omega⟩ / d ⟨0, hn⟩) ^ (n - 1) ≤ 9 ^ n * 4 ^ (n * (n - 1)) * 3 * dfac g.det := by
  set X := √(d ⟨0, hn⟩)
  set Y := 1 / √(d ⟨n - 1, by omega⟩)
  set r := d ⟨n - 1, by omega⟩ / d ⟨0, hn⟩
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := by positivity
  have hr : 0 ≤ r := div_nonneg (h.pos _).le (h.pos _).le
  have hr4 : r ^ (n - 1) ≤ 4 ^ (n * (n - 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hr (h.ratio_le hn) _
  have h3 : (1 + X + Y) ^ (2 * n) ≤ 9 ^ n * (1 + X ^ (2 * n) + Y ^ (2 * n)) := by
    have hm : 1 + X + Y ≤ 3 * max 1 (max X Y) := by
      have := le_max_left 1 (max X Y)
      have := le_max_left X Y
      have := le_max_right X Y
      have := le_max_right 1 (max X Y)
      linarith
    have hp : (max 1 (max X Y)) ^ (2 * n) ≤ 1 + X ^ (2 * n) + Y ^ (2 * n) := by
      rcases le_total 1 (max X Y) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total X Y with h2 | h2
        · rw [max_eq_right h2]; have := pow_nonneg hX (2 * n); linarith
        · rw [max_eq_left h2]; have := pow_nonneg hY (2 * n); linarith
      · rw [max_eq_left h1, one_pow]
        have := pow_nonneg hX (2 * n); have := pow_nonneg hY (2 * n); linarith
    calc (1 + X + Y) ^ (2 * n) ≤ (3 * max 1 (max X Y)) ^ (2 * n) :=
          pow_le_pow_left₀ (by positivity) hm _
      _ = 9 ^ n * (max 1 (max X Y)) ^ (2 * n) := by
          rw [mul_pow, pow_mul]; norm_num
      _ ≤ 9 ^ n * (1 + X ^ (2 * n) + Y ^ (2 * n)) := by gcongr
  have e1 := h.sq_sqrt_d0 hn
  have e2 := h.sq_inv_sqrt_dL hn
  have hrn : 0 ≤ r ^ (n - 1) := pow_nonneg hr _
  have hdet : 0 ≤ g.det ^ 2 := sq_nonneg _
  have hdi : 0 ≤ (g.det ^ 2)⁻¹ := inv_nonneg.mpr hdet
  have h4 : (0 : ℝ) ≤ 4 ^ (n * (n - 1)) := by positivity
  have hsum : (1 + X ^ (2 * n) + Y ^ (2 * n)) * r ^ (n - 1) ≤
      4 ^ (n * (n - 1)) * 3 * dfac g.det := by
    have hd1 := one_le_dfac g.det
    unfold dfac at hd1 ⊢
    nlinarith
  calc (1 + X + Y) ^ (2 * n) * r ^ (n - 1) ≤ 9 ^ n * (1 + X ^ (2 * n) + Y ^ (2 * n)) * r ^ (n - 1) :=
        mul_le_mul_of_nonneg_right h3 hrn
    _ = 9 ^ n * ((1 + X ^ (2 * n) + Y ^ (2 * n)) * r ^ (n - 1)) := by ring
    _ ≤ 9 ^ n * (4 ^ (n * (n - 1)) * 3 * dfac g.det) := by gcongr
    _ = 9 ^ n * 4 ^ (n * (n - 1)) * 3 * dfac g.det := by ring

end Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.JPSS

open Selberg Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp

variable {n : ℕ}

theorem siegel_bound (hn : 2 ≤ n) {φ : Fn n} {h : GL (Fin n) FiniteAdeles}
    (hdec0 : ∃ N : ℕ, ∀ (a : ℕ) (ha : 0 < a) (han : a < n) (m : ℕ), ∃ C : ℝ, ∀ y ∈ siegel n,
      ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
        (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) ^ m) :
    ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ siegel n,
      ‖φ (y, h)‖ ^ (2 * n) ≤ C * dfac (y : Matrix (Fin n) (Fin n) ℝ).det ^ N *
        (sdiag y ⟨n - 1, by omega⟩ / sdiag y ⟨0, by omega⟩) ^ M := by
  obtain ⟨N, hdec⟩ := hdec0
  refine ⟨N, fun M => ?_⟩
  have hn0 : 0 < n := by omega
  set m₁ := M + (n - 1) * N with hm₁
  set m := 2 * (n - 1) * m₁ with hm
  have hC : ∀ a : Fin (n - 1), ∃ C : ℝ, ∀ y ∈ siegel n, ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
      (√(sdiag y ⟨a.1 + 1, by omega⟩) / √(sdiag y ⟨a.1, by omega⟩)) ^ m := by
    intro a
    obtain ⟨C, hC⟩ := hdec (a.1 + 1) (Nat.succ_pos _) (by omega) m
    exact ⟨C, fun y hy => by simpa using hC y hy⟩
  choose C hC using hC
  set Ct := ∑ a, |C a| with hCt
  set K : ℝ := (n : ℝ) ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n with hK
  set B : ℝ := 9 ^ n * 4 ^ (n * (n - 1)) * 3 with hB
  set e := (2 * n - 1) * m₁ with he
  have hCt0 : 0 ≤ Ct := sum_nonneg fun a _ => abs_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(Ct * K ^ N) ^ (2 * n) * B ^ N * ((4 : ℝ) ^ n) ^ e, by positivity, fun y hy => ?_⟩
  obtain ⟨U, k, hI⟩ := siegel_iwasawa hy
  have hne : (univ : Finset (Fin (n - 1))).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨a₀, -, hmin⟩ := exists_min_image univ
    (fun a : Fin (n - 1) => √(sdiag y ⟨a.1 + 1, by omega⟩) / √(sdiag y ⟨a.1, by omega⟩)) hne
  set Q := √(sdiag y ⟨a₀.1 + 1, by omega⟩) / √(sdiag y ⟨a₀.1, by omega⟩) with hQdef
  have hQ0 : 0 < Q := div_pos (Real.sqrt_pos.mpr (hI.pos _)) (Real.sqrt_pos.mpr (hI.pos _))
  have hq : ∀ j : ℕ, (hj : j + 1 < n) →
      √(sdiag y ⟨j, by omega⟩) ≤ (1 / Q) * √(sdiag y ⟨j + 1, hj⟩) := by
    intro j hj
    have h1 : Q ≤ √(sdiag y ⟨j + 1, hj⟩) / √(sdiag y ⟨j, by omega⟩) := hmin ⟨j, by omega⟩ (mem_univ _)
    have hsj := Real.sqrt_pos.mpr (hI.pos ⟨j, by omega⟩)
    rw [le_div_iff₀ hsj] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hQ0]
    linarith
  have ht := hI.tele (one_div_pos.mpr hQ0) hq (n - 1) (by omega)
  set r := sdiag y ⟨n - 1, by omega⟩ / sdiag y ⟨0, by omega⟩ with hr
  have hr0 : 0 ≤ r := div_nonneg (hI.pos _).le (hI.pos _).le
  have hr4 : r ≤ 4 ^ n := hI.ratio_le hn0
  have hQr : Q ^ (2 * (n - 1)) ≤ r := by
    have h1 : Q ^ (n - 1) * √(sdiag y ⟨0, by omega⟩) ≤ √(sdiag y ⟨n - 1, by omega⟩) := by
      have := mul_le_mul_of_nonneg_left ht (pow_nonneg hQ0.le (n - 1))
      rwa [← mul_assoc, ← mul_pow, mul_one_div_cancel hQ0.ne', one_pow, one_mul] at this
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, ← pow_mul, Real.sq_sqrt (hI.pos _).le, Real.sq_sqrt (hI.pos _).le] at h2
    rw [hr, le_div_iff₀ (hI.pos _), mul_comm 2]
    exact h2
  have hφb := hC a₀ y hy
  set H := realHeight y
  set S := 1 + √(sdiag y ⟨0, by omega⟩) + 1 / √(sdiag y ⟨n - 1, by omega⟩) with hS
  have hS0 : 0 ≤ S := by positivity
  have hH : H ≤ K * S := by
    have := hI.height_le' hn0
    rw [← Matrix.coe_units_inv] at this
    show realHeight y ≤ K * S
    rw [realHeight_eq]
    exact this
  have hH0 : 0 ≤ H := by linarith [one_le_realHeight y]
  have hCa : C a₀ ≤ Ct := (le_abs_self _).trans
    (single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _) (mem_univ a₀))
  have hQm : Q ^ m ≤ r ^ m₁ := by
    rw [hm, mul_comm 2 (n - 1), mul_comm (n - 1) 2, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hQr m₁
  have hb1 : ‖φ (y, h)‖ ≤ Ct * (K * S) ^ N * r ^ m₁ := by
    calc ‖φ (y, h)‖ ≤ C a₀ * H ^ N * Q ^ m := hφb
      _ ≤ Ct * (K * S) ^ N * r ^ m₁ := by
          refine mul_le_mul (mul_le_mul hCa (pow_le_pow_left₀ hH0 hH N) (by positivity) hCt0) hQm
            (by positivity) (by positivity)
  have hSb := hI.S_bound hn0
  have hexp : 2 * n * m₁ = (n - 1) * N + M + e := by
    rw [he, hm₁]
    zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega]
    ring
  have hre : r ^ e ≤ ((4 : ℝ) ^ n) ^ e := pow_le_pow_left₀ hr0 hr4 e
  calc ‖φ (y, h)‖ ^ (2 * n) ≤ (Ct * (K * S) ^ N * r ^ m₁) ^ (2 * n) :=
        pow_le_pow_left₀ (norm_nonneg _) hb1 _
    _ = (Ct * K ^ N) ^ (2 * n) * (S ^ (2 * n)) ^ N * r ^ (2 * n * m₁) := by ring_nf
    _ = (Ct * K ^ N) ^ (2 * n) * ((S ^ (2 * n) * r ^ (n - 1)) ^ N * r ^ M * r ^ e) := by
        rw [hexp, pow_add, pow_add, mul_pow (S ^ (2 * n)), ← pow_mul r (n - 1) N]
        ring
    _ ≤ (Ct * K ^ N) ^ (2 * n) * ((B * dfac (y : Matrix (Fin n) (Fin n) ℝ).det) ^ N * r ^ M *
          ((4 : ℝ) ^ n) ^ e) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hSb N) (pow_nonneg hr0 M)) hre (pow_nonneg hr0 e)
          (mul_nonneg (pow_nonneg (mul_nonneg hB0 (zero_le_one.trans (one_le_dfac _))) N)
            (pow_nonneg hr0 M))) (pow_nonneg (mul_nonneg hCt0 (pow_nonneg hK0 N)) _)
    _ = (Ct * K ^ N) ^ (2 * n) * B ^ N * ((4 : ℝ) ^ n) ^ e *
          dfac (y : Matrix (Fin n) (Fin n) ℝ).det ^ N * r ^ M := by ring

def CuspRapid (φ : Fn n) : Prop :=
  ∀ h : GL (Fin n) FiniteAdeles, ∃ N : ℕ, ∀ (a : ℕ) (ha : 0 < a) (han : a < n) (m : ℕ),
    ∃ C : ℝ, ∀ y ∈ siegel n, ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
      (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) ^ m

theorem siegel_bound_Kf_of (hn : 2 ≤ n) {φ : Fn n}
    (hU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
      IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ)
    (hdec : CuspRapid φ) :
    ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ siegel n, ∀ κ ∈ Kf n,
      ‖φ (y, κ)‖ ^ (2 * n) ≤ C * dfac (y : Matrix (Fin n) (Fin n) ℝ).det ^ N *
        (sdiag y ⟨n - 1, by omega⟩ / sdiag y ⟨0, by omega⟩) ^ M := by
  obtain ⟨U, hUo, hU⟩ := hU
  obtain ⟨t, ht⟩ := Cusp.isCompact_Kf.elim_finite_subcover
    (fun i : GL (Fin n) FiniteAdeles =>
      (fun g => i⁻¹ * g) ⁻¹' (U : Set (GL (Fin n) FiniteAdeles)))
    (fun i => hUo.preimage (by fun_prop))
    (fun k _ => mem_iUnion.mpr ⟨k, by
      show k⁻¹ * k ∈ U
      rw [inv_mul_cancel]
      exact U.one_mem⟩)
  have hb := fun i => siegel_bound hn (hdec i)
  choose Nf hNf using hb
  choose Cf hCf0 hCf using hNf
  refine ⟨t.sup Nf, fun M => ⟨∑ i ∈ t, Cf i M, sum_nonneg fun i _ => hCf0 i M, fun y hy κ hκ => ?_⟩⟩
  obtain ⟨i, hi, hκi⟩ := mem_iUnion₂.mp (ht hκ)
  have e1 : φ (y, κ) = φ (y, i) := by
    have := congrFun (hU _ hκi) (y, i)
    simp only [rightFinite, mul_inv_cancel_left] at this
    exact this
  have hd1 := one_le_dfac (y : Matrix (Fin n) (Fin n) ℝ).det
  have hr0 : 0 ≤ (sdiag y ⟨n - 1, by omega⟩ / sdiag y ⟨0, by omega⟩) ^ M := by
    obtain ⟨U', k', hI⟩ := siegel_iwasawa hy
    exact pow_nonneg (div_nonneg (hI.pos _).le (hI.pos _).le) _
  rw [e1]
  calc ‖φ (y, i)‖ ^ (2 * n) ≤ Cf i M * dfac (y : Matrix (Fin n) (Fin n) ℝ).det ^ Nf i *
        (sdiag y ⟨n - 1, by omega⟩ / sdiag y ⟨0, by omega⟩) ^ M := hCf i M y hy
    _ ≤ (∑ i ∈ t, Cf i M) * dfac (y : Matrix (Fin n) (Fin n) ℝ).det ^ t.sup Nf *
        (sdiag y ⟨n - 1, by omega⟩ / sdiag y ⟨0, by omega⟩) ^ M := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity)
          (sum_nonneg fun i _ => hCf0 i M)) hr0
        · exact single_le_sum (f := fun i => Cf i M) (fun i _ => hCf0 i M) hi
        · exact pow_le_pow_right₀ hd1 (le_sup hi)

theorem zR_vecMul (v : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    zR (vecMul v M) = vecMul (zR v) (M.map (Int.cast : ℤ → ℝ)) := by
  ext j
  simp [zR, vecMul, dotProduct]

theorem zR_mulVec (M : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) :
    zR (M *ᵥ w) = (M.map (Int.cast : ℤ → ℝ)) *ᵥ zR w := by
  ext j
  simp [zR, mulVec, dotProduct]

theorem coe_intGLR (γ : GL (Fin n) ℤ) :
    ((intGLR n γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (γ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) := rfl

theorem sq_det_intGLR (γ : GL (Fin n) ℤ) :
    ((intGLR n γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = 1 := by
  have h1 : (Int.castRingHom ℝ) (γ : Matrix (Fin n) (Fin n) ℤ).det =
      ((intGLR n γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [RingHom.map_det]; rfl
  have h2 : IsUnit (γ : Matrix (Fin n) (Fin n) ℤ).det := Matrix.isUnits_det_units γ
  rcases Int.isUnit_iff.mp h2 with h | h <;> rw [← h1, h] <;> simp

def qv (v : Fin n → ℤ) (g : GL (Fin n) ℝ) : ℝ :=
  vecMul (zR v) (g : Matrix (Fin n) (Fin n) ℝ) ⬝ᵥ vecMul (zR v) (g : Matrix (Fin n) (Fin n) ℝ)

def qw (w : Fin n → ℤ) (g : GL (Fin n) ℝ) : ℝ :=
  (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ zR w) ⬝ᵥ
    (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ zR w)

theorem qv_nonneg (v : Fin n → ℤ) (g : GL (Fin n) ℝ) : 0 ≤ qv v g := by
  unfold qv; simp only [dotProduct]; exact sum_nonneg fun j _ => mul_self_nonneg _

theorem qw_nonneg (w : Fin n → ℤ) (g : GL (Fin n) ℝ) : 0 ≤ qw w g := by
  unfold qw; simp only [dotProduct]; exact sum_nonneg fun j _ => mul_self_nonneg _

theorem cusp_bound_of (hn : 2 ≤ n) {φ : Fn n}
    (hrat : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n), φ (rationalPoint γ * g) = φ g)
    (hU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
      IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ)
    (hdec : CuspRapid φ) :
    ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : GL (Fin n) ℝ), ∀ κ ∈ Kf n, ∀ v w : Fin n → ℤ,
      v ≠ 0 → w ≠ 0 →
      ‖φ (g, κ)‖ ^ (2 * n) ≤ C * dfac (g : Matrix (Fin n) (Fin n) ℝ).det ^ N *
        (qv v g * qw w g) ^ M := by
  obtain ⟨N, hN⟩ := siegel_bound_Kf_of hn hU hdec
  refine ⟨N, fun M => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hN M
  refine ⟨C * ((16 : ℝ) ^ n) ^ M, by positivity, fun g κ hκ v w hv hw => ?_⟩
  have hn0 : 0 < n := by omega
  obtain ⟨γ, hγ⟩ := exists_siegel_real g
  set z := intGLR n γ * g with hz
  have hκ' : ratGL n (intGL n γ) * κ ∈ Kf n := mul_mem (ratGL_intGL_mem_Kf γ) hκ
  have hφz : φ (g, κ) = φ (z, ratGL n (intGL n γ) * κ) := by
    rw [← hrat (intGL n γ) (g, κ)]
    simp only [rationalPoint, Prod.mk_mul_mk, map_intGL_real, z]
    rfl
  obtain ⟨U, k, hI⟩ := siegel_iwasawa hγ
  set v' : Fin n → ℤ := vecMul v ((γ⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) with hv'def
  set w' : Fin n → ℤ := (γ : Matrix (Fin n) (Fin n) ℤ) *ᵥ w with hw'def
  have hvv : vecMul v' (γ : Matrix (Fin n) (Fin n) ℤ) = v := by
    rw [hv'def, vecMul_vecMul, Units.inv_mul, vecMul_one]
  have hww : ((γ⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ w' = w := by
    rw [hw'def, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hv' : v' ≠ 0 := by
    intro h0
    apply hv
    rw [← hvv, h0, zero_vecMul]
  have hw' : w' ≠ 0 := by
    intro h0
    apply hw
    rw [← hww, h0, mulVec_zero]
  have e1 : vecMul (zR v') (z : Matrix (Fin n) (Fin n) ℝ) =
      vecMul (zR v) (g : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hz, Units.val_mul, ← vecMul_vecMul, coe_intGLR, ← zR_vecMul, hvv]
  have e2 : (z : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ zR w' =
      ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ zR w := by
    rw [← Matrix.coe_units_inv, hz, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, ← map_inv,
      coe_intGLR, ← zR_mulVec, hww]
  have h1 := hI.d_last_le hn0 hv'
  have h2 := hI.inv_d_first_le hn0 hw'
  rw [e1] at h1
  rw [e2] at h2
  have hdet : dfac (z : Matrix (Fin n) (Fin n) ℝ).det = dfac (g : Matrix (Fin n) (Fin n) ℝ).det := by
    have hsq : (z : Matrix (Fin n) (Fin n) ℝ).det ^ 2 = (g : Matrix (Fin n) (Fin n) ℝ).det ^ 2 := by
      rw [hz, Units.val_mul, det_mul, mul_pow, sq_det_intGLR, one_mul]
    simp only [dfac, hsq]
  have hr : sdiag z ⟨n - 1, by omega⟩ / sdiag z ⟨0, by omega⟩ ≤ 16 ^ n * (qv v g * qw w g) := by
    rw [div_eq_mul_one_div]
    have := mul_le_mul h1 h2 (one_div_pos.mpr (hI.pos _)).le
      (mul_nonneg (by positivity) (qv_nonneg v g))
    calc sdiag z ⟨n - 1, by omega⟩ * (1 / sdiag z ⟨0, by omega⟩) ≤ _ := this
      _ = 16 ^ n * (qv v g * qw w g) := by
          simp only [qv, qw]
          rw [show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
          ring
  have hr0 : 0 ≤ sdiag z ⟨n - 1, by omega⟩ / sdiag z ⟨0, by omega⟩ :=
    div_nonneg (hI.pos _).le (hI.pos _).le
  calc ‖φ (g, κ)‖ ^ (2 * n) = ‖φ (z, ratGL n (intGL n γ) * κ)‖ ^ (2 * n) := by rw [hφz]
    _ ≤ C * dfac (z : Matrix (Fin n) (Fin n) ℝ).det ^ N *
        (sdiag z ⟨n - 1, by omega⟩ / sdiag z ⟨0, by omega⟩) ^ M := hC z hγ _ hκ'
    _ ≤ C * dfac (g : Matrix (Fin n) (Fin n) ℝ).det ^ N * (16 ^ n * (qv v g * qw w g)) ^ M := by
        rw [hdet]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr M)
          (mul_nonneg hC0 (pow_nonneg (zero_le_one.trans (one_le_dfac _)) N))
    _ = C * ((16 : ℝ) ^ n) ^ M * dfac (g : Matrix (Fin n) (Fin n) ℝ).det ^ N *
        (qv v g * qw w g) ^ M := by ring

theorem cusp_bound {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) :
    ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : GL (Fin n) ℝ), ∀ κ ∈ Kf n, ∀ v w : Fin n → ℤ,
      v ≠ 0 → w ≠ 0 →
      ‖φ (g, κ)‖ ^ (2 * n) ≤ C * dfac (g : Matrix (Fin n) (Fin n) ℝ).det ^ N *
        (qv v g * qw w g) ^ M :=
  cusp_bound_of hn (hVW.1 φ hφ).rational (hVW.1 φ hφ).locallyConstant fun i =>
    cusp_rapid_decay hVW hn hφ hc i

end Selberg.Automorphic.JPSS
