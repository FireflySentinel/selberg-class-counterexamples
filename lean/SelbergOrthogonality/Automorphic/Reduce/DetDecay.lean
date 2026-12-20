module

public import SelbergOrthogonality.Automorphic.Reduce.Umg

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

theorem IwData.abs_det (h : IwData g U d k) : |g.det| = ∏ i, √(d i) := by
  have hk : |k.det| = 1 := by
    have h1 : k.det * k.det = 1 := by
      have := congrArg Matrix.det h.orth
      rwa [det_mul, det_transpose, det_one] at this
    have h2 : |k.det| * |k.det| = 1 := by rw [← abs_mul, h1, abs_one]
    nlinarith [abs_nonneg k.det]
  rw [h.eq, det_mul, det_mul, h.detU, det_diagonal, one_mul, abs_mul, hk, mul_one,
    abs_of_nonneg (prod_nonneg fun i _ => Real.sqrt_nonneg _)]

theorem le_of_pow_le {x B : ℝ} {m : ℕ} (hm : m ≠ 0) (hB : 1 ≤ B) (h : x ^ m ≤ B) :
    x ≤ B := by
  rcases le_or_gt x 1 with h1 | h1
  · linarith
  · exact (le_self_pow₀ h1.le hm).trans h

theorem IwData.sqrt_last_le (h : IwData g U d k) (hn : 0 < n) {r : ℝ} (hr : |g.det| ≤ r) :
    √(d ⟨n - 1, by omega⟩) ≤ max 1 (2 ^ (n * n) * r) := by
  refine le_of_pow_le (m := n) (by omega) (le_max_left _ _) ?_
  have hp : ∏ _i : Fin n, (√(d ⟨n - 1, by omega⟩) / 2 ^ n) ≤ ∏ i, √(d i) := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have := h.sqrt_d_le (i := i) (j := ⟨n - 1, by omega⟩) (by rw [Fin.le_def]; dsimp only; omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [prod_const, card_univ, Fintype.card_fin, div_pow, ← pow_mul, ← h.abs_det] at hp
  rw [div_le_iff₀ (by positivity)] at hp
  refine le_trans ?_ (le_max_right _ _)
  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (n * n)]

theorem IwData.inv_sqrt_first_le (h : IwData g U d k) (hn : 0 < n) {r : ℝ} (hr0 : 0 < r)
    (hr : 1 / r ≤ |g.det|) : 1 / √(d ⟨0, hn⟩) ≤ max 1 (2 ^ (n * n) * r) := by
  have h0 := Real.sqrt_pos.mpr (h.pos ⟨0, hn⟩)
  refine le_of_pow_le (m := n) (by omega) (le_max_left _ _) ?_
  have hp : ∏ i, √(d i) ≤ ∏ _i : Fin n, (2 ^ n * √(d ⟨0, hn⟩)) :=
    Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ =>
      h.sqrt_d_le (i := ⟨0, hn⟩) (j := i) (by rw [Fin.le_def]; dsimp only; omega)
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← h.abs_det] at hp
  have h1 : 1 / r ≤ 2 ^ (n * n) * √(d ⟨0, hn⟩) ^ n := hr.trans hp
  refine le_trans ?_ (le_max_right _ _)
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hr0] at h1
  nlinarith

theorem IwData.tele (h : IwData g U d k) {P : ℝ} (hP : 0 < P)
    (hq : ∀ j : ℕ, (hj : j + 1 < n) → √(d ⟨j, by omega⟩) ≤ P * √(d ⟨j + 1, hj⟩)) :
    ∀ j : ℕ, (hj : j < n) → √(d ⟨0, by omega⟩) ≤ P ^ j * √(d ⟨j, hj⟩)
  | 0, hj => by simp
  | j + 1, hj => by
    have ih := h.tele hP hq j (by omega)
    have := hq j hj
    calc √(d ⟨0, by omega⟩) ≤ P ^ j * √(d ⟨j, by omega⟩) := ih
      _ ≤ P ^ j * (P * √(d ⟨j + 1, hj⟩)) := by gcongr
      _ = P ^ (j + 1) * √(d ⟨j + 1, hj⟩) := by ring

theorem absSum_le_of {M : Matrix (Fin n) (Fin n) ℝ} {E : ℝ} (hM : ∀ i j, |M i j| ≤ E) :
    absSum M ≤ n * (n * E) := by
  unfold absSum
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hM i j).trans ?_
  simp

theorem IwData.height_le {y : GL (Fin n) ℝ} (h : IwData (y : Matrix (Fin n) (Fin n) ℝ) U d k)
    (hn : 0 < n) {B P : ℝ} (hP : 1 ≤ P) (hB1 : √(d ⟨n - 1, by omega⟩) ≤ B)
    (hB2 : 1 / √(d ⟨0, hn⟩) ≤ B)
    (ht : √(d ⟨0, hn⟩) ≤ P ^ (n - 1) * √(d ⟨n - 1, by omega⟩)) :
    realHeight y ≤ (1 + n ^ 3 * 4 ^ n * B + n ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n * B) * P ^ (n - 1) := by
  set g : Matrix (Fin n) (Fin n) ℝ := (y : Matrix (Fin n) (Fin n) ℝ)
  have hs0 := Real.sqrt_pos.mpr (h.pos ⟨0, hn⟩)
  have hsL := Real.sqrt_pos.mpr (h.pos ⟨n - 1, by omega⟩)
  have hPn : 1 ≤ P ^ (n - 1) := one_le_pow₀ hP
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB1
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have e1 : ∀ q s, |g q s| ≤ n * 4 ^ n * B * P ^ (n - 1) := by
    intro q s
    have h1 := h.abs_g_le q s
    have h2 := h.sqrt_d_le (i := ⟨0, hn⟩) (j := q) (by rw [Fin.le_def]; dsimp only; omega)
    have h3 : √(d ⟨0, hn⟩) ≤ P ^ (n - 1) * B :=
      ht.trans (mul_le_mul_of_nonneg_left hB1 (by positivity))
    calc |g q s| ≤ n * 2 ^ n * √(d q) := h1
      _ ≤ n * 2 ^ n * (2 ^ n * (P ^ (n - 1) * B)) := by gcongr; exact h2.trans (by gcongr)
      _ = n * 4 ^ n * B * P ^ (n - 1) := by rw [h4]; ring
  have hLinv : 1 / √(d ⟨n - 1, by omega⟩) ≤ P ^ (n - 1) * B := by
    have : 1 / √(d ⟨n - 1, by omega⟩) ≤ P ^ (n - 1) * (1 / √(d ⟨0, hn⟩)) := by
      rw [mul_one_div, div_le_div_iff₀ hsL hs0]
      linarith
    exact this.trans (mul_le_mul_of_nonneg_left hB2 (by positivity))
  have e2 : ∀ r p, |g⁻¹ r p| ≤ n * (n + 1 : ℝ) ^ n * 4 ^ n * B * P ^ (n - 1) := by
    intro r p
    have h1 := h.abs_inv_le r p
    have hsp := Real.sqrt_pos.mpr (h.pos p)
    have h2 := h.sqrt_d_le (i := p) (j := ⟨n - 1, by omega⟩) (by rw [Fin.le_def]; dsimp only; omega)
    have h3 : 1 / √(d p) ≤ 2 ^ n * (1 / √(d ⟨n - 1, by omega⟩)) := by
      rw [mul_one_div, div_le_div_iff₀ hsp hsL]
      linarith
    calc |g⁻¹ r p| ≤ n * (n + 1 : ℝ) ^ n * 2 ^ n / √(d p) := h1
      _ = n * (n + 1 : ℝ) ^ n * 2 ^ n * (1 / √(d p)) := by ring
      _ ≤ n * (n + 1 : ℝ) ^ n * 2 ^ n * (2 ^ n * (P ^ (n - 1) * B)) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = n * (n + 1 : ℝ) ^ n * 4 ^ n * B * P ^ (n - 1) := by rw [h4]; ring
  rw [realHeight_eq, Matrix.coe_units_inv]
  have a1 := absSum_le_of e1
  have a2 := absSum_le_of e2
  calc 1 + absSum g + absSum g⁻¹ ≤ P ^ (n - 1) + n * (n * (n * 4 ^ n * B * P ^ (n - 1))) +
        n * (n * (n * (n + 1 : ℝ) ^ n * 4 ^ n * B * P ^ (n - 1))) := by linarith
    _ = _ := by ring

theorem decay_det_of (hn : 2 ≤ n) {φ : Fn n} {h : GL (Fin n) FiniteAdeles}
    (hdec0 : ∃ N : ℕ, ∀ (a : ℕ) (ha : 0 < a) (han : a < n) (m : ℕ), ∃ C : ℝ, ∀ y ∈ siegel n,
      ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
        (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) ^ m) {r : ℝ} (hr : 0 < r)
    (M : ℕ) : ∃ C : ℝ, ∀ y ∈ siegel n, 1 / r ≤ |(y : Matrix (Fin n) (Fin n) ℝ).det| →
      |(y : Matrix (Fin n) (Fin n) ℝ).det| ≤ r → ‖φ (y, h)‖ * realHeight y ^ M ≤ C := by
  obtain ⟨N, hdec⟩ := hdec0
  set m := (n - 1) * (N + M) with hm
  have hC : ∀ a : Fin (n - 1), ∃ C : ℝ, ∀ y ∈ siegel n, ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
      (√(sdiag y ⟨a.1 + 1, by omega⟩) / √(sdiag y ⟨a.1, by omega⟩)) ^ m := by
    intro a
    obtain ⟨C, hC⟩ := hdec (a.1 + 1) (Nat.succ_pos _) (by omega) m
    exact ⟨C, fun y hy => by simpa using hC y hy⟩
  choose C hC using hC
  set B := max 1 (2 ^ (n * n) * r)
  set K := 1 + n ^ 3 * 4 ^ n * B + n ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n * B
  set Ct := ∑ a, |C a|
  have hn0 : 0 < n := by omega
  have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Ct * K ^ (N + M) * 2 ^ m, fun y hy hr1 hr2 => ?_⟩
  obtain ⟨U, k, hI⟩ := siegel_iwasawa hy
  have hne : (univ : Finset (Fin (n - 1))).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨a₀, -, hmin⟩ := exists_min_image univ
    (fun a : Fin (n - 1) => √(sdiag y ⟨a.1 + 1, by omega⟩) / √(sdiag y ⟨a.1, by omega⟩)) hne
  set Q := √(sdiag y ⟨a₀.1 + 1, by omega⟩) / √(sdiag y ⟨a₀.1, by omega⟩) with hQdef
  have hx := Real.sqrt_pos.mpr (hI.pos ⟨a₀.1 + 1, by omega⟩)
  have hyp := Real.sqrt_pos.mpr (hI.pos ⟨a₀.1, by omega⟩)
  have hQ0 : 0 < Q := div_pos hx hyp
  have hQ2 : Q ≤ 2 := by
    rw [hQdef, div_le_iff₀ hyp]
    have hrat := hI.ratio ⟨a₀.1, by omega⟩ ⟨a₀.1 + 1, by omega⟩ rfl
    have e1 := Real.sq_sqrt (hI.pos ⟨a₀.1 + 1, by omega⟩).le
    have e2 := Real.sq_sqrt (hI.pos ⟨a₀.1, by omega⟩).le
    nlinarith
  set P := max 1 (1 / Q)
  have hP1 : 1 ≤ P := le_max_left _ _
  have hP0 : 0 < P := by linarith
  have hPQ : 1 / P ≤ Q := (one_div_le hQ0 hP0).mp (le_max_right _ _)
  have hQP : Q ≤ 2 / P := by
    rw [le_div_iff₀ hP0]
    rcases le_total 1 (1 / Q) with h1 | h1
    · rw [show P = 1 / Q from max_eq_right h1]
      rw [mul_one_div_cancel hQ0.ne']
      norm_num
    · rw [show P = 1 from max_eq_left h1]
      linarith
  have hq : ∀ j : ℕ, (hj : j + 1 < n) →
      √(sdiag y ⟨j, by omega⟩) ≤ P * √(sdiag y ⟨j + 1, hj⟩) := by
    intro j hj
    have h1 := hmin ⟨j, by omega⟩ (mem_univ _)
    have hsj := Real.sqrt_pos.mpr (hI.pos ⟨j, by omega⟩)
    have h2 : 1 / P ≤ √(sdiag y ⟨j + 1, hj⟩) / √(sdiag y ⟨j, by omega⟩) := hPQ.trans h1
    rw [div_le_div_iff₀ hP0 hsj] at h2
    linarith
  have ht := hI.tele hP0 hq (n - 1) (by omega)
  have hH := hI.height_le hn0 hP1 (hI.sqrt_last_le hn0 hr2) (hI.inv_sqrt_first_le hn0 hr hr1) ht
  have hφb := hC a₀ y hy
  set H := realHeight y
  have hH1 : 1 ≤ H := one_le_realHeight y
  have hCa : C a₀ ≤ Ct := (le_abs_self _).trans
    (single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _) (mem_univ a₀))
  have hCt0 : 0 ≤ Ct := sum_nonneg fun a _ => abs_nonneg _
  have hQm : Q ^ m ≤ (2 / P) ^ m := pow_le_pow_left₀ hQ0.le hQP m
  have hHN : H ^ (N + M) ≤ (K * P ^ (n - 1)) ^ (N + M) :=
    pow_le_pow_left₀ (by linarith) hH (N + M)
  have key : (K * P ^ (n - 1)) ^ (N + M) * (2 / P) ^ m = K ^ (N + M) * 2 ^ m := by
    rw [mul_pow, ← pow_mul, div_pow, ← hm]
    field_simp
  calc ‖φ (y, h)‖ * H ^ M ≤ C a₀ * H ^ N * Q ^ m * H ^ M :=
        mul_le_mul_of_nonneg_right hφb (by positivity)
    _ ≤ Ct * H ^ N * Q ^ m * H ^ M := by gcongr
    _ = Ct * (H ^ (N + M) * Q ^ m) := by ring
    _ ≤ Ct * ((K * P ^ (n - 1)) ^ (N + M) * (2 / P) ^ m) := by gcongr
    _ = Ct * K ^ (N + M) * 2 ^ m := by rw [key]; ring

theorem cusp_decay_det {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (h : GL (Fin n) FiniteAdeles) {r : ℝ} (hr : 0 < r)
    (M : ℕ) : ∃ C : ℝ, ∀ y ∈ siegel n, 1 / r ≤ |(y : Matrix (Fin n) (Fin n) ℝ).det| →
      |(y : Matrix (Fin n) (Fin n) ℝ).det| ≤ r → ‖φ (y, h)‖ * realHeight y ^ M ≤ C :=
  decay_det_of hn (cusp_rapid_decay hVW hn hφ hc h) hr M

end Selberg.Automorphic.Reduce
