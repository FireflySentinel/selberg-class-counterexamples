module

public import SelbergOrthogonality.Radial.Strip.Main
public import SelbergOrthogonality.Radial.GridLemma

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial
open Selberg.Interpolation

variable {D : Levels} {Ps : ℝ}

theorem gint_cell {d Q a b G η : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (ha : 0 ≤ a) (hab : a ≤ b)
    (hG : 0 ≤ G) (hη : 0 ≤ η) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ s, 0 < s → |g s| ≤ gam d Q G η s) :
    IntegrableOn (fun s => g s * (Ωc d * s ^ (d-1))) (Ioc (rad d Q a) (rad d Q b)) ∧
      ∫ s in Ioc (rad d Q a) (rad d Q b), |g s * (Ωc d * s ^ (d-1))| ≤
        G * (1 + b) ^ η * Ωc d * (b - a) / (d * Q) := by
  have hd0 : 0 < d := by linarith
  have hΩ : 0 ≤ Ωc d := (Ωc_pos hd0).le
  obtain ⟨hi, hI⟩ := int_ord hd hQ ha hab hG hη
  have hb : ∀ s ∈ Ioc (rad d Q a) (rad d Q b), |g s * (Ωc d * s ^ (d-1))| ≤
      gam d Q G η s * (Ωc d * s ^ (d-1)) := fun s hs => by
    have hs0 : 0 < s := lt_of_le_of_lt (rad_nonneg d hQ ha) hs.1
    rw [abs_mul, abs_of_nonneg (mul_nonneg hΩ (rpow_nonneg hs0.le _))]
    exact mul_le_mul_of_nonneg_right (hg s hs0) (mul_nonneg hΩ (rpow_nonneg hs0.le _))
  have hm : Measurable fun s => g s * (Ωc d * s ^ (d-1)) :=
    hgm.mul (measurable_const.mul (measurable_id.pow_const _))
  obtain ⟨h1, -⟩ := intOn_of_le measurableSet_Ioc hi hm hb
  obtain ⟨-, h2⟩ := intOn_of_le (f := fun s => |g s * (Ωc d * s ^ (d-1))|) measurableSet_Ioc hi
    (continuous_abs.measurable.comp hm) fun s hs => by
      simp only [abs_abs]; exact hb s hs
  exact ⟨h1, h2.trans hI⟩

theorem tv_cell {d Q a b G E η : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (ha : 0 ≤ a) (hab : a ≤ b)
    (hG : 0 ≤ G) (hE : 0 ≤ E) (hη : 0 ≤ η) {g : ℝ → ℝ} {e : ℕ → ℝ} (hgm : Measurable g)
    (hg : ∀ s, 0 < s → |g s| ≤ gam d Q G η s) (he : ∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) (c : Cell)
    (hca : c.a = a) (hcb : c.b = b) :
    TVc d Q c g e ≤ G * (1 + b) ^ η * Ωc d * (b - a) / (d * Q) + E * b ^ η * (b - a + 1) := by
  have h1 := (gint_cell hd hQ ha hab hG hη hgm hg).2
  have h2 := atoms_sum_le ha hab hE hη zero_le_one he
  unfold TVc rI atoms
  rw [hca, hcb]
  simp only [mul_one, one_mul] at h2
  linarith

def Cz (d : ℝ) (k : ℕ) (B σ : ℝ) : ℝ :=
  B * 2 ^ k * (2 / π) ^ (d / 2 * σ) * Real.Gamma (d / 2 * σ + k / 2)

def Wm (D : Levels) (Ps d Q K C G E η σ : ℝ) (m i : ℕ) : ℝ :=
  (1 + K) * C * ((Ps * 2 ^ m) / Q) ^ (-σ) * (Ps * 2 ^ m) ^ (-(D.u i * D.k)) *
    ((D.len (Ps * 2 ^ m) i + 1) * (1 + 2 * (Ps * 2 ^ m)) ^ η * (G * Ωc d / (d * Q) + E))

theorem rad_neg_pow {d Q a σ : ℝ} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 ≤ a) :
    rad d Q a ^ (-(2 * (d / 2 * σ))) = (a / Q) ^ (-σ) := by
  unfold rad
  rw [← rpow_mul (div_nonneg ha hQ.le)]
  congr 1
  field_simp

theorem mcell_le {d Q G E η K B : ℝ} (hd : 3 ≤ d) (hQ : 1 ≤ Q) (hPs : 4 ≤ Ps)
    (hu0 : 1 / d ≤ D.u 0) (hη : 0 ≤ η) (hG : 0 ≤ G) (hE : 0 ≤ E) (hK0 : 0 ≤ K) (hB : 0 ≤ B)
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ,
      |iteratedDeriv D.k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
        B * (2 * π * y) ^ ((D.k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    {g : ℝ → ℝ} {e : ℕ → ℝ} (hgm : Measurable g) (hg : ∀ s, 0 < s → |g s| ≤ gam d Q G η s)
    (he : ∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) {m i j : ℕ} {lam : ℝ}
    (hgood : (gcell D Ps (some (m, i, j))).Good d Q D.k lam)
    (hW : ∀ s ∈ Icc (rad d Q (gcell D Ps (some (m, i, j))).a) (rad d Q (gcell D Ps (some (m, i, j))).b),
      ∑ p ∈ (gcell D Ps (some (m, i, j))).S, |(gcell D Ps (some (m, i, j))).wt d Q D.k p s| ≤ K)
    (ho : D.Retained (Ps * 2 ^ m) i j) {w : ℂ} (hw : 0 < w.re) :
    ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (((d / 2 : ℝ) : ℂ) * w - 1) •
        (thcell d Q D.k (gcell D Ps (some (m, i, j))) g e y : ℂ)‖ ≤
      Wm D Ps d Q K (Cz d D.k B w.re) G E η w.re m i := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hk : 1 ≤ D.k := by have := D.two_le; omega
  obtain ⟨hP, ha, hY1, hY2, hb, hu, hu1, -⟩ := ord_facts (D := D) (by linarith) ho
  set P := Ps * 2 ^ m
  set a := D.left P i j
  set Y := D.len P i
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hY0 : 0 < Y := D.len_pos hP0 i
  obtain ⟨hα, -, -, hratio, -⟩ := geom_ord (by linarith) hQ hP ha hY1 hY2 hb (hu0.trans hu) hu1
  have hca : (gcell D Ps (some (m, i, j))).a = a := rfl
  have hcb : (gcell D Ps (some (m, i, j))).b = a + Y := rfl
  have hgi : IntegrableOn (fun t => g t * (Ωc d * t ^ (d - 1))) (rI d Q (gcell D Ps (some (m, i, j)))) := by
    unfold rI; rw [hca, hcb]
    exact (gint_cell (by linarith) hQ0 ha0.le (by linarith) hG hη hgm hg).1
  have hz : 0 < ((((d / 2 : ℝ) : ℂ) * w)).re := by
    rw [Complex.re_ofReal_mul]; positivity
  have h1 := thcell_mellin_le' hd0 hQ0 hk hgood (by rw [hca]; exact ha0) hgi hB hBd hW e hz
  rw [Complex.re_ofReal_mul, hca, hcb] at h1
  refine h1.trans ?_
  have hTV := tv_cell (by linarith) hQ0 ha0.le (show a ≤ a + Y by linarith) hG hE hη hgm hg he
    (gcell D Ps (some (m, i, j))) hca hcb
  have hTV0 : 0 ≤ TVc d Q (gcell D Ps (some (m, i, j))) g e := by
    unfold TVc
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hpow1 : (1 + (a + Y)) ^ η ≤ (1 + 2 * P) ^ η := rpow_le_rpow (by linarith) (by linarith) hη
  have hpow2 : (a + Y) ^ η ≤ (1 + 2 * P) ^ η := rpow_le_rpow (by linarith) (by linarith) hη
  have hΩ : 0 ≤ Ωc d := (Ωc_pos hd0).le
  have hTV' : TVc d Q (gcell D Ps (some (m, i, j))) g e ≤
      (Y + 1) * (1 + 2 * P) ^ η * (G * Ωc d / (d * Q) + E) := by
    refine hTV.trans ?_
    rw [show a + Y - a = Y by ring]
    have hp0 : 0 ≤ (1 + (a + Y)) ^ η := rpow_nonneg (by linarith) _
    have hq0 : 0 ≤ (a + Y) ^ η := rpow_nonneg (by linarith) _
    have e1 : G * (1 + (a + Y)) ^ η * Ωc d * Y / (d * Q) =
        Y * (1 + (a + Y)) ^ η * (G * Ωc d / (d * Q)) := by ring
    have hX0 : 0 ≤ G * Ωc d / (d * Q) := by positivity
    have i1 : Y * (1 + (a + Y)) ^ η * (G * Ωc d / (d * Q)) ≤
        (Y + 1) * (1 + 2 * P) ^ η * (G * Ωc d / (d * Q)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hpow1 hp0 (by linarith)) hX0
    have i2 : E * (a + Y) ^ η * (Y + 1) ≤ (Y + 1) * (1 + 2 * P) ^ η * E := by
      rw [show E * (a + Y) ^ η * (Y + 1) = (Y + 1) * (a + Y) ^ η * E by ring]
      gcongr
    rw [e1]
    linarith
  have hrad : rad d Q a ^ (-(2 * (d / 2 * w.re))) ≤ (P / Q) ^ (-w.re) := by
    rw [rad_neg_pow hd0 hQ0 ha0.le]
    exact rpow_le_rpow_of_nonpos (by positivity) (div_le_div_of_nonneg_right ha hQ0.le)
      (by linarith)
  have hrat0 : 0 ≤ (rad d Q (a + Y) - rad d Q a) / rad d Q a := by
    have := Cell.rad_mono hd0 hQ0 ha0.le (show a ≤ a + Y by linarith)
    exact div_nonneg (by linarith) hα.le
  have hk' : ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ D.k ≤ P ^ (-(D.u i * D.k)) := by
    calc ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ D.k ≤ (P ^ (-D.u i)) ^ D.k :=
          pow_le_pow_left₀ hrat0 hratio _
      _ = P ^ (-(D.u i * D.k)) := by
          rw [← rpow_natCast, ← rpow_mul hP0.le]; ring_nf
  have hC : 0 ≤ (1 + K) * Cz d D.k B w.re := by
    unfold Cz
    have := Real.Gamma_pos_of_pos (show 0 < d / 2 * w.re + (D.k : ℝ) / 2 by positivity)
    positivity
  unfold Wm Cz at *
  have hr0 : 0 ≤ rad d Q a ^ (-(2 * (d / 2 * w.re))) := rpow_nonneg hα.le _
  calc (1 + K) * (B * 2 ^ D.k * (2 / π) ^ (d / 2 * w.re) * Real.Gamma (d / 2 * w.re + ↑D.k / 2)) *
        rad d Q a ^ (-(2 * (d / 2 * w.re))) *
        ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ D.k *
        TVc d Q (gcell D Ps (some (m, i, j))) g e
      ≤ (1 + K) * (B * 2 ^ D.k * (2 / π) ^ (d / 2 * w.re) * Real.Gamma (d / 2 * w.re + ↑D.k / 2)) *
        (P / Q) ^ (-w.re) * P ^ (-(D.u i * D.k)) *
        ((Y + 1) * (1 + 2 * P) ^ η * (G * Ωc d / (d * Q) + E)) := by
        gcongr
    _ = _ := rfl

open Classical in
theorem mlev_le {d Q K C G E η σ ς : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hPs : 1 ≤ Ps) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hG : 0 ≤ G) (hE : 0 ≤ E) (_hσ : 0 ≤ σ) (hς : 0 ≤ ς)
    (hexp : 1 + η - σ - D.u 0 * D.k ≤ -ς) (m : ℕ) :
    ∑ i ∈ Finset.range (D.M + 1),
      (((Finset.range (D.count (Ps * 2 ^ m) i)).filter (D.Retained (Ps * 2 ^ m) i)).card : ℝ) *
        Wm D Ps d Q K C G E η σ m i ≤
      (D.M + 1) * (2 * 3 ^ η * (1 + K) * C * Q ^ σ * (G * Ωc d / (d * Q) + E)) *
        ((2:ℝ) ^ (-ς)) ^ m := by
  have hP := scale_pos hPs m
  have hP0 : 0 < Ps * 2 ^ m := by linarith
  have hd0 : 0 < d := by linarith
  have hΩ : 0 ≤ Ωc d := (Ωc_pos hd0).le
  set P := Ps * 2 ^ m
  set X := G * Ωc d / (d * Q) + E
  have hX : 0 ≤ X := by positivity
  have hterm : ∀ i ∈ Finset.range (D.M + 1),
      (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ) *
        Wm D Ps d Q K C G E η σ m i ≤
      2 * 3 ^ η * (1 + K) * C * Q ^ σ * X * ((2:ℝ) ^ (-ς)) ^ m := by
    intro i hi
    have hiM : i ≤ D.M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set c := (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hcc : c ≤ D.count P i := by
      simp only [c]
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    have hY1 : 1 ≤ D.len P i :=
      (one_le_rpow hP (by linarith [(u_le_last D hiM).trans D.last.le])).trans (len_ge hP i)
    have hcY : c * (D.len P i + 1) ≤ 2 * P := by
      have h := D.count_mul_len (P := P) i
      have h2 : c * (D.len P i + 1) ≤ (D.count P i : ℝ) * (D.len P i + 1) :=
        mul_le_mul_of_nonneg_right hcc (by linarith)
      nlinarith
    have h3 : (1 + 2 * P) ^ η ≤ 3 ^ η * P ^ η := by
      rw [← mul_rpow (by norm_num) hP0.le]
      exact rpow_le_rpow (by linarith) (by linarith) hη
    have hu : D.u 0 * D.k ≤ D.u i * D.k :=
      mul_le_mul_of_nonneg_right (D.mono.monotone (Nat.zero_le i)) (Nat.cast_nonneg _)
    have hPQ : (P / Q) ^ (-σ) = Q ^ σ * P ^ (-σ) := by
      rw [div_rpow hP0.le hQ.le, rpow_neg hP0.le, rpow_neg hQ.le]; field_simp
    have hexpi : P * P ^ (-σ) * P ^ (-(D.u i * D.k)) * P ^ η ≤ ((2:ℝ) ^ (-ς)) ^ m := by
      have e0 : P * P ^ (-σ) * P ^ (-(D.u i * D.k)) * P ^ η = P ^ (1 + -σ + -(D.u i * D.k) + η) := by
        rw [rpow_add hP0, rpow_add hP0, rpow_add hP0, rpow_one]
      rw [e0, ← pow_two_neg]
      calc P ^ (1 + -σ + -(D.u i * D.k) + η) ≤ P ^ (-ς) :=
            rpow_le_rpow_of_exponent_le hP (by linarith)
        _ ≤ ((2:ℝ) ^ m) ^ (-ς) := by
            apply rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
            simp only [P]; exact le_mul_of_one_le_left (by positivity) hPs
    have hp1 : 0 ≤ P ^ (-σ) := rpow_nonneg hP0.le _
    have hp2 : 0 ≤ P ^ (-(D.u i * D.k)) := rpow_nonneg hP0.le _
    have hpη : 0 ≤ (1 + 2 * P) ^ η := rpow_nonneg (by linarith) _
    have hQσ : 0 ≤ Q ^ σ := rpow_nonneg hQ.le _
    calc c * Wm D Ps d Q K C G E η σ m i
        = (1 + K) * C * Q ^ σ * P ^ (-σ) * P ^ (-(D.u i * D.k)) *
            (c * (D.len P i + 1)) * (1 + 2 * P) ^ η * X := by
          unfold Wm; rw [hPQ]; ring
      _ ≤ (1 + K) * C * Q ^ σ * P ^ (-σ) * P ^ (-(D.u i * D.k)) * (2 * P) * (3 ^ η * P ^ η) * X := by
          gcongr
      _ = 2 * 3 ^ η * (1 + K) * C * Q ^ σ * X *
            (P * P ^ (-σ) * P ^ (-(D.u i * D.k)) * P ^ η) := by ring
      _ ≤ 2 * 3 ^ η * (1 + K) * C * Q ^ σ * X * ((2:ℝ) ^ (-ς)) ^ m := by gcongr
  calc _ ≤ ∑ i ∈ Finset.range (D.M + 1), 2 * 3 ^ η * (1 + K) * C * Q ^ σ * X * ((2:ℝ) ^ (-ς)) ^ m :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem mellin_summable (D : Levels) {d Q G E η K B : ℝ} (hd : 3 ≤ d) (hQ : 1 ≤ Q)
    (hPs : 4 ≤ Ps) (hu0 : 1 / d ≤ D.u 0) (hη : 0 ≤ η) (hG : 0 ≤ G) (hE : 0 ≤ E) (hK0 : 0 ≤ K)
    (hB : 0 ≤ B)
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ,
      |iteratedDeriv D.k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
        B * (2 * π * y) ^ ((D.k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps)
    (hW : ∀ o : Idx D Ps, ∀ s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b),
      ∑ p ∈ (gcell D Ps o.1).S, |(gcell D Ps o.1).wt d Q D.k p s| ≤ K)
    {g : ℝ → ℝ} {e : ℕ → ℝ} (hgm : Measurable g) (hg : ∀ s, 0 < s → |g s| ≤ gam d Q G η s)
    (he : ∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) (hku : 1 + η < D.u 0 * D.k) {w : ℂ} (hw : 0 < w.re) :
    Summable fun o : Idx D Ps => ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (((d / 2 : ℝ) : ℂ) * w - 1) •
      (thcell d Q D.k (gcell D Ps o.1) g e y : ℂ)‖ := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hk : 0 < D.k := by have := D.two_le; omega
  set f : Idx D Ps → ℝ := fun o => ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (((d / 2 : ℝ) : ℂ) * w - 1) •
      (thcell d Q D.k (gcell D Ps o.1) g e y : ℂ)‖
  have hf0 : ∀ o, 0 ≤ f o := fun o => integral_nonneg fun _ => norm_nonneg _
  set C := Cz d D.k B w.re
  have hC : 0 ≤ C := by
    unfold C Cz
    have := Real.Gamma_pos_of_pos (show 0 < d / 2 * w.re + (D.k : ℝ) / 2 by positivity)
    positivity
  set ς := D.u 0 * D.k - 1 - η
  have hς : 0 < ς := by simp only [ς]; linarith
  set r : ℝ := (2:ℝ) ^ (-ς)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set Z : ℕ → ℝ := fun m => (D.M + 1) * (2 * 3 ^ η * (1 + K) * C * Q ^ w.re *
    (G * Ωc d / (d * Q) + E)) * r ^ m
  have hΩ : 0 ≤ Ωc d := (Ωc_pos hd0).le
  have hZ0 : ∀ m, 0 ≤ Z m := fun m => by
    simp only [Z]; have := rpow_nonneg hQ0.le w.re; positivity
  have hZs : Summable Z := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hWm0 : ∀ m i, 0 ≤ Wm D Ps d Q K C G E η w.re m i := fun m i => by
    have hP := scale_pos (show (1:ℝ) ≤ Ps by linarith) m
    have hl := D.len_pos (by linarith : 0 < Ps * 2 ^ m) i
    unfold Wm
    have : 0 ≤ ((Ps * 2 ^ m) / Q) ^ (-w.re) := rpow_nonneg (by positivity) _
    have : 0 ≤ (Ps * 2 ^ m) ^ (-(D.u i * D.k)) := rpow_nonneg (by linarith) _
    have : 0 ≤ (1 + 2 * (Ps * 2 ^ m)) ^ η := rpow_nonneg (by linarith) _
    positivity
  have hbound : ∀ F : Finset (Idx D Ps), ∑ o ∈ F, f o ≤ f (inone D Ps) + ∑' m, Z m :=
    sum_idx_le hf0 hWm0 le_rfl
      (fun m i j h => mcell_le hd hQ hPs hu0 hη hG hE hK0 hB hBd hgm hg he
        (gcell_good (d := d) (by linarith) hQ0 hk (by linarith) hinit hlev ⟨some (m, i, j), h⟩)
        (hW ⟨some (m, i, j), h⟩) h hw)
      (fun m => mlev_le (by linarith) hQ0 (by linarith) hη hK0 hC hG hE hw.le hς.le
        (by simp only [ς]; linarith) m)
      hZs hZ0
  exact summable_of_sum_le hf0 hbound

theorem gcell_prime (hPs : 1 ≤ Ps) (hk : 0 < D.k) (o : Idx D Ps) :
    ∀ p ∈ (gcell D Ps o.1).S, p.Prime := by
  obtain ⟨o, ho⟩ := o
  intro p hp
  match o, ho, hp with
  | none, _, hp =>
    obtain ⟨-, -, -, h, -⟩ := mem_pcell hk (by linarith : (0:ℝ) < Ps / 2) hp
    exact h
  | some (m, i, j), _, hp =>
    obtain ⟨-, -, -, h, -⟩ := mem_pcell hk (D.len_pos (by have := scale_pos hPs m; linarith) i) hp
    exact h

theorem gcell_gbound (D : Levels) {d Q Gb η : ℝ} (hd : 3 ≤ d) (hQ : 1 ≤ Q) (hPs : 4 ≤ Ps)
    (hη : 0 ≤ η) (hGb : 0 ≤ Gb) (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps) {g : ℝ → ℝ}
    (hg : ∀ s, 0 < s → |g s| ≤ gam d Q Gb η s) (o : Idx D Ps) :
    ∀ t ∈ rI d Q (gcell D Ps o.1), |g t| ≤ Gb * (1 + (gcell D Ps o.1).b) ^ η := fun t ht => by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hk : 0 < D.k := by have := D.two_le; omega
  have ha := (gcell_good (d := d) (by linarith) hQ0 hk (by linarith) hinit hlev o).a_nonneg
  have ht0 : 0 < t := rI_sub hQ0 ha ht
  refine (hg t ht0).trans ?_
  unfold gam
  have hb0 : 0 ≤ (gcell D Ps o.1).b := ha.trans
    (gcell_good (d := d) (by linarith) hQ0 hk (by linarith) hinit hlev o).a_lt.le
  have hx : Q * t ^ d ≤ (gcell D Ps o.1).b := by
    have := ht.2
    have h1 : t ^ d ≤ rad d Q (gcell D Ps o.1).b ^ d :=
      rpow_le_rpow ht0.le this hd0.le
    rw [rad_rpow_d hd0 hQ0 hb0] at h1
    have := mul_le_mul_of_nonneg_left h1 hQ0.le
    rwa [mul_div_cancel₀ _ hQ0.ne'] at this
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) hη) hGb

theorem strip_grid (D : Levels) {d Q Gb E η K B : ℝ} (hd : 3 ≤ d) (hQ : 1 ≤ Q)
    (hPs : 4 ≤ Ps) (hu0 : 1 / d ≤ D.u 0) (hη : 0 ≤ η) (hGb : 0 ≤ Gb) (hE : 0 ≤ E) (hK0 : 0 ≤ K)
    (hB : 0 ≤ B)
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ,
      |iteratedDeriv D.k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
        B * (2 * π * y) ^ ((D.k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps)
    (hW : ∀ o : Idx D Ps, ∀ s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b),
      ∑ p ∈ (gcell D Ps o.1).S, |(gcell D Ps o.1).wt d Q D.k p s| ≤ K)
    (hku : 1 + η < D.u 0 * D.k)
    {a : Coeff} (hr : RealCoeff a) (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2) {f G : ℝ → ℝ} (hG : Symmetric d Q (G, 0))
    {ξ : ℝ} {N : Idx D Ps → ℝ → ℝ} {γ : ℝ → ℝ}
    (hdom : (gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
      (by have := D.two_le; omega) (by linarith) hinit hlev).Dom ξ N γ
        (fun s => -(f s + G s)) (comp a))
    (hf : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * f s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (hGi : ∀ y, 0 < y → IntegrableOn (fun s => exp (-π * y * s^2) * G s * (Ωc d * s ^ (d-1))) (Ioi 0))
    (eqf : ∀ t, f t = jker d (rad d Q 1 * t) + (gscheme (d := d) (Q := Q) D Ps (by linarith)
      (by linarith) (by have := D.two_le; omega) (by linarith) hinit hlev).T
        (fun s => -(f s + G s)) (comp a) t)
    (eqb : ∀ p, p.Prime → (a p).re = (gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
      (by have := D.two_le; omega) (by linarith) hinit hlev).Dr (fun s => f s + G s)
        (fun n => -comp a n) p)
    (hg : ∀ s, 0 < s → |f s + G s| ≤ gam d Q Gb η s)
    (he : ∀ n : ℕ, |comp a n| ≤ E * (n:ℝ) ^ η) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Lnu d Q (0, fun n => (a n).re) s =
      Lnu d Q (G, fun _ => 0) s +
        Cf d Q s * Efun d Q D.k (gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
          (by have := D.two_le; omega) (by linarith) hinit hlev) (fun t => -(f t + G t)) (comp a) s +
        Cf d Q (1 - s) * Efun d Q D.k (gscheme (d := d) (Q := Q) D Ps (by linarith) (by linarith)
          (by have := D.two_le; omega) (by linarith) hinit hlev) (fun t => -(f t + G t)) (comp a)
            (1 - s) := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hk : 0 < D.k := by have := D.two_le; omega
  have hgL : ∀ t, 0 < t → |(fun s => -(f s + G s)) t| ≤ gam d Q Gb η t := fun t ht => by
    simp only [abs_neg]; exact hg t ht
  exact strip_main _ (gcell_prime (by linarith) hk) (by linarith) hQ0 hr hm hp hG hdom hf hGi
    eqf eqb (fun o => ⟨_, gcell_gbound D hd hQ hPs hη hGb hinit hlev hg o⟩) hs0 hs1
    (fun w hw0 _ => mellin_summable D hd hQ hPs hu0 hη hGb hE hK0 hB hBd hinit hlev hW hdom.meas
      hgL he hku hw0)

end Selberg.Radial
