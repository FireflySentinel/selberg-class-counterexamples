module

public import SelbergOrthogonality.Radial.Strip.MellinCell

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

def kap (d Q : ℝ) (k : ℕ) (c : Cell) (y t : ℝ) : ℝ :=
  Real.exp (-π * y * t ^ 2) - ∑ p ∈ c.S, c.wt d Q k p t * Real.exp (-π * y * rad d Q p ^ 2)

theorem thcell_kernel {d Q : ℝ} {k : ℕ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun t => g t * (Ωc d * t ^ (d - 1))) (rI d Q c)) (e : ℕ → ℝ) {y : ℝ}
    (hy : 0 ≤ y) :
    thcell d Q k c g e y = (∫ t in rI d Q c, kap d Q k c y t * g t * (Ωc d * t ^ (d - 1))) +
      ∑ n ∈ atoms c, e n * kap d Q k c y (rad d Q n) := by
  have hE : IntegrableOn (fun t => Real.exp (-π * y * t ^ 2) * g t * (Ωc d * t ^ (d - 1)))
      (rI d Q c) := by
    refine hgi.norm.mono' ?_ (ae_of_all _ fun t => ?_)
    · have hc : Continuous fun t : ℝ => Real.exp (-π * y * t ^ 2) := by fun_prop
      have := (hc.aestronglyMeasurable (μ := volume.restrict (rI d Q c))).mul
        hgi.aestronglyMeasurable
      refine this.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.mul_apply]; ring
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-π * y * t ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ π * y := mul_nonneg pi_pos.le hy
        have h2 : 0 ≤ π * y * t ^ 2 := mul_nonneg h1 (sq_nonneg t)
        linarith [show -π * y * t ^ 2 = -(π * y * t ^ 2) by ring]
      exact mul_le_of_le_one_left (abs_nonneg _) this
  have hW : ∀ p ∈ c.S, IntegrableOn (fun t => c.wt d Q k p t * g t * (Ωc d * t ^ (d - 1)) *
      Real.exp (-π * y * rad d Q p ^ 2)) (rI d Q c) := fun p _ =>
    (int_wt (c := c) (k := k) hd hQ hgi p).mul_const _
  unfold thcell kap Dcell
  have e1 : ∑ p ∈ c.S, ((∫ t in rI d Q c, c.wt d Q k p t * g t * (Ωc d * t ^ (d - 1))) +
      ∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n) * Real.exp (-π * y * rad d Q p ^ 2) =
      (∫ t in rI d Q c, ∑ p ∈ c.S, c.wt d Q k p t * g t * (Ωc d * t ^ (d - 1)) *
        Real.exp (-π * y * rad d Q p ^ 2)) +
      ∑ n ∈ atoms c, e n * ∑ p ∈ c.S, c.wt d Q k p (rad d Q n) *
        Real.exp (-π * y * rad d Q p ^ 2) := by
    rw [integral_finsetSum _ hW]
    simp_rw [add_mul, Finset.sum_add_distrib, ← integral_mul_const, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => by ring
  rw [e1]
  have e2 : (∫ t in rI d Q c, (Real.exp (-π * y * t ^ 2) - ∑ p ∈ c.S, c.wt d Q k p t *
      Real.exp (-π * y * rad d Q p ^ 2)) * g t * (Ωc d * t ^ (d - 1))) =
      (∫ t in rI d Q c, Real.exp (-π * y * t ^ 2) * g t * (Ωc d * t ^ (d - 1))) -
      ∫ t in rI d Q c, ∑ p ∈ c.S, c.wt d Q k p t * g t * (Ωc d * t ^ (d - 1)) *
        Real.exp (-π * y * rad d Q p ^ 2) := by
    rw [← integral_sub hE (integrable_finsetSum _ hW)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Finset.sum_mul, sub_mul]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e2]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

def TVc (d Q : ℝ) (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) : ℝ :=
  (∫ t in rI d Q c, |g t * (Ωc d * t ^ (d - 1))|) + ∑ n ∈ atoms c, |e n|

theorem thcell_abs {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hk : 1 ≤ k)
    (hc : c.Good d Q k lam) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun t => g t * (Ωc d * t ^ (d - 1))) (rI d Q c)) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ, |iteratedDeriv k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
      B * (2 * π * y) ^ ((k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    {K : ℝ} (hK : ∀ t ∈ Icc (rad d Q c.a) (rad d Q c.b), ∑ p ∈ c.S, |c.wt d Q k p t| ≤ K)
    (e : ℕ → ℝ) {y : ℝ} (hy : 0 < y) :
    |thcell d Q k c g e y| ≤ (1 + K) * (B * (2 * π * y) ^ ((k : ℝ) / 2) *
      Real.exp (-(π * y * rad d Q c.a ^ 2) / 2) * (rad d Q c.b - rad d Q c.a) ^ k) *
      TVc d Q c g e := by
  set Kb := B * (2 * π * y) ^ ((k : ℝ) / 2) * Real.exp (-(π * y * rad d Q c.a ^ 2) / 2) *
    (rad d Q c.b - rad d Q c.a) ^ k
  have hkap : ∀ t ∈ Icc (rad d Q c.a) (rad d Q c.b), |kap d Q k c y t| ≤ (1 + K) * Kb := by
    intro t ht
    have h1 := gauss_interp hd hQ hk hc hBd hy ht
    have hΔ : 0 ≤ rad d Q c.b - rad d Q c.a :=
      sub_nonneg.mpr (Cell.rad_mono hd hQ hc.a_nonneg hc.a_lt.le)
    have h0 : 0 ≤ Kb := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hK t ht]) h0)
  have hK0 : 0 ≤ (1 + K) * Kb := (abs_nonneg _).trans (hkap _ ⟨le_rfl,
    (Cell.rad_mono hd hQ hc.a_nonneg hc.a_lt.le)⟩)
  rw [thcell_kernel hd hQ hgi e hy.le, TVc, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_ ?_ rI_meas fun t ht => ?_)
    · refine (hgi.norm.const_mul ((1 + K) * Kb)).mono' ?_ (ae_restrict_of_forall_mem rI_meas
        fun t ht => ?_)
      · have hm : AEStronglyMeasurable (fun t => kap d Q k c y t) (volume.restrict (rI d Q c)) := by
          unfold kap
          have : Continuous fun t => Real.exp (-π * y * t ^ 2) -
              ∑ p ∈ c.S, c.wt d Q k p t * Real.exp (-π * y * rad d Q p ^ 2) :=
            (by fun_prop : Continuous fun t : ℝ => Real.exp (-π * y * t ^ 2)).sub
              (continuous_finsetSum _ fun p _ =>
                (wt_continuous (c := c) (d := d) (Q := Q) (k := k) p).mul continuous_const)
          exact this.aestronglyMeasurable
        exact ((hm.mul hgi.aestronglyMeasurable).congr (ae_of_all _ fun t => by
          simp only [Pi.mul_apply]; ring)).norm
      · rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hkap t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
    · exact hgi.norm.const_mul _
    · rw [mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hkap t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := (mem_atoms hc.a_nonneg (hc.a_nonneg.trans hc.a_lt.le)).mp hn
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hkap _ ⟨Cell.rad_mono hd hQ hc.a_nonneg hn'.1.le,
      Cell.rad_mono hd hQ (hc.a_nonneg.trans hn'.1.le) hn'.2⟩) (abs_nonneg _)

theorem gamma_int_le {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ (r - 1) * Real.exp (-(b * y))) (Ioi 0) ∧
      ∫ y in Ioi 0, y ^ (r - 1) * Real.exp (-(b * y)) = (1 / b) ^ r * Real.Gamma r := by
  refine ⟨?_, integral_rpow_mul_exp_neg_mul_Ioi hr hb⟩
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := r - 1) (p := 1) (by linarith) one_pos hb
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [rpow_one, neg_mul]

theorem thcell_mellin_le {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hk : 1 ≤ k) (hc : c.Good d Q k lam) (ha : 0 < c.a) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun t => g t * (Ωc d * t ^ (d - 1))) (rI d Q c)) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ, |iteratedDeriv k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
      B * (2 * π * y) ^ ((k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    {K : ℝ} (hK : ∀ t ∈ Icc (rad d Q c.a) (rad d Q c.b), ∑ p ∈ c.S, |c.wt d Q k p t| ≤ K)
    (e : ℕ → ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (z - 1) • (thcell d Q k c g e y : ℂ)‖ ≤
      (1 + K) * B * (rad d Q c.b - rad d Q c.a) ^ k * TVc d Q c g e * (2 * π) ^ ((k : ℝ) / 2) *
        ((1 / (π * rad d Q c.a ^ 2 / 2)) ^ (z.re + k / 2) * Real.Gamma (z.re + k / 2)) := by
  have hα := rad_pos d hQ ha
  have hb : 0 < π * rad d Q c.a ^ 2 / 2 := by positivity
  have hr : 0 < z.re + (k : ℝ) / 2 := by positivity
  obtain ⟨hI, hE⟩ := gamma_int_le hr hb
  set C := (1 + K) * B * (rad d Q c.b - rad d Q c.a) ^ k * TVc d Q c g e * (2 * π) ^ ((k : ℝ) / 2)
  rw [← hE, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
  have hy0 : (0:ℝ) < y := hy
  have h1 := thcell_abs hd hQ hk hc hgi hB hBd hK e hy0
  show ‖(y : ℂ) ^ (z - 1) • (thcell d Q k c g e y : ℂ)‖ ≤
    C * (y ^ (z.re + k / 2 - 1) * Real.exp (-(π * rad d Q c.a ^ 2 / 2 * y)))
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.norm_real, Real.norm_eq_abs,
    Complex.sub_re, Complex.one_re]
  have e1 : (2 * π * y) ^ ((k : ℝ) / 2) = (2 * π) ^ ((k : ℝ) / 2) * y ^ ((k : ℝ) / 2) :=
    mul_rpow (by positivity) hy0.le
  have e2 : y ^ (z.re - 1) * y ^ ((k : ℝ) / 2) = y ^ (z.re + k / 2 - 1) := by
    rw [← rpow_add hy0]; ring_nf
  have e3 : Real.exp (-(π * y * rad d Q c.a ^ 2) / 2) =
      Real.exp (-(π * rad d Q c.a ^ 2 / 2 * y)) := by ring_nf
  calc y ^ (z.re - 1) * |thcell d Q k c g e y|
      ≤ y ^ (z.re - 1) * ((1 + K) * (B * (2 * π * y) ^ ((k : ℝ) / 2) *
        Real.exp (-(π * y * rad d Q c.a ^ 2) / 2) * (rad d Q c.b - rad d Q c.a) ^ k) *
          TVc d Q c g e) := by gcongr
    _ = C * (y ^ (z.re - 1) * y ^ ((k : ℝ) / 2) *
        Real.exp (-(π * y * rad d Q c.a ^ 2) / 2)) := by rw [e1]; simp only [C]; ring
    _ = C * (y ^ (z.re + k / 2 - 1) * Real.exp (-(π * rad d Q c.a ^ 2 / 2 * y))) := by
        rw [e2, e3]

theorem gauss_scale {α Δ r : ℝ} (hα : 0 < α) (k : ℕ) :
    Δ ^ k * (2 * π) ^ ((k : ℝ) / 2) * (1 / (π * α ^ 2 / 2)) ^ (r + k / 2) =
      2 ^ k * (Δ / α) ^ k * ((2 / π) ^ r * α ^ (-(2 * r))) := by
  have h1 : (1 / (π * α ^ 2 / 2)) ^ (r + k / 2) =
      (1 / (π * α ^ 2 / 2)) ^ r * (1 / (π * α ^ 2 / 2)) ^ ((k : ℝ) / 2) :=
    rpow_add (by positivity) _ _
  have h2 : (2 * π) ^ ((k : ℝ) / 2) * (1 / (π * α ^ 2 / 2)) ^ ((k : ℝ) / 2) = (2 / α) ^ k := by
    rw [← mul_rpow (by positivity) (by positivity)]
    have : 2 * π * (1 / (π * α ^ 2 / 2)) = (2 / α) ^ 2 := by field_simp
    rw [this, ← rpow_natCast (2 / α) 2, ← rpow_natCast (2 / α) k, ← rpow_mul (by positivity)]
    congr 1
    push_cast; ring
  have h3 : (1 / (π * α ^ 2 / 2)) ^ r = (2 / π) ^ r * α ^ (-(2 * r)) := by
    rw [show 1 / (π * α ^ 2 / 2) = (2 / π) * (α ^ 2)⁻¹ by field_simp,
      mul_rpow (by positivity) (by positivity), inv_rpow (by positivity), ← rpow_natCast,
      ← rpow_mul hα.le, rpow_neg hα.le]
    push_cast; ring_nf
  rw [h1, h3, show Δ ^ k * (2 * π) ^ ((k : ℝ) / 2) * ((2 / π) ^ r * α ^ (-(2 * r)) *
      (1 / (π * α ^ 2 / 2)) ^ ((k : ℝ) / 2)) = Δ ^ k * ((2 * π) ^ ((k : ℝ) / 2) *
      (1 / (π * α ^ 2 / 2)) ^ ((k : ℝ) / 2)) * ((2 / π) ^ r * α ^ (-(2 * r))) by ring, h2,
    div_pow, div_pow]
  field_simp

theorem thcell_mellin_le' {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hk : 1 ≤ k) (hc : c.Good d Q k lam) (ha : 0 < c.a) {g : ℝ → ℝ}
    (hgi : IntegrableOn (fun t => g t * (Ωc d * t ^ (d - 1))) (rI d Q c)) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∀ {y : ℝ}, 0 < y → ∀ s : ℝ, |iteratedDeriv k (fun s : ℝ => Real.exp (-π * y * s ^ 2)) s| ≤
      B * (2 * π * y) ^ ((k : ℝ) / 2) * Real.exp (-(π * y * s ^ 2) / 2))
    {K : ℝ} (hK : ∀ t ∈ Icc (rad d Q c.a) (rad d Q c.b), ∑ p ∈ c.S, |c.wt d Q k p t| ≤ K)
    (e : ℕ → ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (z - 1) • (thcell d Q k c g e y : ℂ)‖ ≤
      (1 + K) * (B * 2 ^ k * (2 / π) ^ z.re * Real.Gamma (z.re + k / 2)) *
        rad d Q c.a ^ (-(2 * z.re)) *
        ((rad d Q c.b - rad d Q c.a) / rad d Q c.a) ^ k * TVc d Q c g e := by
  have hα := rad_pos d hQ ha
  refine (thcell_mellin_le hd hQ hk hc ha hgi hB hBd hK e hz).trans (le_of_eq ?_)
  have := gauss_scale (Δ := rad d Q c.b - rad d Q c.a) (r := z.re) hα k
  calc (1 + K) * B * (rad d Q c.b - rad d Q c.a) ^ k * TVc d Q c g e * (2 * π) ^ ((k : ℝ) / 2) *
        ((1 / (π * rad d Q c.a ^ 2 / 2)) ^ (z.re + k / 2) * Real.Gamma (z.re + k / 2))
      = (1 + K) * B * TVc d Q c g e * Real.Gamma (z.re + k / 2) *
        ((rad d Q c.b - rad d Q c.a) ^ k * (2 * π) ^ ((k : ℝ) / 2) *
          (1 / (π * rad d Q c.a ^ 2 / 2)) ^ (z.re + k / 2)) := by ring
    _ = _ := by rw [this]; ring

end Selberg.Radial
