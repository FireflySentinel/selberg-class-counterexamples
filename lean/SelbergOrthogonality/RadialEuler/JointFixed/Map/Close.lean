module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs

@[expose] public section

noncomputable section

open Real Set Finset Filter Topology MeasureTheory
open scoped ComplexConjugate Interval

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem setIntegral_add_sub_le {s : Set ℝ} {F H : ℝ → ℝ} (hH : IntegrableOn H s) :
    |(∫ x in s, (F x + H x)) - ∫ x in s, F x| ≤ |∫ x in s, H x| := by
  by_cases hF : IntegrableOn F s
  · rw [integral_add hF hH, add_sub_cancel_left]
  · have hFH : ¬ IntegrableOn (fun x => F x + H x) s := by
      intro h
      apply hF
      have e : ((fun x => F x + H x) - H) = F := funext fun x => by simp
      have := h.sub hH
      rwa [e] at this
    rw [integral_undef hF, integral_undef hFH, sub_zero, abs_zero]
    exact abs_nonneg _

theorem intervalIntegral_add_sub_le {a b : ℝ} {F H : ℝ → ℂ}
    (hH : IntervalIntegrable H volume a b) :
    ‖(∫ y in a..b, (F y + H y)) - ∫ y in a..b, F y‖ ≤ ‖∫ y in a..b, H y‖ := by
  by_cases hF : IntervalIntegrable F volume a b
  · rw [intervalIntegral.integral_add hF hH, add_sub_cancel_left]
  · have hFH : ¬ IntervalIntegrable (fun y => F y + H y) volume a b := by
      intro h
      apply hF
      have e : (fun y => F y + H y - H y) = F := funext fun y => by simp
      have := h.sub hH
      rwa [e] at this
    rw [intervalIntegral.integral_undef hF, intervalIntegral.integral_undef hFH, sub_zero,
      norm_zero]
    exact norm_nonneg _

theorem sSup_image_close {K : Set ℂ} (hK : K.Nonempty) {F F₀ : ℂ → ℝ} {δ : ℝ}
    (h : ∀ s ∈ K, |F s - F₀ s| ≤ δ) : |sSup (F '' K) - sSup (F₀ '' K)| ≤ δ := by
  have hδ : 0 ≤ δ := by
    obtain ⟨s, hs⟩ := hK
    exact (abs_nonneg _).trans (h s hs)
  by_cases hb : BddAbove (F₀ '' K)
  · obtain ⟨M, hM⟩ := hb
    have hb' : BddAbove (F '' K) := by
      refine ⟨M + δ, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have h1 := hM ⟨s, hs, rfl⟩
      linarith [(abs_le.mp (h s hs)).2]
    have h1 : sSup (F₀ '' K) ≤ sSup (F '' K) + δ := by
      refine csSup_le (hK.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have h2 := le_csSup hb' ⟨s, hs, rfl⟩
      linarith [(abs_le.mp (h s hs)).1]
    have h2 : sSup (F '' K) ≤ sSup (F₀ '' K) + δ := by
      refine csSup_le (hK.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have h3 := le_csSup ⟨M, hM⟩ ⟨s, hs, rfl⟩
      linarith [(abs_le.mp (h s hs)).2]
    rw [abs_le]
    constructor <;> linarith
  · have hb' : ¬ BddAbove (F '' K) := by
      rintro ⟨M, hM⟩
      apply hb
      refine ⟨M + δ, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have h1 := hM ⟨s, hs, rfl⟩
      linarith [(abs_le.mp (h s hs)).1]
    rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb', sub_zero, abs_zero]
    exact hδ

theorem dcell_close {d Q : ℝ} {k : ℕ} (hd : 1 ≤ d) (hQ : 0 < Q) (c : Cell) (ha : 0 ≤ c.a)
    (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g g₀ : ℝ → ℝ) (e e₀ : ℕ → ℝ) (η : ℝ),
      ContinuousOn (fun t => g t - g₀ t) (Ici 0) → (∀ t, 0 ≤ t → |g t - g₀ t| ≤ η) →
      (∀ n ∈ atoms c, |e n - e₀ n| ≤ η) →
      |Dcell d Q k c g e p - Dcell d Q k c g₀ e₀ p| ≤ A * η := by
  have hra : 0 ≤ rad d Q c.a := Real.rpow_nonneg (div_nonneg ha hQ.le) _
  have hW : Continuous fun s : ℝ => c.wt d Q k p s * (Ωc d * s ^ (d - 1)) :=
    (wt_continuous p).mul (continuous_const.mul (Real.continuous_rpow_const (by linarith)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := rad d Q c.a) (b := rad d Q c.b)).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨max M 0 * volume.real (rI d Q c) + ∑ n ∈ atoms c, |c.wt d Q k p (rad d Q n)|,
    by positivity, ?_⟩
  intro g g₀ e e₀ η hcont hg he
  have hHint : IntegrableOn
      (fun s => c.wt d Q k p s * (Ωc d * s ^ (d - 1)) * (g s - g₀ s)) (rI d Q c) :=
    ((hW.continuousOn.mul (hcont.mono fun s hs => le_trans hra hs.1)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hHb : |∫ s in rI d Q c, c.wt d Q k p s * (Ωc d * s ^ (d - 1)) * (g s - g₀ s)| ≤
      max M 0 * η * volume.real (rI d Q c) := by
    have hb : ∀ s ∈ rI d Q c,
        |c.wt d Q k p s * (Ωc d * s ^ (d - 1)) * (g s - g₀ s)| ≤ max M 0 * η := by
      intro s hs
      rw [abs_mul]
      have hs0 : 0 ≤ s := le_trans hra (le_of_lt hs.1)
      have h1 : |c.wt d Q k p s * (Ωc d * s ^ (d - 1))| ≤ max M 0 := by
        have := hM s (Ioc_subset_Icc_self hs)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul h1 (hg s hs0) (abs_nonneg _) (le_max_right _ _)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := rI d Q c)
      (f := fun s => c.wt d Q k p s * (Ωc d * s ^ (d - 1)) * (g s - g₀ s)) (C := max M 0 * η)
      (by unfold rI; exact measure_Ioc_lt_top)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs)
    rwa [Real.norm_eq_abs] at this
  have hsplit : Dcell d Q k c g e p =
      (∫ s in rI d Q c, (c.wt d Q k p s * g₀ s * (Ωc d * s ^ (d - 1)) +
        c.wt d Q k p s * (Ωc d * s ^ (d - 1)) * (g s - g₀ s))) +
      ∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n := by
    unfold Dcell
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have hI := setIntegral_add_sub_le
    (F := fun s => c.wt d Q k p s * g₀ s * (Ωc d * s ^ (d - 1))) hHint
  have hS : |∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n -
      ∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e₀ n| ≤
      (∑ n ∈ atoms c, |c.wt d Q k p (rad d Q n)|) * η := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (he n hn) (abs_nonneg _)
  rw [hsplit]
  unfold Dcell
  have key : ∀ a b a' b' : ℝ, |(a + b) - (a' + b')| ≤ |a - a'| + |b - b'| := fun a b a' b' => by
    rw [show a + b - (a' + b') = (a - a') + (b - b') by ring]
    exact abs_add_le _ _
  refine (key _ _ _ _).trans ?_
  linarith

theorem norm_cpow_neg_le {y : ℝ} (hy : 1 ≤ y) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(y : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)

theorem norm_natCast_cpow_neg_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

theorem jcell_a_nonneg (D : Levels) (i₀ i l j : ℕ) : 0 ≤ (jcell D i₀ i l j).a := by
  show 0 ≤ D.left ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l j
  unfold Levels.left Levels.len
  positivity

theorem blk_close {D : Levels} {i₀ : ℕ} {d Q : ℝ} (hd : 1 ≤ d) (hQ : 0 < Q) (i : ℕ)
    (l : Fin (D.M + 1)) :
    ∃ (S : Finset ℕ) (A : ℝ), 0 ≤ A ∧ ∀ (g g₀ : ℝ → ℝ) (e e₀ : ℕ → ℝ) (η : ℝ),
      ContinuousOn (fun t => g t - g₀ t) (Ici 0) → (∀ t, 0 ≤ t → |g t - g₀ t| ≤ η) →
      (∀ n ∈ S, |e n - e₀ n| ≤ η) → ∀ s : ℂ, 0 ≤ s.re →
      ‖blockE (2 ^ i) (ba D i₀ d Q g e i l) (bv D i₀ d Q g i l) s -
        blockE (2 ^ i) (ba D i₀ d Q g₀ e₀ i l) (bv D i₀ d Q g₀ i l) s‖ ≤ A * η := by
  set pcs := pieces D (jP i₀ i) l with hpcs
  choose A hA0 hA using fun (j n : ℕ) =>
    dcell_close (k := D.k) hd hQ (jcell D i₀ i l j) (jcell_a_nonneg D i₀ i l j) n
  set P : ℕ := 2 ^ i with hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 < d := by linarith
  have hrad : Continuous (rad d Q) := by
    unfold rad
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hd0.le)).comp
      (continuous_id.div_const Q)
  have hsumA : ∀ n, 0 ≤ ∑ j ∈ pcs, (1 + A j n) :=
    fun n => Finset.sum_nonneg fun j _ => by linarith [hA0 j n]
  refine ⟨pcs.biUnion fun j => atoms (jcell D i₀ i l j),
    ∑ n ∈ Ioc P (2 * P), ∑ j ∈ pcs, (1 + A j n) + pcs.card * |ω₀ d Q| * P,
    add_nonneg (Finset.sum_nonneg fun n _ => hsumA n) (by positivity), ?_⟩
  intro g g₀ e e₀ η hcont hg he s hs
  have hη : 0 ≤ η := (abs_nonneg _).trans (hg 0 le_rfl)
  have hba : ∀ n, ‖ba D i₀ d Q g e i l n - ba D i₀ d Q g₀ e₀ i l n‖ ≤
      (∑ j ∈ pcs, (1 + A j n)) * η := by
    intro n
    unfold ba
    rw [← hpcs, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    split_ifs with hn
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have he' : ∀ m ∈ atoms (jcell D i₀ i l j), |e m - e₀ m| ≤ η := fun m hm =>
        he m (Finset.mem_biUnion.mpr ⟨j, hj, hm⟩)
      have hD := hA j n g g₀ e e₀ η hcont hg he'
      have key : atomC d Q D.k (jcell D i₀ i l j) g e n - atomC d Q D.k (jcell D i₀ i l j) g₀ e₀ n =
          (e n - e₀ n) - (if n ∈ (jcell D i₀ i l j).S then
            Dcell d Q D.k (jcell D i₀ i l j) g e n - Dcell d Q D.k (jcell D i₀ i l j) g₀ e₀ n
            else 0) := by
        unfold atomC
        split_ifs <;> ring
      rw [key]
      refine (abs_sub _ _).trans ?_
      have h2 : |if n ∈ (jcell D i₀ i l j).S then
          Dcell d Q D.k (jcell D i₀ i l j) g e n - Dcell d Q D.k (jcell D i₀ i l j) g₀ e₀ n
          else 0| ≤ A j n * η := by
        split_ifs
        · exact hD
        · rw [abs_zero]
          exact mul_nonneg (hA0 j n) hη
      linarith [he' n hn]
    · rw [sub_self, norm_zero]
      exact mul_nonneg (by linarith [hA0 j n]) hη
  have hsum : ‖∑ n ∈ Ioc P (2 * P), ba D i₀ d Q g e i l n * (n : ℂ) ^ (-s) -
      ∑ n ∈ Ioc P (2 * P), ba D i₀ d Q g₀ e₀ i l n * (n : ℂ) ^ (-s)‖ ≤
      (∑ n ∈ Ioc P (2 * P), ∑ j ∈ pcs, (1 + A j n)) * η := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [← sub_mul, norm_mul]
    have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    calc ‖ba D i₀ d Q g e i l n - ba D i₀ d Q g₀ e₀ i l n‖ * ‖(n : ℂ) ^ (-s)‖ ≤
          ((∑ j ∈ pcs, (1 + A j n)) * η) * 1 :=
          mul_le_mul (hba n) (norm_natCast_cpow_neg_le hn1 hs) (norm_nonneg _)
            (mul_nonneg (hsumA n) hη)
      _ = (∑ j ∈ pcs, (1 + A j n)) * η := mul_one _
  have hφc : ContinuousOn (fun y : ℝ => ((ω₀ d Q * (g (rad d Q y) - g₀ (rad d Q y)) : ℝ) : ℂ) *
      (y : ℂ) ^ (-s)) (Icc (P : ℝ) (2 * P)) := by
    refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
      exact hcont.comp hrad.continuousOn fun y hy =>
        Real.rpow_nonneg (div_nonneg (by linarith [hy.1]) hQ.le) _
    · intro y hy
      exact (Complex.continuousAt_ofReal_cpow_const y (-s)
        (Or.inr (by linarith [hy.1] : (0 : ℝ) < y).ne')).continuousWithinAt
  have hpt : ∀ y : ℝ, bv D i₀ d Q g i l y * (y : ℂ) ^ (-s) =
      bv D i₀ d Q g₀ i l y * (y : ℂ) ^ (-s) + ∑ j ∈ pcs,
        (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b).indicator
          (fun y : ℝ => ((ω₀ d Q * (g (rad d Q y) - g₀ (rad d Q y)) : ℝ) : ℂ) *
            (y : ℂ) ^ (-s)) y := by
    intro y
    unfold bv
    rw [← hpcs, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.indicator_apply, ndens]
    split_ifs
    · push_cast
      ring
    · ring
  have hHint : IntervalIntegrable (fun y : ℝ => ∑ j ∈ pcs,
      (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b).indicator
        (fun y : ℝ => ((ω₀ d Q * (g (rad d Q y) - g₀ (rad d Q y)) : ℝ) : ℂ) *
          (y : ℂ) ^ (-s)) y) volume (P : ℝ) (2 * P) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact integrable_finsetSum pcs fun j _ => (hφc.integrableOn_Icc).indicator measurableSet_Ioc
  have hHb : ∀ y ∈ Ι (P : ℝ) (2 * P), ‖∑ j ∈ pcs,
      (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b).indicator
        (fun y : ℝ => ((ω₀ d Q * (g (rad d Q y) - g₀ (rad d Q y)) : ℝ) : ℂ) *
          (y : ℂ) ^ (-s)) y‖ ≤ pcs.card * (|ω₀ d Q| * η) := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hy1 : 1 ≤ y := by linarith [hy.1]
    have hr0 : 0 ≤ rad d Q y := Real.rpow_nonneg (div_nonneg (by linarith) hQ.le) _
    have hφb : ‖((ω₀ d Q * (g (rad d Q y) - g₀ (rad d Q y)) : ℝ) : ℂ) * (y : ℂ) ^ (-s)‖ ≤
        |ω₀ d Q| * η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |ω₀ d Q| * |g (rad d Q y) - g₀ (rad d Q y)| * ‖(y : ℂ) ^ (-s)‖ ≤
            |ω₀ d Q| * η * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hg _ hr0) (abs_nonneg _))
              (norm_cpow_neg_le hy1 hs) (norm_nonneg _) (mul_nonneg (abs_nonneg _) hη)
        _ = |ω₀ d Q| * η := mul_one _
    calc _ ≤ ∑ j ∈ pcs, ‖(Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b).indicator
          (fun y : ℝ => ((ω₀ d Q * (g (rad d Q y) - g₀ (rad d Q y)) : ℝ) : ℂ) *
            (y : ℂ) ^ (-s)) y‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ pcs, |ω₀ d Q| * η :=
          Finset.sum_le_sum fun j _ => le_trans (norm_indicator_le_norm_self _ _) hφb
      _ = pcs.card * (|ω₀ d Q| * η) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hint : ‖(∫ y in (P : ℝ)..(2 * P), bv D i₀ d Q g i l y * (y : ℂ) ^ (-s)) -
      ∫ y in (P : ℝ)..(2 * P), bv D i₀ d Q g₀ i l y * (y : ℂ) ^ (-s)‖ ≤
      pcs.card * (|ω₀ d Q| * η) * P := by
    rw [intervalIntegral.integral_congr (fun y _ => hpt y)]
    refine (intervalIntegral_add_sub_le hHint).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const hHb).trans (le_of_eq ?_))
    rw [show 2 * (P : ℝ) - P = P by ring, abs_of_nonneg (show (0 : ℝ) ≤ P by linarith)]
  unfold blockE
  rw [show ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by ring]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem kBox_eq (b : ℝ) (j : ℤ) :
    kBox b j = Icc b (1 - b) ×ℂ Icc ((j : ℝ) - 1 / 2) (j + 1 / 2) := by
  ext s
  simp only [kBox, Set.mem_ofPred_eq, Complex.mem_reProdIm, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, by linarith, by linarith⟩

theorem kBox_compact (b : ℝ) (j : ℤ) : IsCompact (kBox b j) := by
  rw [kBox_eq]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem kBox_nonempty {b : ℝ} (hb : b ≤ 1 - b) (j : ℤ) : (kBox b j).Nonempty := by
  refine ⟨⟨b, j⟩, ?_⟩
  simp only [kBox, Set.mem_ofPred_eq]
  exact ⟨le_rfl, hb, by simp⟩

theorem mInv_bound {d cW ϑ b Q : ℝ} (hd : 2 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hQ : 0 < Q) (hb0 : 0 < b) (hb1 : b < 1 / 2) (j : ℤ) :
    ∃ c : ℝ, ∀ s ∈ kBox b j, ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ ≤ c := by
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hD : 1 < d / 2 := by linarith
  have hne : ∀ s ∈ kBox b j, (Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s ≠ 0 := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hs
    refine mul_ne_zero (fun h => hQc ((Complex.cpow_eq_zero_iff _ _).mp h).1) ?_
    unfold mMain
    refine mul_ne_zero (fun h => hQc ((Complex.cpow_eq_zero_iff _ _).mp h).1) ?_
    exact OmegaAux.mRad_ne_zero (by linarith) (by linarith)
      (OmegaAux.gamma_mul_ne_zero_of_re hD (by linarith))
  have hcont : ContinuousOn (fun s => ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹)
      (kBox b j) := by
    refine ContinuousOn.inv₀ (continuous_norm.comp_continuousOn ?_)
      (fun s hs => norm_ne_zero_iff.mpr (hne s hs))
    refine continuousOn_const.mul ?_
    intro s hs
    obtain ⟨h1, h2, -⟩ := hs
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (fun s : ℂ => (Q : ℂ) ^ (-s) * mRad (d / 2) cW ϑ s) s
    exact (continuous_neg.const_cpow (Or.inl hQc)).continuousAt.mul
      (OmegaAux.mRad_differentiableAt (D := d / 2) hcW hϑ0 hϑ1 (by linarith)
        (by linarith)).continuousAt
  obtain ⟨c, hc⟩ := (kBox_compact b j).exists_bound_of_continuousOn hcont
  refine ⟨c, fun s hs => ?_⟩
  have := hc s hs
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem excess_close {Q d cW ϑ b c δ : ℝ} {j : ℤ} (hb : b ≤ 1 - b) {E E₀ : ℂ → ℂ}
    (hc : ∀ s ∈ kBox b j, ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ ≤ c)
    (hE : ∀ s ∈ kBox b j, ‖E s - E₀ s‖ ≤ δ) :
    |excessU Q d cW ϑ b E j - excessU Q d cW ϑ b E₀ j| ≤ c * δ := by
  unfold excessU
  refine sSup_image_close (kBox_nonempty hb j) fun s hs => ?_
  calc |‖E s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖ -
        ‖E₀ s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖| ≤
        ‖E s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s) -
          E₀ s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖E s - E₀ s‖ * ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ := by
        rw [← sub_div, norm_div, div_eq_mul_inv]
    _ ≤ δ * c := mul_le_mul (hE s hs) (hc s hs) (inv_nonneg.mpr (norm_nonneg _))
        ((norm_nonneg _).trans (hE s hs))
    _ = c * δ := mul_comm _ _

theorem blockE_conj {P : ℕ} {a : ℕ → ℂ} {v : ℝ → ℂ} (ha : ∀ n, conj (a n) = a n)
    (hv : ∀ y, conj (v y) = v y) (s : ℂ) : blockE P a v (conj s) = conj (blockE P a v s) := by
  have hneg : -conj s = conj (-s) := by simp
  have hn : ∀ n : ℕ, (n : ℂ) ^ (-conj s) = conj ((n : ℂ) ^ (-s)) := by
    intro n
    rw [hneg, Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne),
      Complex.conj_natCast]
  have hyc : ∀ y : ℝ, 0 < y → (y : ℂ) ^ (-conj s) = conj ((y : ℂ) ^ (-s)) := by
    intro y hy
    have harg : (y : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne
    rw [hneg, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  unfold blockE
  rw [map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ha n, hn n]
  · have hP : (P : ℝ) ≤ 2 * P := by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
    rw [intervalIntegral.integral_of_le hP, intervalIntegral.integral_of_le hP, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg P) hy.1
    rw [map_mul, hv y, hyc y hy0]

theorem excessU_neg {Q d cW ϑ b : ℝ} (hQ : 0 < Q) (hb0 : 0 < b) (hb1 : b < 1 / 2)
    {E : ℂ → ℂ} (hE : ∀ s, E (conj s) = conj (E s)) (j : ℤ) :
    excessU Q d cW ϑ b E (-j) = excessU Q d cW ϑ b E j := by
  have hK : kBox b (-j) = (fun s => conj s) '' kBox b j := by
    ext s
    constructor
    · intro hs
      refine ⟨conj s, ?_, Complex.conj_conj s⟩
      obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨by simpa using h1, by simpa using h2, ?_⟩
      simp only [Complex.conj_im, Int.cast_neg] at h3 ⊢
      rwa [show -s.im - (j : ℝ) = -(s.im - -(j : ℝ)) by ring, abs_neg]
    · rintro ⟨t, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by simpa using h1, by simpa using h2, ?_⟩
      simp only [Complex.conj_im, Int.cast_neg]
      rwa [show -t.im - -(j : ℝ) = -(t.im - j) by ring, abs_neg]
  have hq : conj ((Q : ℂ) ^ (1 - b / 4 : ℂ)) = (Q : ℂ) ^ (1 - b / 4 : ℂ) := by
    have e : (1 - b / 4 : ℂ) = ((1 - b / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow hQ.le, Complex.conj_ofReal]
  have hM : ∀ s ∈ kBox b j, mMain Q (d / 2) cW ϑ (conj s) = conj (mMain Q (d / 2) cW ϑ s) := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hs
    unfold mMain
    rw [map_mul, OmegaAux.mRad_conj' (by linarith) (by linarith)]
    congr 1
    rw [show -conj s = conj (-s) by simp, Complex.cpow_conj _ _
      (by rw [Complex.arg_ofReal_of_nonneg hQ.le]; exact Real.pi_pos.ne), Complex.conj_ofReal]
  unfold excessU
  rw [hK, Set.image_image]
  refine congrArg sSup (Set.image_congr fun s hs => ?_)
  show ‖E (conj s) / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ (conj s))‖ =
    ‖E s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖
  have e : conj (E s) / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * conj (mMain Q (d / 2) cW ϑ s)) =
      conj (E s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)) := by
    rw [map_div₀, map_mul, hq]
  rw [hE, hM s hs, e, Complex.norm_conj]

theorem ba_conj (D : Levels) (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ) (i : ℕ)
    (l : Fin (D.M + 1)) (n : ℕ) : conj (ba D i₀ d Q g e i l n) = ba D i₀ d Q g e i l n := by
  unfold ba
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact Complex.conj_ofReal _
  · exact map_zero _

theorem bv_conj (D : Levels) (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (i : ℕ) (l : Fin (D.M + 1))
    (y : ℝ) : conj (bv D i₀ d Q g i l y) = bv D i₀ d Q g i l y := by
  unfold bv
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact Complex.conj_ofReal _
  · exact map_zero _

theorem contWithin_of_close {X : Type*} [TopologicalSpace X] {K : Set X} {x₀ : X} {F : X → ℝ}
    {P : ℝ → X → Prop} (hP : ∀ η : ℝ, 0 < η → ∀ᶠ x in 𝓝[K] x₀, P η x) {A : ℝ}
    (hF : ∀ η : ℝ, 0 < η → ∀ x, P η x → |F x - F x₀| ≤ A * η) : ContinuousWithinAt F K x₀ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (2 * (|A| + 1)) := div_pos hε (by positivity)
  filter_upwards [hP _ hη] with x hx
  rw [Real.dist_eq]
  calc |F x - F x₀| ≤ A * (ε / (2 * (|A| + 1))) := hF _ hη x hx
    _ ≤ |A| * (ε / (2 * (|A| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self A) hη.le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg A]

theorem small_mul {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) :
    a * (η / (2 * (a + 1)) + η / (2 * (a + 1))) ≤ η := by
  have h1 : 0 < a + 1 := by linarith
  have h : η / (2 * (a + 1)) + η / (2 * (a + 1)) = η / (a + 1) := by
    rw [← add_div, div_eq_div_iff (mul_pos two_pos h1).ne' h1.ne']
    ring
  rw [h, mul_div_assoc', div_le_iff₀ h1]
  nlinarith

end Selberg.RadialEuler
