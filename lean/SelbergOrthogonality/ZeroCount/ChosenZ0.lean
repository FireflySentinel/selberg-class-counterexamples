module

public import SelbergOrthogonality.RadialEuler.Gtilde

@[expose] public section

noncomputable section

open Complex Finset Filter Topology
open Selberg.RadialEuler Selberg.RadialEuler.GtildeAux

namespace Selberg.ZeroCount

variable {D cW ϑ : ℝ} {k₀ : ℕ} {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ}

theorem block_sum_le (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D) (k' : ℕ) (f : ℕ → Fin 2 → ℕ → ℂ) {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ j' ∈ Ico 1 (mScale k'), ∀ i' : Fin 2, ∀ u' ∈ range (uCount k' j'),
      ‖f j' i' u'‖ ≤ aCoef D cW ϑ k' j' * β) :
    ‖∑ j' ∈ Ico 1 (mScale k'), ∑ i' : Fin 2, ∑ u' ∈ range (uCount k' j'), f j' i' u'‖ ≤
      2 * scaleR k' ^ 2 * β := by
  have hR := scaleR_pos_aux k'
  have hgrp : ∀ j' ∈ Ico 1 (mScale k'), ∀ i' : Fin 2,
      ‖∑ u' ∈ range (uCount k' j'), f j' i' u'‖ ≤ scaleR k' * β := by
    intro j' hj' i'
    have hjm := (Finset.mem_Ico.mp hj').2
    calc ‖∑ u' ∈ range (uCount k' j'), f j' i' u'‖
        ≤ ∑ u' ∈ range (uCount k' j'), aCoef D cW ϑ k' j' * β :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' hu' => h j' hj' i' u' hu')
      _ = aCoef D cW ϑ k' j' * uCount k' j' * β := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ scaleR k' * β :=
          mul_le_mul_of_nonneg_right (aCoef_mul_uCount_le (ϑ := ϑ) hcW hB hjm) hβ
  refine (norm_sum_Ico_fin_le hgrp (by positivity)).trans ?_
  have hm := mScale_le_scaleR_aux k'
  calc 2 * (mScale k' : ℝ) * (scaleR k' * β) ≤ 2 * scaleR k' * (scaleR k' * β) := by gcongr
    _ = 2 * scaleR k' ^ 2 * β := by ring

def betaZ (k k' : ℕ) : ℝ :=
  if k' ≤ k then
    8 * Real.exp 1 * (Real.exp (-(Real.log (scaleR k) ^ 2)) + Real.exp (-(6 / 5 * scaleR k)))
  else 8 * Real.exp 1 * Real.exp (-(3 / 10 * scaleR k'))

def zBound (k k' : ℕ) : ℝ := 2 * scaleR k' ^ 2 * betaZ k k'

theorem betaZ_nonneg (k k' : ℕ) : 0 ≤ betaZ k k' := by
  unfold betaZ; split_ifs <;> positivity

theorem exp_neg_le_of {a X : ℝ} (h : X - 1 ≤ a) :
    Real.exp (-a) ≤ Real.exp 1 * Real.exp (-X) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem pY_pair_le
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    {k j : ℕ} {i : Fin 2} {u : ℕ} (hch : Chosen k₀ k j u) (hiso : Isolated ys k₀ k j i u)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) (hs : |s.im - ys k j i u| ≤ 1)
    {k' j' : ℕ} {i' : Fin 2} {u' : ℕ} (hch' : Chosen k₀ k' j' u')
    (hne : (k', j', i', u') ≠ (k, j, i, u)) :
    ‖pY (ys k' j' i' u') s‖ + ‖pY (-ys k' j' i' u') s‖ ≤ betaZ k k' := by
  have hy := group_mem_bounds (hys k j u i hch)
  have hy' := group_mem_bounds (hys k' j' u' i' hch')
  have hR := scaleR_pos_aux k
  have hR' := scaleR_pos_aux k'
  have hsim := abs_le.mp hs
  have hp1 := norm_pY_le (ys k' j' i' u') h0 h1
  have hp2 := norm_pY_le (-ys k' j' i' u') h0 h1
  have he1 := Real.exp_pos 1
  unfold betaZ
  split_ifs with hle
  · have hd : Real.log (scaleR k) ^ 2 ≤ |ys k j i u - ys k' j' i' u'| := hiso k' j' i' u' hch' hne
    have hq1 : Real.exp (-|s.im - ys k' j' i' u'|) ≤
        Real.exp 1 * Real.exp (-(Real.log (scaleR k) ^ 2)) := by
      apply exp_neg_le_of
      have := abs_sub_abs_le_abs_sub (ys k j i u - ys k' j' i' u') (ys k j i u - s.im)
      have e : ys k j i u - ys k' j' i' u' - (ys k j i u - s.im) = s.im - ys k' j' i' u' := by ring
      rw [e] at this
      have : |ys k j i u - s.im| ≤ 1 := by rw [abs_sub_comm]; exact hs
      linarith
    have hq2 : Real.exp (-|s.im - -ys k' j' i' u'|) ≤
        Real.exp 1 * Real.exp (-(6 / 5 * scaleR k)) := by
      apply exp_neg_le_of
      have := le_abs_self (s.im - -ys k' j' i' u')
      linarith
    have ha := Real.exp_pos (-(Real.log (scaleR k) ^ 2))
    have hb := Real.exp_pos (-(6 / 5 * scaleR k))
    nlinarith
  · push Not at hle
    have hRR : 2 * scaleR k ≤ scaleR k' := by
      unfold scaleR
      calc 2 * (2 : ℝ) ^ k = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hle
    have hq1 : Real.exp (-|s.im - ys k' j' i' u'|) ≤
        Real.exp 1 * Real.exp (-(3 / 10 * scaleR k')) := by
      apply exp_neg_le_of
      have := neg_abs_le (s.im - ys k' j' i' u')
      linarith
    have hq2 : Real.exp (-|s.im - -ys k' j' i' u'|) ≤
        Real.exp 1 * Real.exp (-(3 / 10 * scaleR k')) := by
      apply exp_neg_le_of
      have := le_abs_self (s.im - -ys k' j' i' u')
      linarith
    have hb := Real.exp_pos (-(3 / 10 * scaleR k'))
    nlinarith

theorem sum_single {m : ℕ} {U : ℕ → ℕ} {j : ℕ} {i : Fin 2} {u : ℕ} (hj : j ∈ Ico 1 m)
    (hu : u ∈ range (U j)) (c : ℂ) :
    ∑ j' ∈ Ico 1 m, ∑ i' : Fin 2, ∑ u' ∈ range (U j'),
      (if j' = j ∧ i' = i ∧ u' = u then c else 0) = c := by
  rw [Finset.sum_eq_single_of_mem j hj (fun j' _ hne => by simp [hne]),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun i' _ hne => by simp [hne]),
    Finset.sum_eq_single_of_mem u hu (fun u' _ hne => by simp [hne])]
  simp

theorem zBlk_sub_le (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D)
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    {k j : ℕ} {i : Fin 2} {u : ℕ} (hch : Chosen k₀ k j u) (hiso : Isolated ys k₀ k j i u)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) (hs : |s.im - ys k j i u| ≤ 1) (k' : ℕ) :
    ‖zBlk D cW ϑ k₀ ys k' s -
        (if k' = k then (aCoef D cW ϑ k j : ℂ) * pY (ys k j i u) s else 0)‖ ≤ zBound k k' := by
  obtain ⟨hk₀, hj1, hjm, hu⟩ := hch
  have hβ := betaZ_nonneg k k'
  have hR := scaleR_pos_aux k'
  have hanorm : ∀ k'' j'' : ℕ, ∀ X : ℂ, ‖(aCoef D cW ϑ k'' j'' : ℂ) * X‖ =
      aCoef D cW ϑ k'' j'' * ‖X‖ := by
    intro k'' j'' X
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aCoef_nonneg _ _)]
  unfold zBlk zBound
  by_cases hk' : k₀ ≤ k'
  · rw [ite_eq_left hk']
    by_cases hkk : k' = k
    · rw [ite_eq_left hkk]
      rw [hkk] at hβ hR ⊢
      rw [← sum_single (U := uCount k) (i := i) (Finset.mem_Ico.mpr ⟨hj1, hjm⟩)
        (Finset.mem_range.mpr hu) ((aCoef D cW ϑ k j : ℂ) * pY (ys k j i u) s)]
      simp_rw [← Finset.sum_sub_distrib]
      apply block_sum_le hcW hB k _ hβ
      intro j' hj' i' u' hu'
      obtain ⟨hj1', hjm'⟩ := Finset.mem_Ico.mp hj'
      by_cases heq : j' = j ∧ i' = i ∧ u' = u
      · rw [ite_eq_left heq]
        obtain ⟨e1, e2, e3⟩ := heq
        rw [e1, e2, e3]
        have e : (aCoef D cW ϑ k j : ℂ) * (pY (ys k j i u) s + pY (-ys k j i u) s) -
            (aCoef D cW ϑ k j : ℂ) * pY (ys k j i u) s =
            (aCoef D cW ϑ k j : ℂ) * pY (-ys k j i u) s := by ring
        rw [e, hanorm]
        refine mul_le_mul_of_nonneg_left ?_ (aCoef_nonneg _ _)
        have hy := group_mem_bounds (hys k j u i ⟨hk₀, hj1, hjm, hu⟩)
        have hsim := abs_le.mp hs
        have hp := norm_pY_le (-ys k j i u) h0 h1
        have hq : Real.exp (-|s.im - -ys k j i u|) ≤
            Real.exp 1 * Real.exp (-(6 / 5 * scaleR k)) := by
          apply exp_neg_le_of
          have := le_abs_self (s.im - -ys k j i u)
          have := scaleR_pos_aux k
          linarith
        unfold betaZ
        rw [ite_eq_left le_rfl]
        have ha := Real.exp_pos (-(Real.log (scaleR k) ^ 2))
        have he := Real.exp_pos 1
        have h4 : ‖pY (-ys k j i u) s‖ ≤ 4 * (Real.exp 1 * Real.exp (-(6 / 5 * scaleR k))) :=
          hp.trans (by linarith)
        have h5 : 0 ≤ Real.exp 1 * Real.exp (-(Real.log (scaleR k) ^ 2)) := by positivity
        have h6 : 0 ≤ Real.exp 1 * Real.exp (-(6 / 5 * scaleR k)) := by positivity
        calc ‖pY (-ys k j i u) s‖ ≤ 4 * (Real.exp 1 * Real.exp (-(6 / 5 * scaleR k))) := h4
          _ ≤ 8 * Real.exp 1 * (Real.exp (-(Real.log (scaleR k) ^ 2)) +
              Real.exp (-(6 / 5 * scaleR k))) := by nlinarith
      · rw [ite_eq_right heq, sub_zero, hanorm]
        refine mul_le_mul_of_nonneg_left ?_ (aCoef_nonneg _ _)
        have hne : (k, j', i', u') ≠ (k, j, i, u) := by
          intro h
          simp only [Prod.mk.injEq, true_and] at h
          exact heq h
        exact (norm_add_le _ _).trans (pY_pair_le hys ⟨hk₀, hj1, hjm, hu⟩ hiso h0 h1 hs
          ⟨hk₀, hj1', hjm', Finset.mem_range.mp hu'⟩ hne)
    · rw [ite_eq_right hkk, sub_zero]
      apply block_sum_le hcW hB k' _ hβ
      intro j' hj' i' u' hu'
      obtain ⟨hj1', hjm'⟩ := Finset.mem_Ico.mp hj'
      rw [hanorm]
      refine mul_le_mul_of_nonneg_left ?_ (aCoef_nonneg _ _)
      have hne : (k', j', i', u') ≠ (k, j, i, u) := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hkk h.1
      exact (norm_add_le _ _).trans (pY_pair_le hys ⟨hk₀, hj1, hjm, hu⟩ hiso h0 h1 hs
        ⟨hk', hj1', hjm', Finset.mem_range.mp hu'⟩ hne)
  · rw [ite_eq_right hk']
    have hkk : k' ≠ k := fun h => hk' (h ▸ hk₀)
    rw [ite_eq_right hkk, sub_zero, norm_zero]
    positivity

theorem scaleR_eq_exp' (k : ℕ) : scaleR k = Real.exp (k * Real.log 2) := by
  rw [← log_scaleR_aux, Real.exp_log (scaleR_pos_aux k)]

theorem pow_mul_exp_le {L X : ℝ} (n : ℕ) (h : (n + 1) * L ≤ X) :
    Real.exp L ^ n * Real.exp (-X) ≤ Real.exp (-L) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem exp_neg_mul_log_two (k : ℕ) : Real.exp (-(k * Real.log 2)) = (1 / 2 : ℝ) ^ k := by
  rw [show -(k * Real.log 2) = k * (-Real.log 2) by ring, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log two_pos, one_div]

theorem log_two_gt : (69 / 100 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

def gZ (k' : ℕ) : ℝ := 16 * Real.exp 1 * scaleR k' ^ 2 * Real.exp (-(3 / 10 * scaleR k'))

theorem zBound_eq_gZ {k k' : ℕ} (h : k < k') : zBound k k' = gZ k' := by
  unfold zBound betaZ gZ
  rw [ite_eq_right (not_le.mpr h)]
  ring

theorem gZ_le {k' : ℕ} (hk : 29 ≤ k') :
    gZ k' ≤ 16 * Real.exp 1 * (1 / 2 : ℝ) ^ k' := by
  unfold gZ
  rw [← exp_neg_mul_log_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [scaleR_eq_exp']
  apply pow_mul_exp_le
  set L := (k' : ℝ) * Real.log 2
  have hL : 20 ≤ L := by
    have : (29 : ℝ) ≤ k' := by exact_mod_cast hk
    have := log_two_gt
    simp only [L]; nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L)
  push_cast
  nlinarith

theorem summable_gZ : Summable gZ := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (16 * Real.exp 1)) ?_
  filter_upwards [eventually_ge_atTop 29] with k' hk'
  rw [Real.norm_of_nonneg (by unfold gZ; positivity)]
  exact gZ_le hk'

theorem summable_zBound (k : ℕ) : Summable (zBound k) := by
  rw [← summable_nat_add_iff (k + 1)]
  refine (summable_nat_add_iff (k + 1)).mpr summable_gZ |>.congr fun n => ?_
  rw [zBound_eq_gZ (by omega)]

theorem zBound_nonneg (k k' : ℕ) : 0 ≤ zBound k k' := by
  unfold zBound
  have := betaZ_nonneg k k'
  positivity

theorem zZero_sub_le (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D)
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    {k j : ℕ} {i : Fin 2} {u : ℕ} (hch : Chosen k₀ k j u) (hiso : Isolated ys k₀ k j i u)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) (hs : |s.im - ys k j i u| ≤ 1) :
    ‖zZero D cW ϑ k₀ ys s - (aCoef D cW ϑ k j : ℂ) * pY (ys k j i u) s‖ ≤
      ∑' k', zBound k k' := by
  set X := (aCoef D cW ϑ k j : ℂ) * pY (ys k j i u) s
  set f : ℕ → ℂ := fun k' => zBlk D cW ϑ k₀ ys k' s - (if k' = k then X else 0)
  have hf : ∀ k', ‖f k'‖ ≤ zBound k k' := fun k' =>
    zBlk_sub_le (ϑ := ϑ) hcW hB hys hch hiso h0 h1 hs k'
  have hfs : Summable f := Summable.of_norm_bounded (summable_zBound k) hf
  have hite : HasSum (fun k' : ℕ => if k' = k then X else 0) X := hasSum_ite_eq k X
  have hz : Summable (fun k' => zBlk D cW ϑ k₀ ys k' s) :=
    (hfs.add hite.summable).congr fun k' => by simp [f]
  have e : zZero D cW ϑ k₀ ys s - X = ∑' k', f k' := by
    rw [zZero_eq, Summable.tsum_sub hz hite.summable, hite.tsum_eq]
  rw [e]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf
    (summable_zBound k))).trans
    (Summable.tsum_le_tsum hf (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf
      (summable_zBound k)) (summable_zBound k))

theorem tendsto_zBound : Tendsto (fun k => ∑' k', zBound k k') atTop (𝓝 0) := by
  have htail : Tendsto (fun k => ∑' n, gZ (n + (k + 1))) atTop (𝓝 0) :=
    (tendsto_sum_nat_add gZ).comp (tendsto_add_atTop_nat 1)
  have hgeo : Tendsto (fun k : ℕ => 32 * Real.exp 1 * 16 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (32 * Real.exp 1 * 16)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun k => tsum_nonneg (zBound_nonneg k))
    ?_ (by simpa using hgeo.add htail)
  filter_upwards [eventually_ge_atTop 10] with k hk
  rw [← (summable_zBound k).sum_add_tsum_nat_add (k + 1)]
  have etail : ∑' n, zBound k (n + (k + 1)) = ∑' n, gZ (n + (k + 1)) :=
    tsum_congr fun n => zBound_eq_gZ (by omega)
  rw [etail]
  gcongr
  set L := (k : ℝ) * Real.log 2 with hLdef
  have hL : 13 / 2 < L := by
    have : (10 : ℝ) ≤ k := by exact_mod_cast hk
    have := log_two_gt
    rw [hLdef]; nlinarith
  have hR : scaleR k = Real.exp L := scaleR_eq_exp' k
  have hk1 : (k + 1 : ℝ) ≤ scaleR k := by
    have := Nat.lt_two_pow_self (n := k)
    unfold scaleR
    exact_mod_cast this
  have hβ : ∀ k' ∈ Finset.range (k + 1), zBound k k' ≤
      2 * scaleR k ^ 2 * (8 * Real.exp 1 *
        (Real.exp (-(Real.log (scaleR k) ^ 2)) + Real.exp (-(6 / 5 * scaleR k)))) := by
    intro k' hk'
    have hle : k' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    unfold zBound betaZ
    rw [ite_eq_left hle]
    have h2 : scaleR k' ≤ scaleR k := by
      unfold scaleR; exact pow_le_pow_right₀ (by norm_num) hle
    have := scaleR_pos_aux k'
    gcongr
  refine (Finset.sum_le_sum hβ).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlog : Real.log (scaleR k) = L := by rw [hR, Real.log_exp]
  rw [hlog, hR]
  have h1 : Real.exp L ^ 3 * Real.exp (-(L ^ 2)) ≤ Real.exp (-L) :=
    pow_mul_exp_le 3 (by push_cast; nlinarith)
  have h2 : Real.exp L ^ 3 * Real.exp (-(6 / 5 * Real.exp L)) ≤ Real.exp (-L) := by
    apply pow_mul_exp_le 3
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L)
    push_cast
    nlinarith
  have hexpL : Real.exp (-L) = (1 / 2 : ℝ) ^ k := exp_neg_mul_log_two k
  have hk1' : (k + 1 : ℝ) ≤ Real.exp L := hR ▸ hk1
  have hE := Real.exp_pos L
  have hA := Real.exp_pos (-(L ^ 2))
  have hB' := Real.exp_pos (-(6 / 5 * Real.exp L))
  have he := Real.exp_pos 1
  calc ((k + 1 : ℕ) : ℝ) * (2 * Real.exp L ^ 2 * (8 * Real.exp 1 *
        (Real.exp (-(L ^ 2)) + Real.exp (-(6 / 5 * Real.exp L)))))
      ≤ Real.exp L * (2 * Real.exp L ^ 2 * (8 * Real.exp 1 *
        (Real.exp (-(L ^ 2)) + Real.exp (-(6 / 5 * Real.exp L))))) := by
        push_cast
        gcongr
    _ = 16 * Real.exp 1 * (Real.exp L ^ 3 * Real.exp (-(L ^ 2)) +
          Real.exp L ^ 3 * Real.exp (-(6 / 5 * Real.exp L))) := by ring
    _ ≤ 16 * Real.exp 1 * (Real.exp (-L) + Real.exp (-L)) := by gcongr
    _ = 32 * Real.exp 1 * 16 * (1 / 2 : ℝ) ^ k / 16 := by rw [hexpL]; ring_nf
    _ ≤ 32 * Real.exp 1 * 16 * (1 / 2 : ℝ) ^ k := by
        have : 0 ≤ 32 * Real.exp 1 * 16 * (1 / 2 : ℝ) ^ k := by positivity
        linarith
    _ = 32 * Real.exp 1 * 16 * ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]

end Selberg.ZeroCount
