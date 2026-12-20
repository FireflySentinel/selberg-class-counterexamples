module

public import SelbergDefinitions.RadialEuler.Heights
public import SelbergOrthogonality.RadialEuler.Densities
public import SelbergOrthogonality.RadialEuler.Heights.Isolation
public import SelbergOrthogonality.RadialEuler.Heights.LargeSieve
public import SelbergOrthogonality.RadialEuler.Heights.Sup
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

noncomputable section

open Complex Finset Filter MeasureTheory
open scoped Classical ENNReal
open scoped Topology

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

def wBlk (k : ℕ) : ℝ := scaleR k / (20 * mScale k)

def bLow (k j : ℕ) (g : Fin 2) : ℝ := groupLow k g + (2 * j - 1) * wBlk k

def sK (k : ℕ) : ℝ := Real.sqrt (Real.log (scaleR k))

def epsK (k : ℕ) : ℝ := 160 * sK k ^ 5 * Real.exp (-sK k)

def GoodBlk (D cW ϑ Cb Cc : ℝ) (k j : ℕ) (g : Fin 2) (ω : Fin (uCount k j) → ℝ) : Prop :=
  (∀ u, ω u ∈ Set.Icc (bLow k j g) (bLow k j g + wBlk k)) ∧
  (((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < Real.log (scaleR k) ^ 2).card : ℝ)
      ≤ epsK k * uCount k j) ∧
  (∀ i : ℕ, (2 : ℝ) ^ i ≤ 2 ^ k → ∀ c : ℕ → ℂ,
      ∑ u, ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ω u : ℂ) * I))‖ ^ 2 ≤
        Cb * (uCount k j + 2 ^ i * Real.log (2 ^ k)) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2) ∧
  (∀ x : ℝ, 0 < x →
      ‖∑ u, hInv D cW ϑ (ω u) x‖ ≤ Cc * Real.sqrt (uCount k j * Real.log (2 ^ k) / 2 ^ k))

theorem scaleR_pos (k : ℕ) : 0 < scaleR k := by unfold scaleR; positivity

theorem log_scaleR (k : ℕ) : Real.log (scaleR k) = k * Real.log 2 := by
  unfold scaleR; rw [Real.log_pow]

theorem log_scaleR_nonneg (k : ℕ) : 0 ≤ Real.log (scaleR k) := by
  rw [log_scaleR]; have := Real.log_pos one_lt_two; positivity

theorem sK_nonneg (k : ℕ) : 0 ≤ sK k := Real.sqrt_nonneg _

theorem sK_sq (k : ℕ) : sK k ^ 2 = Real.log (scaleR k) := Real.sq_sqrt (log_scaleR_nonneg k)

theorem scaleR_eq_exp (k : ℕ) : scaleR k = Real.exp (sK k ^ 2) := by
  rw [sK_sq, Real.exp_log (scaleR_pos k)]

theorem mScale_le_sK (k : ℕ) : (mScale k : ℝ) ≤ sK k := Nat.floor_le (Real.sqrt_nonneg _)

theorem sK_lt_mScale (k : ℕ) : sK k < mScale k + 1 := Nat.lt_floor_add_one _

theorem tendsto_sK : Tendsto sK atTop atTop := by
  have h1 : Tendsto (fun k : ℕ => Real.log (scaleR k)) atTop atTop := by
    simp_rw [log_scaleR]
    exact Tendsto.atTop_mul_const (Real.log_pos one_lt_two) tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp h1

theorem eventually_big : ∀ᶠ k in atTop, 2 ≤ sK k ∧ 20 * sK k ^ 5 ≤ Real.exp (sK k) := by
  have h1 : ∀ᶠ s in atTop, 2 ≤ s ∧ 20 * s ^ 5 ≤ Real.exp s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (Real.tendsto_exp_div_pow_atTop 5).eventually_ge_atTop 20] with s hs h20
    refine ⟨hs, ?_⟩
    have : 0 < s ^ 5 := by positivity
    rwa [le_div_iff₀ this] at h20
  exact tendsto_sK.eventually h1

theorem uCount_le {k j : ℕ} (hj : j < mScale k) :
    (uCount k j : ℝ) ≤ scaleR k * Real.exp (-sK k) := by
  have hm : (0 : ℝ) < mScale k := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hR := scaleR_pos k
  have hL := log_scaleR_nonneg k
  have hms := mScale_le_sK k
  have hs := sK_nonneg k
  have hjm : (j : ℝ) + 1 ≤ mScale k := by exact_mod_cast hj
  have h1 : Real.log (scaleR k) * ((j : ℝ) / mScale k) ≤ Real.log (scaleR k) - sK k := by
    have h2 : sK k * mScale k ≤ Real.log (scaleR k) := by
      rw [← sK_sq]; nlinarith
    have h3 : Real.log (scaleR k) * ((j : ℝ) / mScale k) =
        Real.log (scaleR k) - Real.log (scaleR k) * (mScale k - j) / mScale k := by
      field_simp; ring
    rw [h3, sub_le_sub_iff_left, le_div_iff₀ hm]
    nlinarith
  calc (uCount k j : ℝ) ≤ scaleR k ^ ((j : ℝ) / mScale k) :=
        Nat.floor_le (Real.rpow_nonneg hR.le _)
    _ = Real.exp (Real.log (scaleR k) * ((j : ℝ) / mScale k)) := Real.rpow_def_of_pos hR _
    _ ≤ Real.exp (Real.log (scaleR k) - sK k) := Real.exp_le_exp.mpr h1
    _ = scaleR k * Real.exp (-sK k) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hR]

theorem big_facts {k : ℕ} (h2 : 2 ≤ sK k) (h20 : 20 * sK k ^ 5 ≤ Real.exp (sK k)) :
    1 ≤ mScale k ∧ 0 < wBlk k ∧ Real.log (scaleR k) ^ 2 ≤ 3 / 10 * scaleR k ∧
      Real.log (scaleR k) ^ 2 ≤ wBlk k ∧ 20 * (mScale k : ℝ) ≤ Real.exp (sK k) ∧
      400 ≤ Real.exp (sK k) ∧ (mScale k : ℝ) ≤ sK k := by
  have hms := mScale_le_sK k
  have hlt := sK_lt_mScale k
  have hm1 : 1 ≤ mScale k := by
    have : (1 : ℝ) < mScale k + 1 := by linarith
    exact_mod_cast (show (0 : ℝ) < mScale k by linarith)
  have hm : (0 : ℝ) < mScale k := by exact_mod_cast hm1
  have hR := scaleR_pos k
  have hs : 0 < sK k := by linarith
  have hRe : Real.exp (sK k) ≤ scaleR k := by
    rw [scaleR_eq_exp]; apply Real.exp_le_exp.mpr; nlinarith
  have hlog : Real.log (scaleR k) ^ 2 = sK k ^ 4 := by rw [← sK_sq]; ring
  have h45 : sK k ^ 4 ≤ sK k ^ 5 := by
    have : 1 ≤ sK k := by linarith
    calc sK k ^ 4 = sK k ^ 4 * 1 := by ring
      _ ≤ sK k ^ 4 * sK k := by gcongr
      _ = sK k ^ 5 := by ring
  have h15 : sK k ≤ sK k ^ 5 := by
    have : 1 ≤ sK k := by linarith
    calc sK k = sK k * 1 := by ring
      _ ≤ sK k * sK k ^ 4 := by gcongr; exact one_le_pow₀ this
      _ = sK k ^ 5 := by ring
  have hw : 0 < wBlk k := by unfold wBlk; positivity
  refine ⟨hm1, hw, ?_, ?_, ?_, ?_, hms⟩
  · rw [hlog]; nlinarith
  · rw [hlog]; unfold wBlk
    rw [le_div_iff₀ (by positivity)]
    have : sK k ^ 4 * (20 * mScale k) ≤ sK k ^ 4 * (20 * sK k) := by gcongr
    nlinarith
  · nlinarith
  · have h32 : (32 : ℝ) ≤ sK k ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) h2 5
      norm_num at this; linarith
    nlinarith

theorem group_mem_bounds {k : ℕ} {g : Fin 2} {y : ℝ}
    (hy : y ∈ Set.Icc (groupLow k g) (groupHigh k g)) :
    6 / 5 * scaleR k ≤ y ∧ y ≤ 9 / 5 * scaleR k := by
  have hR := scaleR_pos k
  obtain ⟨h1, h2⟩ := hy
  unfold groupLow at h1; unfold groupHigh at h2
  fin_cases g <;> simp at h1 h2 <;> constructor <;> nlinarith

theorem group_sep {k k' : ℕ} {g g' : Fin 2} {y y' : ℝ} (hne : k ≠ k' ∨ g ≠ g')
    (hy : y ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hy' : y' ∈ Set.Icc (groupLow k' g') (groupHigh k' g')) :
    3 / 10 * scaleR k ≤ |y - y'| := by
  have hR := scaleR_pos k
  have hR' := scaleR_pos k'
  obtain ⟨a1, a2⟩ := group_mem_bounds hy
  obtain ⟨b1, b2⟩ := group_mem_bounds hy'
  rcases lt_trichotomy k k' with h | h | h
  · have : 2 * scaleR k ≤ scaleR k' := by
      unfold scaleR
      calc (2 : ℝ) * 2 ^ k = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · subst h
    have hg : g ≠ g' := by tauto
    rw [le_abs]
    obtain ⟨c1, c2⟩ := hy
    obtain ⟨d1, d2⟩ := hy'
    unfold groupLow groupHigh at *
    fin_cases g <;> fin_cases g' <;> simp at hg c1 c2 d1 d2 ⊢ <;>
      first | (left; linarith) | (right; linarith)
  · have : 2 * scaleR k' ≤ scaleR k := by
      unfold scaleR
      calc (2 : ℝ) * 2 ^ k' = 2 ^ (k' + 1) := by ring
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem block_in_group {k j : ℕ} {g : Fin 2} (hj1 : 1 ≤ j) (hj : j < mScale k) {y : ℝ}
    (hy : y ∈ Set.Icc (bLow k j g) (bLow k j g + wBlk k)) :
    y ∈ Set.Icc (groupLow k g) (groupHigh k g) := by
  have hm : (0 : ℝ) < mScale k := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hR := scaleR_pos k
  have hw : 0 ≤ wBlk k := by unfold wBlk; positivity
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjm : (j : ℝ) + 1 ≤ mScale k := by exact_mod_cast hj
  have hjw : 2 * j * wBlk k ≤ scaleR k / 10 := by
    unfold wBlk
    rw [show 2 * (j : ℝ) * (scaleR k / (20 * mScale k)) = scaleR k / 10 * (j / mScale k) by
      field_simp; ring]
    have : (j : ℝ) / mScale k ≤ 1 := by rw [div_le_one hm]; linarith
    nlinarith
  obtain ⟨h1, h2⟩ := hy
  unfold bLow at h1 h2
  have hdiff : groupHigh k g = groupLow k g + scaleR k / 10 := by
    unfold groupHigh groupLow; fin_cases g <;> simp <;> ring
  constructor
  · nlinarith
  · rw [hdiff]; nlinarith

theorem block_sep {k j j' : ℕ} {g : Fin 2} (hjj : j ≠ j') {y y' : ℝ} (hw : 0 ≤ wBlk k)
    (hy : y ∈ Set.Icc (bLow k j g) (bLow k j g + wBlk k))
    (hy' : y' ∈ Set.Icc (bLow k j' g) (bLow k j' g + wBlk k)) :
    wBlk k ≤ |y - y'| := by
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨h1', h2'⟩ := hy'
  unfold bLow at *
  rcases lt_or_gt_of_ne hjj with h | h
  · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

private theorem ae_distinct_in_block {a L : ℝ} (hL : 0 < L) (U : ℕ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin U => unifMeas a L), Function.Injective ω := by
  classical
  have hpair (u u' : Fin U) :
      ∀ᵐ ω ∂Measure.pi (fun _ : Fin U => unifMeas a L), ω u = ω u' → u = u' := by
    by_cases heq : u = u'
    · exact Eventually.of_forall (fun _ _ => heq)
    · rw [ae_iff]
      simp only [not_imp, heq, not_false_eq_true, and_true]
      apply le_antisymm _ bot_le
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      change _ ≤ (0 : ℝ≥0∞) + ε
      rw [zero_add]
      let δ : ℝ := (ε : ℝ) * L / 2
      have hδ : 0 < δ := by exact div_pos (mul_pos (by exact_mod_cast hε) hL) two_pos
      calc (Measure.pi fun _ : Fin U => unifMeas a L) {ω | ω u = ω u'}
          ≤ (Measure.pi fun _ : Fin U => unifMeas a L) {ω | |ω u - ω u'| < δ} :=
            measure_mono (fun ω hω => by
              change ω u = ω u' at hω
              change |ω u - ω u'| < δ
              rw [hω, sub_self, abs_zero]
              exact hδ)
        _ ≤ ENNReal.ofReal (2 * δ / L) := pair_close hL heq
        _ = ε := by
          rw [show 2 * δ / L = (ε : ℝ) by dsimp [δ]; field_simp, ENNReal.ofReal_coe_nnreal]
  exact ae_all_iff.mpr fun u => ae_all_iff.mpr fun u' => hpair u u'

theorem block_exists (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ Cb Cc : ℝ, ∃ k₁ : ℕ, ∀ k j : ℕ, ∀ g : Fin 2, k₁ ≤ k → 1 ≤ j → j < mScale k →
      ∃ ω, GoodBlk D cW ϑ Cb Cc k j g ω ∧ Function.Injective ω := by
  obtain ⟨Cb, hCb⟩ := ls_block
  obtain ⟨Cc, kc, hCc⟩ := sup_block hD hcW hϑ0 hϑ1
  obtain ⟨kb, hkb⟩ := eventually_atTop.mp eventually_big
  refine ⟨Cb, Cc, max (max kc kb) 1, fun k j g hk hj1 hj => ?_⟩
  have hkc : kc ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkb' : kb ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨h2, h20⟩ := hkb k hkb'
  obtain ⟨hm1, hw, -, -, h20m, h400, hms⟩ := big_facts h2 h20
  set U := uCount k j with hU
  set a := bLow k j g with ha
  set L := wBlk k with hLdef
  have hR := scaleR_pos k
  have hm : (0 : ℝ) < mScale k := by exact_mod_cast hm1
  have hUle := uCount_le hj
  have hs : 0 < sK k := by linarith
  have hE : 0 < Real.exp (-sK k) := Real.exp_pos _
  have hEinv : Real.exp (-sK k) * Real.exp (sK k) = 1 := by
    rw [← Real.exp_add]; simp
  have hUL : (U : ℝ) ≤ L := by
    rw [hLdef]; unfold wBlk
    rw [le_div_iff₀ (by positivity)]
    calc (U : ℝ) * (20 * mScale k) ≤ scaleR k * Real.exp (-sK k) * Real.exp (sK k) := by
          have := mul_le_mul hUle h20m (by positivity) (by positivity)
          linarith
      _ = scaleR k := by rw [mul_assoc, hEinv, mul_one]
  have hUR : (U : ℝ) ≤ 2 ^ k := by
    have : Real.exp (-sK k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have : scaleR k * Real.exp (-sK k) ≤ scaleR k := by nlinarith
    exact le_trans hUle this
  have hULL : (U : ℝ) * 2 ^ k ≤ L ^ 2 * Real.log (2 ^ k) := by
    have hlog : Real.log (2 ^ k : ℝ) = sK k ^ 2 := (sK_sq k).symm
    rw [hlog, hLdef]; unfold wBlk
    have hE400 : Real.exp (-sK k) ≤ 1 / 400 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have hsm : (mScale k : ℝ) ^ 2 ≤ sK k ^ 2 := by gcongr
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hRR : (2 : ℝ) ^ k = scaleR k := rfl
    rw [hRR]
    calc (U : ℝ) * scaleR k * (20 * mScale k) ^ 2
        ≤ scaleR k * Real.exp (-sK k) * scaleR k * (400 * sK k ^ 2) := by
          have : (20 * (mScale k : ℝ)) ^ 2 ≤ 400 * sK k ^ 2 := by nlinarith
          have h0 : 0 ≤ (U : ℝ) := Nat.cast_nonneg _
          calc (U : ℝ) * scaleR k * (20 * mScale k) ^ 2 ≤ (U : ℝ) * scaleR k * (400 * sK k ^ 2) := by
                gcongr
            _ ≤ scaleR k * Real.exp (-sK k) * scaleR k * (400 * sK k ^ 2) := by gcongr
      _ ≤ scaleR k ^ 2 * sK k ^ 2 := by
          have : 0 ≤ scaleR k ^ 2 * sK k ^ 2 := by positivity
          nlinarith
  have hag : (2 : ℝ) ^ k ≤ a := by
    have := (block_in_group (g := g) hj1 hj (y := a) ⟨le_rfl, by linarith⟩).1
    have h1 := (group_mem_bounds (block_in_group (g := g) hj1 hj (y := a) ⟨le_rfl, by linarith⟩)).1
    show scaleR k ≤ a
    nlinarith
  have haL : a + L ≤ 2 * 2 ^ k := by
    have h1 := (group_mem_bounds (block_in_group (g := g) hj1 hj (y := a + L) ⟨by linarith, le_rfl⟩)).2
    show a + L ≤ 2 * scaleR k
    nlinarith
  have := unifMeas_isProb (a := a) hw
  set ν := Measure.pi fun _ : Fin U => unifMeas a L with hν
  have hεpos : 0 < epsK k := by unfold epsK; positivity
  have hδpos : 0 < Real.log (scaleR k) ^ 2 := by
    have : 0 < Real.log (scaleR k) := by rw [← sK_sq]; positivity
    positivity
  have hA := isolation_block hw hδpos hεpos U (a := a)
  have hA' : 2 * U * Real.log (scaleR k) ^ 2 / (L * epsK k) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hlog : Real.log (scaleR k) ^ 2 = sK k ^ 4 := by rw [← sK_sq]; ring
    rw [hlog, hLdef]; unfold wBlk epsK
    rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : (U : ℝ) * mScale k ≤ scaleR k * Real.exp (-sK k) * sK k :=
      mul_le_mul hUle hms (Nat.cast_nonneg _) (by positivity)
    have h4 : 0 < sK k ^ 4 := by positivity
    nlinarith
  have hB := hCb k U a L hk1 hw hUL
  have hC := hCc k U a L hkc hag haL hw hULL hUR
  have hD0 := unif_pi_box hw U (a := a)
  set SA := {ω : Fin U → ℝ | epsK k * U <
    ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < Real.log (scaleR k) ^ 2).card : ℝ)}
  set SB := {ω : Fin U → ℝ | ∃ i : ℕ, (2 : ℝ) ^ i ≤ 2 ^ k ∧ ∃ c : ℕ → ℂ,
        Cb * (U + 2 ^ i * Real.log (2 ^ k)) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 <
          ∑ u, ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ω u : ℂ) * I))‖ ^ 2}
  set SC := {ω : Fin U → ℝ | ∃ x : ℝ, 0 < x ∧ Cc * Real.sqrt (U * Real.log (2 ^ k) / 2 ^ k) <
          ‖∑ u, hInv D cW ϑ (ω u) x‖}
  set SD := {ω : Fin U → ℝ | ∃ u, ω u ∉ Set.Icc a (a + L)}
  set SE := {ω : Fin U → ℝ | ¬ Function.Injective ω}
  have hE : ν.real SE = 0 := by
    rw [Measure.real_def, show ν SE = 0 from ae_iff.mp (ae_distinct_in_block hw U), ENNReal.toReal_zero]
  have hsum : ν.real (SA ∪ SB ∪ SC ∪ SD ∪ SE) < 1 := by
    have h0 := measureReal_union_le (μ := ν) (SA ∪ SB ∪ SC ∪ SD) SE
    have h1 := measureReal_union_le (μ := ν) (SA ∪ SB ∪ SC) SD
    have h2 := measureReal_union_le (μ := ν) (SA ∪ SB) SC
    have h3 := measureReal_union_le (μ := ν) SA SB
    linarith
  have hne : ∃ ω, ω ∉ SA ∪ SB ∪ SC ∪ SD ∪ SE := by
    by_contra hcon
    push Not at hcon
    have : SA ∪ SB ∪ SC ∪ SD ∪ SE = Set.univ := Set.eq_univ_of_forall hcon
    rw [this, probReal_univ] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨ω, hω⟩ := hne
  simp only [Set.mem_union, not_or] at hω
  obtain ⟨⟨⟨⟨hωA, hωB⟩, hωC⟩, hωD⟩, hωE⟩ := hω
  refine ⟨ω, ⟨?_, ?_, ?_, ?_⟩, not_not.mp hωE⟩
  · intro u
    by_contra hu
    exact hωD ⟨u, hu⟩
  · simpa [SA] using hωA
  · intro i hi c
    by_contra hlt
    exact hωB ⟨i, hi, c, lt_of_not_ge hlt⟩
  · intro x hx
    by_contra hlt
    exact hωC ⟨x, hx, lt_of_not_ge hlt⟩

theorem heights_exist (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ k₀ : ℕ, ∃ ys : ℕ → ℕ → Fin 2 → ℕ → ℝ,
      (∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g)) ∧
      (∀ k j g u k' j' g' u', Chosen k₀ k j u → Chosen k₀ k' j' u' →
        ys k j g u = ys k' j' g' u' → (k, j, g, u) = (k', j', g', u')) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k →
        (((range (uCount k j)).filter fun u => ¬ Isolated ys k₀ k j g u).card : ℝ) ≤
          ε k * uCount k j) ∧
      (∃ C : ℝ, ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ i : ℕ, 2 ^ i ≤ scaleR k →
        ∀ c : ℕ → ℂ,
          ∑ u ∈ range (uCount k j),
              ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ys k j g u : ℂ) * I))‖ ^ 2 ≤
            C * (uCount k j + 2 ^ i * Real.log (scaleR k)) *
              ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2) ∧
      (∃ C : ℝ, ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) x‖ ≤
          C * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k)) := by
  obtain ⟨Cb, Cc, k₁, hblk⟩ := block_exists hD hcW hϑ0 hϑ1
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp eventually_big
  set k₀ := max k₁ k₂ with hk₀
  let pts : ∀ k j : ℕ, Fin 2 → Fin (uCount k j) → ℝ := fun k j g =>
    if h : ∃ ω, GoodBlk D cW ϑ Cb Cc k j g ω ∧ Function.Injective ω then h.choose else fun _ => 0
  have hpts : ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k →
      GoodBlk D cW ϑ Cb Cc k j g (pts k j g) ∧ Function.Injective (pts k j g) := by
    intro k j g hk hj1 hj
    have hex := hblk k j g (le_trans (le_max_left _ _) hk) hj1 hj
    simp only [pts, dite_eq_left hex]
    exact hex.choose_spec
  let ys : ℕ → ℕ → Fin 2 → ℕ → ℝ := fun k j g u =>
    if hu : u < uCount k j then pts k j g ⟨u, hu⟩ else 0
  have hys : ∀ k j g (u : Fin (uCount k j)), ys k j g u = pts k j g u := by
    intro k j g u
    simp only [ys, dite_eq_left u.2]
  have hblock : ∀ k j g u, Chosen k₀ k j u →
      ys k j g u ∈ Set.Icc (bLow k j g) (bLow k j g + wBlk k) := by
    rintro k j g u ⟨hk, hj1, hj, hu⟩
    have := (hpts k j g hk hj1 hj).1.1 ⟨u, hu⟩
    simpa [ys, dite_eq_left hu] using this
  refine ⟨k₀, ys, ?_, ?_, ?_, ?_, ?_⟩
  · intro k j u g hc
    exact block_in_group hc.2.1 hc.2.2.1 (hblock k j g u hc)
  · intro k j g u k' j' g' u' hch hch' heq
    have hy := hblock k j g u hch
    have hy' := hblock k' j' g' u' hch'
    by_cases hkg : k = k' ∧ g = g'
    · obtain ⟨rfl, rfl⟩ := hkg
      by_cases hjj : j = j'
      · subst hjj
        have hi := (hpts k j g hch.1 hch.2.1 hch.2.2.1).2
        have hfin : (⟨u, hch.2.2.2⟩ : Fin (uCount k j)) = ⟨u', hch'.2.2.2⟩ := by
          apply hi
          rw [← hys, ← hys]
          exact heq
        have hval : u = u' := congrArg Fin.val hfin
        rw [hval]
      · have hw : 0 < wBlk k := by
          have hm : (0 : ℝ) < mScale k := by exact_mod_cast Nat.zero_lt_of_lt hch.2.2.1
          exact div_pos (scaleR_pos k) (mul_pos (by norm_num) hm)
        have hsep := block_sep hjj hw.le hy hy'
        simp only [heq, sub_self, abs_zero] at hsep
        exact (hw.not_ge hsep).elim
    · have hor : k ≠ k' ∨ g ≠ g' := by tauto
      have hg := group_sep hor (block_in_group hch.2.1 hch.2.2.1 hy)
        (block_in_group hch'.2.1 hch'.2.2.1 hy')
      simp only [heq, sub_self, abs_zero] at hg
      have hp := scaleR_pos k
      linarith
  · refine ⟨epsK, ?_, ?_⟩
    · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp tendsto_sK
      have h' := h.const_mul 160
      simp only [mul_zero] at h'
      refine h'.congr fun k => ?_
      simp [epsK, mul_assoc]
    · intro k j g hk hj1 hj
      have hgood := (hpts k j g hk hj1 hj).1
      obtain ⟨h2, h20⟩ := hk₂ k (le_trans (le_max_right _ _) hk)
      obtain ⟨-, hw, hsep1, hsep2, -, -, -⟩ := big_facts h2 h20
      refine le_trans ?_ hgood.2.1
      have hsub : ((range (uCount k j)).filter fun u => ¬ Isolated ys k₀ k j g u) ⊆
          ((Finset.univ.filter fun u : Fin (uCount k j) => ∃ u', u' ≠ u ∧
            |pts k j g u - pts k j g u'| < Real.log (scaleR k) ^ 2).map
              ⟨Fin.val, Fin.val_injective⟩) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        obtain ⟨hu, hni⟩ := hu
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        refine ⟨⟨u, hu⟩, ?_, rfl⟩
        unfold Isolated at hni
        push Not at hni
        obtain ⟨k', j', g', u', hch', hne, hlt⟩ := hni
        have hch : Chosen k₀ k j u := ⟨hk, hj1, hj, hu⟩
        have hy := hblock k j g u hch
        have hy' := hblock k' j' g' u' hch'
        by_cases hkg : k = k' ∧ g = g'
        · obtain ⟨rfl, rfl⟩ := hkg
          by_cases hjj : j = j'
          · subst hjj
            have hu' : u' ≠ u := by
              intro h; apply hne; rw [h]
            refine ⟨⟨u', hch'.2.2.2⟩, fun h => hu' (congrArg Fin.val h), ?_⟩
            rw [← hys, ← hys]
            exact hlt
          · exfalso
            have := block_sep hjj hw.le hy hy'
            linarith
        · exfalso
          have hor : k ≠ k' ∨ g ≠ g' := by tauto
          have := group_sep hor (block_in_group hj1 hj hy)
            (block_in_group hch'.2.1 hch'.2.2.1 hy')
          linarith
      calc (((range (uCount k j)).filter fun u => ¬ Isolated ys k₀ k j g u).card : ℝ)
          ≤ (((Finset.univ.filter fun u : Fin (uCount k j) => ∃ u', u' ≠ u ∧
            |pts k j g u - pts k j g u'| < Real.log (scaleR k) ^ 2).map
              ⟨Fin.val, Fin.val_injective⟩).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = _ := by rw [Finset.card_map]
  · refine ⟨Cb, fun k j g hk hj1 hj i hi c => ?_⟩
    have h := (hpts k j g hk hj1 hj).1.2.2.1 i hi c
    rw [Finset.sum_range]
    simp only [hys]
    exact h
  · refine ⟨Cc, fun k j g hk hj1 hj x hx => ?_⟩
    have h := (hpts k j g hk hj1 hj).1.2.2.2 x hx
    rw [Finset.sum_range]
    simp only [hys]
    exact h

end Selberg.RadialEuler
