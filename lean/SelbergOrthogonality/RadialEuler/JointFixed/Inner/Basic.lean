module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.RadialEuler.PrimeBound

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem ev_le {e₁ e₂ : ℝ} (h : e₁ < e₂) (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Q : ℝ in atTop, C * Q ^ e₁ ≤ δ * Q ^ e₂ := by
  have h1 : Tendsto (fun Q : ℝ => C * Q ^ (-(e₂ - e₁))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (sub_pos.2 h)).const_mul C
    rwa [mul_zero] at this
  filter_upwards [(tendsto_order.1 h1).2 δ hδ, eventually_gt_atTop 0] with Q hQ hQ0
  have e : Q ^ e₁ = Q ^ (-(e₂ - e₁)) * Q ^ e₂ := by
    rw [← rpow_add hQ0]
    congr 1
    ring
  calc C * Q ^ e₁ = (C * Q ^ (-(e₂ - e₁))) * Q ^ e₂ := by rw [e]; ring
    _ ≤ δ * Q ^ e₂ := mul_le_mul_of_nonneg_right hQ.le (rpow_nonneg hQ0.le _)

theorem ev_pstar (X : ℝ) : ∀ᶠ Q : ℝ in atTop, X ≤ pstar Q ∧ Real.sqrt Q ≤ pstar Q := by
  filter_upwards [ev_le (show (0 : ℝ) < 4 / 5 by norm_num) (2 * X) 1 one_pos,
    ev_le (show (1 / 2 : ℝ) < 4 / 5 by norm_num) 2 1 one_pos, eventually_ge_atTop 1]
    with Q h1 h2 hQ
  have hb := (pstar_bounds hQ).1
  rw [rpow_zero] at h1
  refine ⟨by linarith, ?_⟩
  rw [Real.sqrt_eq_rpow]
  linarith

theorem jker_weight {d : ℝ} (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ ξ * |jker d (q * t)| ≤ C * q ^ (-ξ) := by
  obtain ⟨C, hC, h⟩ := jker_deriv_bound hd 0
  refine ⟨C, hC, fun ξ hξ0 hξ1 q hq0 hq1 t ht => ?_⟩
  have hj := h (q * t)
  rw [iteratedDeriv_zero] at hj
  have hqt : 0 ≤ q * t := mul_nonneg hq0.le ht
  rw [abs_of_nonneg hqt] at hj
  have h1 : 1 ≤ 1 + q * t := by linarith
  have h2 : (1 + q * t) ^ (-((d - 1) / 2)) ≤ (1 + q * t) ^ (-ξ) :=
    rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h3 : (1 + t) ^ ξ ≤ (1 + q * t) ^ ξ * q ^ (-ξ) := by
    rw [rpow_neg hq0.le, ← div_eq_mul_inv, ← div_rpow (by linarith) hq0.le]
    refine rpow_le_rpow (by linarith) ?_ hξ0
    rw [le_div_iff₀ hq0]
    nlinarith
  calc (1 + t) ^ ξ * |jker d (q * t)|
      ≤ ((1 + q * t) ^ ξ * q ^ (-ξ)) * (C * (1 + q * t) ^ (-ξ)) :=
        mul_le_mul h3 (hj.trans (mul_le_mul_of_nonneg_left h2 hC.le)) (abs_nonneg _)
          (mul_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg hq0.le _))
    _ = C * q ^ (-ξ) * ((1 + q * t) ^ ξ * (1 + q * t) ^ (-ξ)) := by ring
    _ = C * q ^ (-ξ) := by rw [← rpow_add (by linarith), add_neg_cancel, rpow_zero, mul_one]

theorem rad_one_rpow {d Q ξ : ℝ} (hQ : 0 < Q) : rad d Q 1 ^ (-ξ) = Q ^ (ξ / d) := by
  unfold rad
  rw [← rpow_mul (by positivity), show (1 : ℝ) / Q = Q⁻¹ from one_div Q, inv_rpow hQ.le,
    ← rpow_neg hQ.le]
  congr 1
  ring

theorem gam_ge {d Q G η s : ℝ} (hQ : 0 < Q) (hG : 0 ≤ G) (hη : 0 ≤ η) (hs : 0 ≤ s) :
    G ≤ gam d Q G η s := by
  unfold gam
  have : 0 ≤ Q * s ^ d := mul_nonneg hQ.le (rpow_nonneg hs d)
  exact le_mul_of_one_le_right hG (one_le_rpow (by linarith) hη)

theorem wMult_mul {cW ϑ : ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    wMult cW ϑ (m * n) = wMult cW ϑ m * wMult cW ϑ n := by
  have e : ∀ k : ℕ, wMult cW ϑ k = k.factorization.prod fun p j => wDecay cW ϑ p ^ j := by
    intro k
    rw [wMult, Finsupp.prod, Nat.support_factorization]
  rw [e, e, e, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem wMult_prime {cW ϑ : ℝ} {p : ℕ} (hp : p.Prime) : wMult cW ϑ p = wDecay cW ϑ p := by
  rw [wMult, hp.primeFactors, Finset.prod_singleton, hp.factorization_self, pow_one]

theorem wMult_nonneg (cW ϑ : ℝ) (n : ℕ) : 0 ≤ wMult cW ϑ n :=
  Finset.prod_nonneg fun p _ => pow_nonneg (PrimeBound.wDecay_pos cW ϑ p).le _

theorem wDecay_le_one {cW ϑ x : ℝ} (hcW : 0 < cW) (hx : 1 ≤ x) : wDecay cW ϑ x ≤ 1 := by
  unfold wDecay aDecay
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg hcW.le (rpow_nonneg (Real.log_nonneg hx) ϑ))

theorem wMult_le_one {cW ϑ : ℝ} (hcW : 0 < cW) (n : ℕ) : wMult cW ϑ n ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => pow_nonneg (PrimeBound.wDecay_pos cW ϑ p).le _) fun p hp =>
    pow_le_one₀ (PrimeBound.wDecay_pos cW ϑ p).le
      (wDecay_le_one hcW (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

theorem cmult_norm_wMult {cW ϑ : ℝ} {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ wDecay cW ϑ p)
    {n : ℕ} (hn : n ≠ 0) : ‖cmult c n‖ ≤ wMult cW ϑ n := by
  rw [cmult_apply hn, Finsupp.prod, Nat.support_factorization, norm_prod, wMult]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc p (Nat.prime_of_mem_primeFactors hp)) _

theorem cmult_comp {cW ϑ ε : ℝ} {c : ℕ → ℂ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : ∀ p, p.Prime → ‖c p‖ ≤ ε * wDecay cW ϑ p) {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    ‖cmult c n‖ ≤ ε ^ 2 * wMult cW ϑ n := by
  have hc' : ∀ p, p.Prime → ‖c p‖ ≤ wDecay cW ϑ p := fun p hp =>
    (hc p hp).trans (mul_le_of_le_one_left (PrimeBound.wDecay_pos cW ϑ p).le hε1)
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact hnp (hm ▸ hq)
  have hq' := Nat.minFac_prime hm1
  obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm'
    exact hm0 hm'
  have hw := PrimeBound.wDecay_pos cW ϑ n.minFac
  have hw' := PrimeBound.wDecay_pos cW ϑ m.minFac
  rw [hm, hm', cmult_mul, cmult_mul, cmult_prime _ hq, cmult_prime _ hq', norm_mul, norm_mul,
    wMult_mul hq.ne_zero (mul_ne_zero hq'.ne_zero hm'0), wMult_mul hq'.ne_zero hm'0,
    wMult_prime hq, wMult_prime hq']
  calc ‖c n.minFac‖ * (‖c m.minFac‖ * ‖cmult c m'‖)
      ≤ (ε * wDecay cW ϑ n.minFac) * ((ε * wDecay cW ϑ m.minFac) * wMult cW ϑ m') :=
        mul_le_mul (hc _ hq) (mul_le_mul (hc _ hq') (cmult_norm_wMult hc' hm'0) (norm_nonneg _)
          (mul_nonneg hε0 hw'.le))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hε0 hw.le)
    _ = ε ^ 2 * (wDecay cW ϑ n.minFac * (wDecay cW ϑ m.minFac * wMult cW ϑ m')) := by ring

theorem cMeas_bound {cW ϑ ε : ℝ} {bp : ℕ → ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hb : ∀ p, |bp p| ≤ ε * wDecay cW ϑ p) (n : ℕ) :
    |cMeas bp n| ≤ ε ^ 2 * wMult cW ϑ n := by
  unfold cMeas comp
  split_ifs with h
  · refine (Complex.abs_re_le_norm _).trans ?_
    exact cmult_comp (c := fun p => ((bp p : ℝ) : ℂ)) hε0 hε1
      (fun p _ => by
        show ‖((bp p : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hb p) h.1 h.2
  · rw [abs_zero]
    exact mul_nonneg (pow_nonneg hε0 2) (wMult_nonneg cW ϑ n)

theorem cMeas_pow {cW ϑ ε ξ : ℝ} (hcW : 0 < cW) {bp : ℕ → ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hξ : 0 ≤ ξ) (hb : ∀ p, |bp p| ≤ ε * wDecay cW ϑ p) (n : ℕ) :
    |cMeas bp n| ≤ ε ^ 2 * (n : ℝ) ^ ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : cMeas bp 0 = 0 := by
      unfold cMeas comp
      rw [ite_eq_right (by omega)]
    rw [this, abs_zero]
    exact mul_nonneg (pow_nonneg hε0 2) (rpow_nonneg (Nat.cast_nonneg _) _)
  · calc |cMeas bp n| ≤ ε ^ 2 * wMult cW ϑ n := cMeas_bound hε0 hε1 hb n
      _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left (wMult_le_one hcW n) (pow_nonneg hε0 2)
      _ ≤ ε ^ 2 * (n : ℝ) ^ ξ :=
        mul_le_mul_of_nonneg_left (one_le_rpow (by exact_mod_cast hn) hξ) (pow_nonneg hε0 2)

theorem cMeas_vanish {bp : ℕ → ℝ} {P : ℝ} (hP : 4 < P)
    (h0 : ∀ q : ℕ, q.Prime → (q : ℝ) < P / 2 → bp q = 0) {n : ℕ} (hn : (n : ℝ) ≤ P) :
    cMeas bp n = 0 := by
  unfold cMeas comp
  split_ifs with h
  · obtain ⟨h2, hnp⟩ := h
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have h1 : (n.minFac : ℝ) ^ 2 ≤ P := by
      have : ((n.minFac ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
      push_cast at this
      linarith
    have hqP : (n.minFac : ℝ) < P / 2 := by
      by_contra hc
      push Not at hc
      have hq0 : (0 : ℝ) ≤ P / 2 := by linarith
      have := mul_le_mul hc hc hq0 (hq0.trans hc)
      nlinarith
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    rw [bCoef, hm, cmult_mul, cmult_prime _ hq]
    simp [h0 _ hq hqP]
  · rfl

theorem cov_rad {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) (G : ℝ → ℝ) :
    ∫ n in Ioi 0, ω₀ d Q * G n = ∫ s in Ioi 0, G (Q * s ^ d) * (Ωc d * s ^ (d - 1)) := by
  have h1 := integral_comp_rpow_Ioi (fun x => G (Q * x)) hd.ne'
  have h2 : ∫ x in Ioi 0, G (Q * x) = Q⁻¹ * ∫ n in Ioi 0, G n := by
    have := integral_comp_mul_left_Ioi (fun n => G n) 0 hQ
    rw [mul_zero] at this
    rw [this, smul_eq_mul]
  rw [integral_const_mul, ← ω₀_mul hd hQ]
  have h3 : ∫ n in Ioi 0, G n = Q * ∫ x in Ioi 0, G (Q * x) := by
    rw [h2]
    field_simp
  rw [h3, ← h1, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [smul_eq_mul, abs_of_pos hd]
  ring

theorem rI_cov {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) (hab : c.a ≤ c.b)
    (h : ℝ → ℝ) :
    ∫ s in rI d Q c, h s * (Ωc d * s ^ (d - 1)) = ω₀ d Q * ∫ x in c.a..c.b, h (rad d Q x) := by
  have hb : 0 ≤ c.b := ha.trans hab
  have key := cov_rad hd hQ ((Ioc c.a c.b).indicator fun x => h (rad d Q x))
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc c.a c.b ⊆ Ioi 0 from fun x hx => lt_of_le_of_lt ha hx.1)] at key
  rw [intervalIntegral.integral_of_le hab, key]
  have e : ∫ s in Ioi 0, (Ioc c.a c.b).indicator (fun x => h (rad d Q x)) (Q * s ^ d) *
      (Ωc d * s ^ (d - 1)) =
      ∫ s in Ioi 0, (rI d Q c).indicator (fun s => h s * (Ωc d * s ^ (d - 1))) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    by_cases hm : s ∈ rI d Q c
    · have hm' := (Scheme.mem_rI_iff hd hQ ha hb hs').mp hm
      rw [indicator_of_mem hm', indicator_of_mem hm, rad_mul_pow hd hQ hs'.le]
    · have hm' : Q * s ^ d ∉ Ioc c.a c.b := fun h' => hm ((Scheme.mem_rI_iff hd hQ ha hb hs').mpr h')
      rw [indicator_of_notMem hm', indicator_of_notMem hm, zero_mul]
  rw [e, setIntegral_indicator rI_meas, inter_eq_right.mpr (rI_sub hQ ha)]

theorem rI_wt_eq {d Q : ℝ} {k : ℕ} (hd : 0 < d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) (p : ℕ) (F : ℝ → ℝ) :
    ∫ s in rI d Q c, c.wt d Q k p s * F s * (Ωc d * s ^ (d - 1)) =
      ∫ x in c.a..c.b, ω₀ d Q * c.wt d Q k p (rad d Q (max c.a (min x c.b))) *
        F ((x / Q) ^ (1 / d)) := by
  refine (rI_cov hd hQ ha hab (fun s => c.wt d Q k p s * F s)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [min_eq_left hx.2, max_eq_right hx.1]
  unfold rad
  ring

theorem int_cell {d Q : ℝ} {k : ℕ} (hd : 1 ≤ d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) (p : ℕ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) :
    IntegrableOn (fun s => c.wt d Q k p s * F s * (Ωc d * s ^ (d - 1))) (rI d Q c) := by
  have hsub : Icc (rad d Q c.a) (rad d Q c.b) ⊆ Ici 0 := fun s hs =>
    (rad_nonneg d hQ ha).trans hs.1
  have h : ContinuousOn (fun s => c.wt d Q k p s * F s * (Ωc d * s ^ (d - 1)))
      (Icc (rad d Q c.a) (rad d Q c.b)) :=
    ((wt_continuous p).continuousOn.mul (hF.mono hsub)).mul
      (continuousOn_const.mul (Real.continuous_rpow_const (by linarith)).continuousOn)
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem gcell_init_b {D : Levels} {Ps : ℝ} (hPs : 2 ≤ Ps) (o : Idx D Ps)
    (ha : (gcell D Ps o.1).a = 0) : (gcell D Ps o.1).b = Ps := by
  rcases o with ⟨_ | ⟨m, i, j⟩, ho⟩
  · rfl
  · exfalso
    have hpos : (0 : ℝ) < Ps * 2 ^ m := mul_pos (by linarith) (pow_pos two_pos m)
    have h1 := D.left_ge (P := Ps * 2 ^ m) hpos i j
    have h2 : D.left (Ps * 2 ^ m) i j = 0 := ha
    linarith

end Selberg.RadialEuler
