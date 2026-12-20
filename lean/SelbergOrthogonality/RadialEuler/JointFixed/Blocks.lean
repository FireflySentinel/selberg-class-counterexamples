module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.Radial.Strip
public import SelbergOrthogonality.Radial.TransformFree
public import SelbergOrthogonality.Radial.Upper

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem comp_cmult_sq {c : ℕ → ℂ} {ε : ℝ} (hε : ε ≤ 1) (hc : ∀ p, p.Prime → ‖c p‖ ≤ ε)
    (n : ℕ) : |comp (cmult c) n| ≤ ε ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hc 2 Nat.prime_two)
  unfold comp
  split_ifs with h
  · obtain ⟨h2, hnp⟩ := h
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm2 : 2 ≤ m := by
      by_contra hlt
      interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm
        have : n.Prime := by rw [hm]; exact hp
        exact hnp this
    have hq := Nat.minFac_prime (show m ≠ 1 by omega)
    obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
    have e : cmult c n = c n.minFac * (c m.minFac * cmult c m') := by
      rw [← cmult_prime c hp, ← cmult_prime c hq, ← cmult_mul, ← hm', ← cmult_mul, ← hm]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [e, norm_mul, norm_mul, sq]
    refine mul_le_mul (hc _ hp) ?_ (by positivity) hε0
    calc ‖c m.minFac‖ * ‖cmult c m'‖ ≤ ε * 1 :=
          mul_le_mul (hc _ hq) (cmult_norm_le (fun p hp => (hc p hp).trans hε) m')
            (norm_nonneg _) hε0
      _ = ε := mul_one ε
  · rw [abs_zero]; positivity

theorem gL_bound (U : Setup) {ξ Q : ℝ} {ι : Type*} {σ : Scheme U.d Q U.gp.D.k ι}
    {x : ℕ ⊕ ℤ → ℝ} (hξ : 0 ≤ ξ) {B : ℝ} (hB : ∀ r, 0 ≤ r → |U.gt r| ≤ B)
    (hx : U.InputOK ξ Q x) (hs : U.SolOK ξ σ x) {t : ℝ} (ht : 0 ≤ t) :
    |U.gL ξ σ x t| ≤ sR U.b Q * (B + 2) := by
  have hsR : 0 ≤ sR U.b Q :=
    (mul_nonneg (rpow_nonneg (by norm_num) _) (abs_nonneg _)).trans (hs.2 0 le_rfl)
  have hf : |U.f ξ σ x t| ≤ sR U.b Q :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ ht)).trans (hs.2 t ht)
  have hh : |U.hp x t| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ ht)).trans (hx.2.2.2.2.2.2 t ht)
  have hG : U.G Q x t = sR U.b Q * (U.gt t + U.hp x t) := by
    unfold Setup.G gDen
    rw [ite_eq_left ht]
    rfl
  have hG' : |U.G Q x t| ≤ sR U.b Q * (B + 1) := by
    rw [hG, abs_mul, abs_of_nonneg hsR]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hB t ht) hh)) hsR
  show |-(U.f ξ σ x t + U.G Q x t)| ≤ _
  rw [abs_neg]
  calc |U.f ξ σ x t + U.G Q x t| ≤ |U.f ξ σ x t| + |U.G Q x t| := abs_add_le _ _
    _ ≤ sR U.b Q + sR U.b Q * (B + 1) := add_le_add hf hG'
    _ = sR U.b Q * (B + 2) := by ring

theorem gL_meas (U : Setup) {ξ Q : ℝ} {ι : Type*} {σ : Scheme U.d Q U.gp.D.k ι}
    {x : ℕ ⊕ ℤ → ℝ} (hgc : ContinuousOn U.gt (Ici 0)) (hx : U.InputOK ξ Q x)
    (hs : U.SolOK ξ σ x) : Measurable (U.gL ξ σ x) := by
  classical
  have hG : U.G Q x =
      (Ici 0).piecewise (fun r => sR U.b Q * (U.gt r + U.hp x r)) (fun _ => 0) := by
    funext r
    unfold Setup.G gDen
    by_cases hr : 0 ≤ r
    · rw [ite_eq_left hr, Set.piecewise_eq_of_mem _ _ _ (Set.mem_Ici.mpr hr)]
      rfl
    · rw [ite_eq_right hr, Set.piecewise_eq_of_notMem _ _ _ (fun h => hr (Set.mem_Ici.mp h))]
  have hGm : Measurable (U.G Q x) := by
    rw [hG]
    exact ContinuousOn.measurable_piecewise (continuousOn_const.mul (hgc.add hx.2.2.2.2.2.1))
      continuousOn_const measurableSet_Ici
  show Measurable fun s => -(U.f ξ σ x s + U.G Q x s)
  exact (hs.1.measurable.add hGm).neg

theorem blocks (U : Setup) (hd : 3 < U.d) (hb : max (1 / U.d) (1 / (2 * (U.d - 2))) < U.b)
    (hb' : U.b < 1 / 2) (hcW : 0 < U.cW) (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1) {B : ℝ}
    (hgc : ContinuousOn U.gt (Ici 0)) (hB : ∀ r, 0 ≤ r → |U.gt r| ≤ B) :
    ∃ K : ℝ → ℝ, (∀ σ₁, 0 ≤ K σ₁) ∧ ∃ Q₀ : ℝ, ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ Q : ℝ, Q₀ ≤ Q →
      ∀ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) (hinit : InitAdm U.gp.D (pstar Q))
        (hlev : LevelAdm U.gp.D (pstar Q)) (x : ℕ ⊕ ℤ → ℝ), U.InputOK ξ Q x →
        U.SolOK ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x →
        BlockSpec U.b (lvOf U.gp) K Q (jData U ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x) := by
  have hd0 : 0 < U.d := by linarith
  have hd1 : 1 ≤ U.d := by linarith
  have hd2 : 2 ≤ U.d := by linarith
  have hb1 : 1 / U.d < U.b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb0 : 0 < U.b := lt_trans (by positivity) hb1
  have hk : 0 < U.gp.D.k := by have := U.gp.D.two_le; omega
  have hu : 1 / U.d ≤ U.gp.D.u 0 := U.gp.u0_inv.le
  have hku : 1 ≤ U.gp.D.u 0 * U.gp.D.k := by
    have h := U.gp.k_eta
    have hu0 : 0 < U.gp.D.u 0 := lt_of_lt_of_le (by norm_num) U.gp.u0_ge
    have hη := U.gp.η0_pos
    have h1 : (1 + U.gp.η0) / U.gp.D.u 0 < U.gp.D.k * U.gp.η0 := by linarith
    rw [div_lt_iff₀ hu0] at h1
    nlinarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  obtain ⟨P₁, Kρ, hP₁, hKρ, hgrid⟩ := grid_lemma_free U.gp
  obtain ⟨Kw, P₂, hKw0, hP₂, hW⟩ := wsum_uniform U.gp.D (d := U.d) hd1
  have hΓ : 0 < Real.Gamma (1 + U.d / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hω : 0 ≤ π ^ (U.d / 2) / Real.Gamma (1 + U.d / 2) := by positivity
  set Cg : ℝ := max 1 (π ^ (U.d / 2) / Real.Gamma (1 + U.d / 2) * (B + 2)) with hCg
  have hCg1 : 1 ≤ Cg := le_max_left _ _
  have hCg2 : π ^ (U.d / 2) / Real.Gamma (1 + U.d / 2) * (B + 2) ≤ Cg := le_max_right _ _
  have hCb := Cb_nonneg hk hd0 (D := U.gp.D)
  set C₂ : ℝ := 3 * (1 + Kw) * (U.d + U.gp.D.k) ^ U.gp.D.k * Kρ * Cg with hC₂
  set C₁ : ℝ := 2 * (1 + 2 * Kw) * Cg with hC₁
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hCbCg : 0 ≤ Cb U.gp.D U.d * Cg := mul_nonneg hCb (by linarith)
  set A : ℝ := Cb U.gp.D U.d * Cg + Cg + 2 * Kρ + C₂ + C₁ with hA
  have hA0 : 0 ≤ A := by linarith
  have hAa : Cb U.gp.D U.d * Cg ≤ A := by linarith
  have hAg : Cg ≤ A := by linarith
  have hAρ : 2 * Kρ ≤ A := by linarith
  have hAρ' : Kρ ≤ A := by linarith
  have hA2 : C₂ ≤ A := by linarith
  have hA1 : C₁ ≤ A := by linarith
  obtain ⟨K, hK0, hKA, hKσ⟩ : ∃ K : ℝ → ℝ, (∀ σ₁, 0 ≤ K σ₁) ∧ K 0 = A ∧
      ∀ σ₁, 0 < σ₁ → A ≤ K σ₁ ∧ A / σ₁ ≤ K σ₁ := by
    refine ⟨fun σ₁ => A * (1 + |σ₁|⁻¹), fun σ₁ => mul_nonneg hA0 (by positivity), by simp,
      fun σ₁ hσ => ⟨?_, ?_⟩⟩
    · have : 0 ≤ |σ₁|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
      exact le_mul_of_one_le_right hA0 (by linarith)
    · show A / σ₁ ≤ A * (1 + |σ₁|⁻¹)
      rw [abs_of_pos hσ, div_eq_mul_inv]
      have : 0 ≤ σ₁⁻¹ := inv_nonneg.mpr hσ.le
      exact mul_le_mul_of_nonneg_left (by linarith) hA0
  set Pm : ℝ := max 4 (max P₁ P₂) with hPm
  have hPm0 : 0 ≤ 2 * Pm := by have := le_max_left 4 (max P₁ P₂); linarith
  refine ⟨K, hK0, max 1 ((2 * Pm) ^ (5 / 4 : ℝ)), ?_⟩
  intro ξ hξ hξ1 Q hQ hQ0 h2 hinit hlev x hx hs
  unfold BlockSpec
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQPm : 2 * Pm ≤ Q ^ (4 / 5 : ℝ) := by
    have h := (le_max_right _ _).trans hQ
    calc 2 * Pm = ((2 * Pm) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by
          rw [← rpow_mul hPm0]; norm_num
      _ ≤ Q ^ (4 / 5 : ℝ) := rpow_le_rpow (rpow_nonneg hPm0 _) h (by norm_num)
  have hPs' : Pm ≤ (2 : ℝ) ^ (i0 Q) := by
    have := (pstar_bounds hQ1).1
    have e : pstar Q = (2 : ℝ) ^ (i0 Q) := rfl
    rw [e] at this
    linarith
  have hP1 : P₁ ≤ (2 : ℝ) ^ (i0 Q) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hPs'
  have hP2 : P₂ ≤ (2 : ℝ) ^ (i0 Q) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hPs'
  have hPs : (2 : ℝ) ≤ (2 : ℝ) ^ (i0 Q) := h2
  have hin : InitAdm U.gp.D ((2 : ℝ) ^ (i0 Q)) := hinit
  have hle : LevelAdm U.gp.D ((2 : ℝ) ^ (i0 Q)) := hlev
  have hLB : LenBound U.gp.D ((2 : ℝ) ^ (i0 Q)) (fun i => min 1 (U.gp.c1 * U.gp.D.u i)) Kρ :=
    (hgrid _ hP1).2.2
  have hKw : ∀ o : Idx U.gp.D ((2 : ℝ) ^ (i0 Q)),
      ∀ t ∈ Icc (rad U.d Q (gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).a)
        (rad U.d Q (gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).b),
      ∑ p ∈ (gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).S,
        |(gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).wt U.d Q U.gp.D.k p t| ≤ Kw :=
    fun o t ht => hW hQ0 hP2 hin hle o t ht
  set σ := jS U.gp (by linarith) hQ0 h2 hinit hlev with hσ
  have hgm : Measurable (U.gL ξ σ x) := gL_meas U hgc hx hs
  have hgB : ∀ y, 0 < y → |U.gL ξ σ x (rad U.d Q y)| ≤ sR U.b Q * (B + 2) := fun y hy =>
    gL_bound U hξ.le hB hx hs (rpow_nonneg (div_nonneg hy.le hQ0.le) _)
  set Qb : ℝ := Q ^ (-(U.b / 4)) with hQb
  have hQb0 : 0 ≤ Qb := rpow_nonneg hQ0.le _
  have hsR : sR U.b Q = Q * Qb := by
    rw [hQb, sR, show 1 - U.b / 4 = 1 + -(U.b / 4) by ring, rpow_add hQ0, rpow_one]
  have hBM : ω₀ U.d Q * (sR U.b Q * (B + 2)) ≤ Cg * Qb := by
    have e : ω₀ U.d Q * (sR U.b Q * (B + 2)) =
        π ^ (U.d / 2) / Real.Gamma (1 + U.d / 2) * (B + 2) * Qb := by
      rw [hsR, ω₀]
      have hQ' : Q ≠ 0 := hQ0.ne'
      have hΓ' : Real.Gamma (1 + U.d / 2) ≠ 0 := hΓ.ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hCg2 hQb0
  have he : ∀ n, |cMeas (xb x) n| ≤ Cg * Qb := by
    intro n
    have hε : Q ^ (-(U.b / 8)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
    have hc : ∀ p, p.Prime → ‖((xb x p : ℝ) : ℂ)‖ ≤ Q ^ (-(U.b / 8)) := by
      intro p hp
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (hx.2.1 p).trans ?_
      unfold bndP
      refine mul_le_of_le_one_right (rpow_nonneg hQ0.le _) (Real.exp_le_one_iff.mpr ?_)
      have : 0 ≤ aDecay U.cW U.ϑ (Real.log p) := mul_nonneg hcW.le (Real.rpow_nonneg
        (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) _)
      linarith
    have h := comp_cmult_sq hε hc n
    have e : (Q ^ (-(U.b / 8))) ^ 2 = Qb := by
      rw [hQb, ← rpow_natCast, ← rpow_mul hQ0.le]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact h.trans (le_mul_of_one_le_left hQb0 hCg1)
  obtain ⟨-, -, -, ⟨ha0, hv0, hv0m⟩, hsupp, hbd, hef, het⟩ :=
    strip_out (i₀ := i0 Q) hd2 hQ1 hk hPs hin hle hu hku hLB hKw hgm hgB hBM he
  have h2i : ∀ i : ℕ, (0 : ℝ) ≤ (2 : ℝ) ^ i := fun i => by positivity
  refine ⟨⟨fun n => ?_, fun y => ?_, hv0m⟩, fun i l hi => ⟨?_, ?_⟩, fun i l hi => ⟨fun n => ?_,
    fun y => ?_, (hbd i l hi).2.2⟩, fun σ₁ hσ₁ s hs0 hs1 => ?_,
    fun σ₁ hσ₁ i l hi s hs0 hs1 => ?_⟩
  · rw [hKA]
    refine (ha0 n).trans ?_
    have hL : 0 ≤ Real.log ((2 : ℝ) ^ (i0 Q)) := Real.log_nonneg (by linarith)
    calc Cb U.gp.D U.d * (Cg * Qb) * Real.log ((2 : ℝ) ^ (i0 Q))
        = Cb U.gp.D U.d * Cg * Qb * Real.log ((2 : ℝ) ^ (i0 Q)) := by ring
      _ ≤ A * Qb * Real.log ((2 : ℝ) ^ (i0 Q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAa hQb0) hL
  · rw [hKA]
    exact (hv0 y).trans (mul_le_mul_of_nonneg_right hAg hQb0)
  · rw [hKA]
    exact (hsupp i l hi).1.trans (mul_le_mul_of_nonneg_right hAρ (rpow_nonneg (h2i i) _))
  · rw [hKA]
    exact (hsupp i l hi).2.trans (mul_le_mul_of_nonneg_right hAρ' (rpow_nonneg (h2i i) _))
  · rw [hKA]
    refine ((hbd i l hi).1 n).trans ?_
    have hL : 0 ≤ Real.log (2 * 2 ^ i) :=
      Real.log_nonneg (by have := one_le_pow₀ (M₀ := ℝ) (n := i) one_le_two; linarith)
    calc Cb U.gp.D U.d * (Cg * Qb) * Real.log (2 * 2 ^ i)
        = Cb U.gp.D U.d * Cg * Qb * Real.log (2 * 2 ^ i) := by ring
      _ ≤ A * Qb * Real.log (2 * 2 ^ i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAa hQb0) hL
  · rw [hKA]
    exact ((hbd i l hi).2.1 y).trans (mul_le_mul_of_nonneg_right hAg hQb0)
  · refine (hef σ₁ hσ₁ s hs0 hs1).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (h2i _) _))
    calc 2 * (1 + 2 * Kw) * (Cg * Qb) / σ₁ = C₁ * Qb / σ₁ := by rw [hC₁]; ring
      _ ≤ A * Qb / σ₁ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hQb0) hσ₁.le
      _ = A / σ₁ * Qb := by ring
      _ ≤ K σ₁ * Qb := mul_le_mul_of_nonneg_right (hKσ σ₁ hσ₁).2 hQb0
  · refine (het σ₁ hσ₁ i l hi s hs0 hs1).trans ?_
    have hX : 0 ≤ ((2 : ℝ) ^ i) ^ (min 1 (U.gp.c1 * U.gp.D.u l) - s.re) := rpow_nonneg (h2i i) _
    have hMn : 0 ≤ min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-U.gp.D.u l)) ^ U.gp.D.k) :=
      le_min zero_le_one (by positivity)
    calc 3 * (1 + Kw) * (U.d + U.gp.D.k) ^ U.gp.D.k * Kρ * (Cg * Qb) *
          ((2 : ℝ) ^ i) ^ (min 1 (U.gp.c1 * U.gp.D.u l) - s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-U.gp.D.u l)) ^ U.gp.D.k)
        = C₂ * Qb * ((2 : ℝ) ^ i) ^ (min 1 (U.gp.c1 * U.gp.D.u l) - s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-U.gp.D.u l)) ^ U.gp.D.k) := by
          rw [hC₂]; ring
      _ ≤ K σ₁ * Qb * ((2 : ℝ) ^ i) ^ (min 1 (U.gp.c1 * U.gp.D.u l) - s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-U.gp.D.u l)) ^ U.gp.D.k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hA2.trans (hKσ σ₁ hσ₁).1) hQb0) hX) hMn

end Selberg.RadialEuler
