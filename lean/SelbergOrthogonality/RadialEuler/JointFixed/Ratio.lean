module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.RadialEuler.Positivity
public import SelbergOrthogonality.RadialEuler.JointFixed.Ratio.Seed

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset Complex

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem ratio_of_fixed (U : Setup) (hd : 3 < U.d)
    (hb : max (1 / U.d) (1 / (2 * (U.d - 2))) < U.b) (hb' : U.b < 1 / 2) (hcW : 0 < U.cW)
    (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1)
    (hys : ∀ k j u g, Chosen U.k₀ k j u → U.ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hc : ∃ C : ℝ, ∀ k j g, U.k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv (U.d / 2) U.cW U.ϑ (U.ys k j g u) x‖ ≤
          C * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k))
    {K : ℝ → ℝ} (hK : ∀ σ₁, 0 ≤ K σ₁) :
    ∃ Q₀ : ℝ, ∀ ξ Q : ℝ, 0 < ξ → ξ ≤ 1 → Q₀ ≤ Q →
      ∀ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) (hinit : InitAdm U.gp.D (pstar Q))
        (hlev : LevelAdm U.gp.D (pstar Q)) (x : ℕ ⊕ ℤ → ℝ),
        let X := jData U ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x
        BlockSpec U.b (lvOf U.gp) K Q X →
        (∀ j, xd x j = U.dNew ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x j) →
        (∀ j, 0 ≤ xd x j) → (∀ j, xd x (-j) = xd x j) →
        Summable (fun j : ℤ => |xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) →
        (∀ s : ℂ, 0 < s.re → X.Λ s = cFac U.d Q s * X.g s) →
        (∀ s : ℂ, 0 < s.re → s.re < 1 →
          X.g s = sConst U.b Q * mMain Q (U.d / 2) U.cW U.ϑ s *
              (1 + zZero (U.d / 2) U.cW U.ϑ X.k₀ X.ys s + zPacket X.dd s) +
            eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s + xFac U.d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s)) →
        (∀ s : ℂ, X.Λ (1 - s) = X.Λ s) →
        (∀ s : ℂ, X.Λ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (X.Λ s)) →
        (∀ s : ℂ, U.b ≤ s.re → s.re ≤ 1 - U.b → X.Λ s ≠ 0) ∧
          ∀ t : ℝ, (X.Λ (1 / 2 + t * I)).im = 0 ∧ 0 < (X.Λ (1 / 2 + t * I)).re := by
  have hd0 : 0 < U.d := by linarith
  have hb1 : 1 / U.d < U.b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb0 : 0 < U.b := lt_trans (by positivity) hb1
  have hD1 : 1 < U.d / 2 := by linarith
  obtain ⟨Q₁, hQ₁1, hE⟩ := RatioAux.eFull_bound U.gp hd hb1 hb' hcW hϑ0 hϑ1 hK
  obtain ⟨A, -, hSM⟩ := RatioAux.sm_lower hd hb1 hb' hcW hϑ0 hϑ1
  obtain ⟨-, -, -, -, -, hZ0, -⟩ :=
    gTilde_props (by linarith : 3 / 2 < U.d / 2) hcW hϑ0 hϑ1 hys hc
  refine ⟨Q₁, ?_⟩
  intro ξ Q hξ hξ1 hQQ hQ h2 hinit hlev x X hBS hfix hdn hds hsum hΛ hdec hFE hconj
  have hsc : sConst U.b Q = (Q : ℂ) ^ (1 - U.b / 4 : ℂ) := RatioAux.sConst_eq hQ
  have hkey : ∀ (j : ℤ) (s : ℂ), s ∈ kBox U.b j →
      ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s /
          ((Q : ℂ) ^ (1 - U.b / 4 : ℂ) * mMain Q (U.d / 2) U.cW U.ϑ s)‖ ≤ (1 + xd x j) / 16 := by
    intro j s hs
    have h1 := hE Q hQQ X rfl hBS (U.blk ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x)
      (fun _ _ _ => rfl) j s hs
    have hcard := RatioAux.incl_card (D := U.gp.D) U.gp.η0_pos (by linarith [U.gp.u0_ge])
      (i0 Q) (tDy j)
    have hfj := hfix j
    unfold Setup.dNew at hfj
    have hle : ∀ a θ : ℝ, a ≤ θ + max 0 (a - θ) := fun a θ => by
      linarith [le_max_right 0 (a - θ)]
    have hs1 := Finset.sum_le_sum (s := incl U.gp.D U.gp.η0 (i0 Q) (tDy j)) fun il _ =>
      hle (excessU Q U.d U.cW U.ϑ U.b
        (U.blk ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x il.1 il.2) j)
        (thT (cOne U.gp.D U.gp.η0) (tDy j))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs1
    linarith
  have hratio : ∀ s : ℂ, U.b ≤ s.re → s.re ≤ 1 - U.b →
      X.Λ s = (Q : ℂ) ^ (1 - U.b / 4 : ℂ) * mainH (U.d / 2) U.cW U.ϑ s *
        (1 + zZero (U.d / 2) U.cW U.ϑ X.k₀ X.ys s + zPacket X.dd s +
          eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s /
            ((Q : ℂ) ^ (1 - U.b / 4 : ℂ) * mMain Q (U.d / 2) U.cW U.ϑ s) +
          eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s) /
            ((Q : ℂ) ^ (1 - U.b / 4 : ℂ) * mMain Q (U.d / 2) U.cW U.ϑ (1 - s))) := by
    intro s hs1 hs2
    have hs0 : 0 < s.re := by linarith
    have hs1' : s.re < 1 := by linarith
    have hr1 : U.b ≤ (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hr2 : (1 - s).re ≤ 1 - U.b := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hne1 := norm_pos_iff.mp (hSM Q hQ s hs1 hs2).1
    have hne2 := norm_pos_iff.mp (hSM Q hQ (1 - s) hr1 hr2).1
    have hM1 := right_ne_zero_of_mul hne1
    have hM2 := right_ne_zero_of_mul hne2
    have hS0 := left_ne_zero_of_mul hne1
    have hc1 := RatioAux.cFac_mul_mMain (cW := U.cW) (ϑ := U.ϑ) hd0 hQ hs0
    have hc2 := RatioAux.cFac_mul_mMain (cW := U.cW) (ϑ := U.ϑ) hd0 hQ (s := 1 - s)
      (by linarith)
    rw [mainH_one_sub] at hc2
    have hH := mainH_ne_zero (cW := U.cW) (ϑ := U.ϑ) hD1 hcW hϑ0 hϑ1 (s := s) (by linarith)
      (by linarith)
    have hcm : cFac U.d Q s * mMain Q (U.d / 2) U.cW U.ϑ s ≠ 0 := by rw [hc1]; exact hH
    have hcf : cFac U.d Q s ≠ 0 := left_ne_zero_of_mul hcm
    rw [hΛ s hs0, hdec s hs0 hs1', hsc, xFac]
    exact RatioAux.ratio_alg hc1 hc2 hM1 hM2 hS0 hcf
  have hpos : ∀ s : ℂ, U.b ≤ s.re → s.re ≤ 1 - U.b →
      0 < (1 + zZero (U.d / 2) U.cW U.ϑ X.k₀ X.ys s + zPacket X.dd s +
          eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s /
            ((Q : ℂ) ^ (1 - U.b / 4 : ℂ) * mMain Q (U.d / 2) U.cW U.ϑ s) +
          eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s) /
            ((Q : ℂ) ^ (1 - U.b / 4 : ℂ) * mMain Q (U.d / 2) U.cW U.ϑ (1 - s))).re := by
    intro s hs1 hs2
    have hj := abs_sub_round s.im
    have hsK : s ∈ kBox U.b (round s.im) := by
      show U.b ≤ s.re ∧ s.re ≤ 1 - U.b ∧ |s.im - ((round s.im : ℤ) : ℝ)| ≤ 1 / 2
      exact ⟨hs1, hs2, hj⟩
    have hsK' : 1 - s ∈ kBox U.b (-round s.im) := by
      show U.b ≤ (1 - s).re ∧ (1 - s).re ≤ 1 - U.b ∧
        |(1 - s).im - ((-round s.im : ℤ) : ℝ)| ≤ 1 / 2
      refine ⟨by rw [Complex.sub_re, Complex.one_re]; linarith,
        by rw [Complex.sub_re, Complex.one_re]; linarith, ?_⟩
      rw [show (1 - s).im - ((-round s.im : ℤ) : ℝ) = -(s.im - ((round s.im : ℤ) : ℝ)) by
        rw [Complex.sub_im, Complex.one_im, Int.cast_neg]; ring, abs_neg]
      exact hj
    have e₁ := hkey (round s.im) s hsK
    have e₂ := hkey (-round s.im) (1 - s) hsK'
    rw [hds] at e₂
    exact ratio_re_pos (hdn _) (hZ0 s (by linarith) (by linarith)).1
      (zPacket_re_ge (by linarith) hdn hsum hb0 hb' hsK) e₁ e₂
  refine ⟨fun s hs1 hs2 hz => ?_, fun t => ?_⟩
  · have h := hpos s hs1 hs2
    rw [hratio s hs1 hs2] at hz
    have hS0 : (Q : ℂ) ^ (1 - U.b / 4 : ℂ) ≠ 0 :=
      left_ne_zero_of_mul (norm_pos_iff.mp (hSM Q hQ s hs1 hs2).1)
    have hH := mainH_ne_zero (cW := U.cW) (ϑ := U.ϑ) hD1 hcW hϑ0 hϑ1 (s := s) (by linarith)
      (by linarith)
    rcases mul_eq_zero.mp hz with h' | h'
    · exact mul_ne_zero hS0 hH h'
    · rw [h', Complex.zero_re] at h
      exact lt_irrefl _ h
  · have hs1 : U.b ≤ (1 / 2 + t * I : ℂ).re := by simp; linarith
    have hs2 : (1 / 2 + t * I : ℂ).re ≤ 1 - U.b := by simp; linarith
    have him : (X.Λ (1 / 2 + t * I)).im = 0 := by
      have hcs : (starRingEnd ℂ) (1 / 2 + t * I) = 1 - (1 / 2 + t * I) := by
        apply Complex.ext <;> simp
        norm_num
      have h := hconj (1 / 2 + t * I)
      rw [hcs, hFE] at h
      have h' := congrArg Complex.im h
      rw [Complex.conj_im] at h'
      linarith
    refine ⟨him, ?_⟩
    rw [hratio _ hs1 hs2]
    obtain ⟨hHim, hHre⟩ := mainH_critical (cW := U.cW) (ϑ := U.ϑ) hD1 hcW hϑ0 hϑ1 t
    exact RatioAux.re_mul_pos (q := Q ^ (1 - U.b / 4)) (by rw [← hsc]; rfl)
      (Real.rpow_pos_of_pos hQ _) hHim hHre (hpos _ hs1 hs2)

end Selberg.RadialEuler
