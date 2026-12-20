module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.Radial.TransformFree
public import SelbergOrthogonality.RadialEuler.JointFixed.Inner.Solve

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem inner (U : Setup) (hd : 3 < U.d) (hb : max (1 / U.d) (1 / (2 * (U.d - 2))) < U.b)
    (hb' : U.b < 1 / 2) (hcW : 0 < U.cW) (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1) {B : ℝ}
    (hgc : ContinuousOn U.gt (Ici 0)) (hB : ∀ r, 0 ≤ r → |U.gt r| ≤ B)
    (hBw : ∀ r, 2 ≤ r → |U.gt r| ≤ B * wDecay U.cW U.ϑ (r ^ (2 * (U.d / 2))) / (1 + Real.log r)) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q →
      ∃ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) (hinit : InitAdm U.gp.D (pstar Q))
        (hlev : LevelAdm U.gp.D (pstar Q)),
        InnerOK U ξ (jS U.gp (by linarith) hQ h2 hinit hlev) := by
  have hd0 : 0 < U.d := by linarith
  have hb0 : 0 < U.b :=
    lt_of_lt_of_le (div_pos one_pos hd0) ((le_max_left _ _).trans hb.le)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  obtain ⟨-, -, ξT, hξT, HT⟩ := transform_free hd U.gp
  obtain ⟨Cj, -, hjk⟩ := jker_weight (d := U.d) (by linarith)
  refine ⟨min ξT 1, lt_min hξT one_pos, fun ξ hξ hξ0 => ?_⟩
  have hξT' : ξ ≤ ξT := hξ0.trans (min_le_left _ _)
  have hξ1 : ξ ≤ 1 := hξ0.trans (min_le_right _ _)
  obtain ⟨A, Q₁, hA⟩ := HT ξ ξ hξ.le hξT' hξ.le hξT'
  obtain ⟨Cp, -, hDr⟩ := dr_bound U hd hcW hϑ0 hϑ1 hξ (ε := U.b / 16) (by positivity)
  have hξd : ξ / U.d < 1 - U.b / 4 := by
    have : ξ / U.d < 1 / 3 := by
      rw [div_lt_iff₀ hd0]
      linarith
    linarith
  set κ : ℝ := π ^ (U.d / 2) / Gamma (1 + U.d / 2) with hκ
  have hev : ∀ᶠ Q : ℝ in atTop, Q₁ ≤ Q ∧ 1 ≤ Q ∧ 4 < pstar Q ∧
      max A 0 * Q ^ (-(1 / 10 : ℝ)) ≤ 1 / 2 ∧
      2 * (Cj * Q ^ (ξ / U.d) + max A 0 * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * (B + 1)) +
        Q ^ (1 - 1 / 10 : ℝ) * (Q ^ (-(U.b / 8))) ^ 2)) ≤ sR U.b Q ∧
      Cp * (ω₀ U.d Q * (sR U.b Q + sR U.b Q + sR U.b Q * B) * Q ^ (U.b / 16) +
        (Q ^ (-(U.b / 8))) ^ 2) ≤ Q ^ (-(U.b / 8)) := by
    filter_upwards [eventually_ge_atTop Q₁, eventually_gt_atTop 0, eventually_ge_atTop 1,
      ev_pstar 5,
      ev_le (show -(1 / 10 : ℝ) < 0 by norm_num) (max A 0) (1 / 2) (by norm_num),
      ev_le hξd (2 * Cj) (1 / 3) (by norm_num),
      ev_le (show -(1 / 10 : ℝ) < 0 by norm_num) (2 * max A 0 * (B + 1)) (1 / 3) (by norm_num),
      ev_le (show (1 - 1 / 10 : ℝ) + -(U.b / 4) < 1 - U.b / 4 by linarith) (2 * max A 0) (1 / 3)
        (by norm_num),
      ev_le (show -1 + (1 - U.b / 4) + U.b / 16 < -(U.b / 8) by linarith) (Cp * κ * (2 + B))
        (1 / 2) (by norm_num),
      ev_le (show -(U.b / 4) < -(U.b / 8) by linarith) Cp (1 / 2) (by norm_num)]
      with Q hQ₁ hQ0 hQ1 hP h1 h2 h3 h4 h5 h6
    rw [rpow_zero, mul_one] at h1 h3
    have hS : 0 ≤ sR U.b Q := rpow_nonneg hQ0.le _
    have hSdef : sR U.b Q = Q ^ (1 - U.b / 4) := rfl
    have e1 : (Q ^ (-(U.b / 8))) ^ 2 = Q ^ (-(U.b / 4)) := by
      rw [← rpow_natCast, ← rpow_mul hQ0.le]
      congr 1
      push_cast
      ring
    have e2 : Q ^ (1 - 1 / 10 : ℝ) * Q ^ (-(U.b / 4)) = Q ^ ((1 - 1 / 10 : ℝ) + -(U.b / 4)) :=
      (rpow_add hQ0 _ _).symm
    have e3 : Q ^ (-1 + (1 - U.b / 4) + U.b / 16) =
        Q ^ (-1 : ℝ) * Q ^ (1 - U.b / 4) * Q ^ (U.b / 16) := by
      rw [rpow_add hQ0, rpow_add hQ0]
    have eω : ω₀ U.d Q = κ * Q ^ (-1 : ℝ) := by
      unfold ω₀
      rw [hκ, rpow_neg_one]
      ring
    refine ⟨hQ₁, hQ1, by linarith [hP.1], h1, ?_, ?_⟩
    · have h3' := mul_le_mul_of_nonneg_right h3 hS
      rw [e1, e2]
      rw [← hSdef] at h2 h4
      nlinarith
    · rw [e3] at h5
      calc Cp * (ω₀ U.d Q * (sR U.b Q + sR U.b Q + sR U.b Q * B) * Q ^ (U.b / 16) +
            (Q ^ (-(U.b / 8))) ^ 2)
          = Cp * κ * (2 + B) * (Q ^ (-1 : ℝ) * Q ^ (1 - U.b / 4) * Q ^ (U.b / 16)) +
            Cp * Q ^ (-(U.b / 4)) := by
            rw [eω, e1, hSdef]
            ring
        _ ≤ 1 / 2 * Q ^ (-(U.b / 8)) + 1 / 2 * Q ^ (-(U.b / 8)) := add_le_add h5 h6
        _ = Q ^ (-(U.b / 8)) := by ring
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 (hev.and hDr)
  refine ⟨Q₀, fun Q hQ => ?_⟩
  obtain ⟨⟨hQ₁, hQ1, hP4, hc, hsize, hprime⟩, hDrQ⟩ := hQ₀ Q hQ
  obtain ⟨hQ0, h2, hinit, hlev, hTQ⟩ := hA Q hQ₁
  have hTB : TB (jS U.gp (by linarith) hQ0 h2 hinit hlev) ξ (max A 0) := by
    intro g e G E hG hE hg hgb heb he0
    obtain ⟨N, hN, hbd⟩ := hTQ hG hE hg hgb heb he0
    refine ⟨N, hN, fun t => (hbd t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
    exact add_nonneg (mul_nonneg (rpow_nonneg hQ0.le _) hG) (mul_nonneg (rpow_nonneg hQ0.le _) hE)
  have hrad1 : rad U.d Q 1 ≤ 1 := by
    unfold rad
    exact rpow_le_one (div_nonneg zero_le_one hQ0.le) ((div_le_one hQ0).2 hQ1)
      (div_nonneg zero_le_one hd0.le)
  have hJ : ∀ t, 0 ≤ t → (1 + t) ^ ξ * |jker U.d (rad U.d Q 1 * t)| ≤ Cj * Q ^ (ξ / U.d) :=
    fun t ht => (hjk ξ hξ.le hξ1 (rad U.d Q 1) (rad_pos _ hQ0 one_pos) hrad1 t ht).trans_eq
      (by rw [rad_one_rpow hQ0])
  exact ⟨hQ0, h2, hinit, hlev, inner_at U hd hcW hb0 _ hξ hQ0 hQ1 hP4 (le_max_right _ _) hTB hc
    hgc hB hBw hJ hsize (hDrQ hQ0 h2 hinit hlev) hprime⟩

end Selberg.RadialEuler
