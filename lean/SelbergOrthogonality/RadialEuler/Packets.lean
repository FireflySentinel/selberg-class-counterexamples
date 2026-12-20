module

public import SelbergDefinitions.RadialEuler.Packets
public import SelbergOrthogonality.RadialEuler.Densities
public import SelbergOrthogonality.RadialEuler.Packets.Series

@[expose] public section

noncomputable section

open Complex

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

def hPacket (D cW ϑ : ℝ) (d : ℤ → ℝ) (r : ℝ) : ℝ := (1 / 2) * ∑' j : ℤ, d j * hDens D cW ϑ j r

def packetWeight (ξ : ℝ) (d : ℤ → ℝ) : ℝ := ∑' j : ℤ, |d j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)

theorem packets (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C : ℝ, ∀ d : ℤ → ℝ, (∀ j, d (-j) = d j) →
      Summable (fun j : ℤ => |d j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) →
      ContinuousOn (hPacket D cW ϑ d) (Set.Ici 0) ∧
      (∀ r : ℝ, 0 ≤ r → (1 + r) ^ ξ * |hPacket D cW ϑ d r| ≤ C * packetWeight ξ d) ∧
      SymmetricDens D (hPacket D cW ϑ d) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        MeasureTheory.IntegrableOn
            (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (hPacket D cW ϑ d) t)
            (Set.Ioi 0) ∧
          mellinTheta D (thetaDens D (hPacket D cW ϑ d)) s = mainH D cW ϑ s * zPacket d s) ∧
      DifferentiableOn ℂ (zPacket d) {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} := by
  obtain ⟨C₀, hC₀⟩ := hDens_weighted hD hcW hϑ0 hϑ1 hξ0 hξ1
  have hD0 : 0 < D := by linarith
  have he : -1 ≤ -(1 / 2 : ℝ) + ξ / 2 := by linarith
  refine ⟨C₀ / 2, fun d hsym hsum => ?_⟩
  set v : ℤ → ℝ → ℝ := fun j r => 1 / 2 * d j * hDens D cW ϑ j r with hv
  set b : ℤ → ℝ := fun j => C₀ / 2 * (|d j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) with hb
  have hvb : ∀ j r, 0 ≤ r → (1 + r) ^ ξ * |v j r| ≤ b j := by
    intro j r hr
    have h := hC₀ j r hr
    simp only [hv, hb]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 + r) ^ ξ * (1 / 2 * |d j| * |hDens D cW ϑ j r|)
        = 1 / 2 * |d j| * ((1 + r) ^ ξ * |hDens D cW ϑ j r|) := by ring
      _ ≤ 1 / 2 * |d j| * (C₀ * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = C₀ / 2 * (|d j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) := by ring
  have hvb' : ∀ j r, 0 ≤ r → |v j r| ≤ b j := fun j r hr =>
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by linarith) hξ0.le))
      (hvb j r hr)
  have hbs : Summable b := hsum.mul_left (C₀ / 2)
  have hvc : ∀ j, ContinuousOn (v j) (Set.Ici 0) := fun j =>
    continuousOn_const.mul (hDens_continuousOn hD hcW hϑ0 hϑ1 j)
  have hΘeq : ∀ j, thetaDens D (v j) = fun t => 1 / 2 * d j * thetaDens D (hDens D cW ϑ j) t := by
    intro j
    funext t
    simp only [hv]
    exact pk_thetaDens_const_mul _ _ _
  have hvs : ∀ j, SymmetricDens D (v j) := by
    intro j t ht
    rw [hΘeq j]
    simp only
    rw [hDens_symmetric hD hcW hϑ0 hϑ1 j t ht]
    ring
  have hPeq : hPacket D cW ϑ d = fun r => ∑' j, v j r := by
    funext r
    simp only [hPacket, hv]
    rw [← tsum_mul_left]
    congr 1
    funext j
    ring
  rw [hPeq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_tsum hvc hbs fun j r hr => by
      rw [Real.norm_eq_abs]
      exact hvb' j r hr
  · intro r hr
    show (1 + r) ^ ξ * |∑' j, v j r| ≤ C₀ / 2 * packetWeight ξ d
    have hpos : 0 < (1 + r) ^ ξ := Real.rpow_pos_of_pos (by linarith) _
    have hsv : Summable fun j => v j r := Summable.of_norm_bounded hbs fun j => by
      rw [Real.norm_eq_abs]
      exact hvb' j r hr
    have h1 : HasSum (fun j => (1 + r) ^ ξ * v j r) ((1 + r) ^ ξ * ∑' j, v j r) :=
      hsv.hasSum.mul_left _
    have h2 : HasSum b (C₀ / 2 * packetWeight ξ d) := hsum.hasSum.mul_left (C₀ / 2)
    have h3 := h1.norm_le_of_bounded h2 fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact hvb j r hr
    rwa [Real.norm_eq_abs, abs_mul, abs_of_pos hpos] at h3
  · exact pk_symmetricDens_tsum hD0 hvc hvb' hbs hvs
  · intro s h0 h1
    have hΘb : ∀ j t, 0 < t → |thetaDens D (v j) t| ≤ b j * min 1 (t ^ (-D)) :=
      fun j t ht => pk_thetaDens_min_bound hD0 (hvc j) (hvb' j) (hvs j) ht
    have hΘs : ∀ t, 0 < t →
        HasSum (fun j => thetaDens D (v j) t) (thetaDens D (fun r => ∑' j, v j r) t) :=
      fun t ht => pk_thetaDens_hasSum hD0 hvc hvb' hbs ht
    have hint : ∀ j, MeasureTheory.IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * (thetaDens D (v j) t : ℂ)) (Set.Ioi 0) := by
      intro j
      have h := (hDens_mellin hD hcW hϑ0 hϑ1 j h0 h1).1.const_mul ((1 / 2 * d j : ℝ) : ℂ)
      refine MeasureTheory.IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
      simp only [hΘeq j]
      push_cast
      ring
    obtain ⟨hI, hS⟩ := pk_mellin_hasSum (Θ := fun j => thetaDens D (v j)) hD0 hbs hΘb hΘs h0 h1
      hint
    refine ⟨hI, ?_⟩
    have hm : ∀ j, mellinTheta D (thetaDens D (v j)) s = mainH D cW ϑ s *
        ((1 / 2 : ℂ) * ((d j : ℂ) * pY j s + (d j : ℂ) * pY (-(j : ℝ)) s)) := by
      intro j
      rw [hΘeq j, pk_mellinTheta_const_mul, (hDens_mellin hD hcW hϑ0 hϑ1 j h0 h1).2]
      push_cast
      ring
    have hZ := (pk_summable_pY he hsum (by linarith : -2 / 5 ≤ s.re)
      (by linarith : s.re ≤ 7 / 5)).hasSum
    have hZ' : HasSum (fun j : ℤ => (d j : ℂ) * pY (-(j : ℝ)) s)
        (∑' j : ℤ, (d j : ℂ) * pY j s) := by
      have h := (Equiv.neg ℤ).hasSum_iff.mpr hZ
      convert h using 1
      funext j
      simp [hsym j]
    have hT : HasSum (fun j => mellinTheta D (thetaDens D (v j)) s)
        (mainH D cW ϑ s * zPacket d s) := by
      have h := ((hZ.add hZ').mul_left (1 / 2 : ℂ)).mul_left (mainH D cW ϑ s)
      have e1 : mainH D cW ϑ s * zPacket d s = mainH D cW ϑ s * ((1 / 2 : ℂ) *
          ((∑' j : ℤ, (d j : ℂ) * pY j s) + ∑' j : ℤ, (d j : ℂ) * pY j s)) := by
        unfold zPacket
        ring
      rw [e1]
      convert h using 1
      funext j
      exact hm j
    exact hS.unique hT
  · exact pk_differentiableOn_tsum_pY he hsum

theorem hPacket_sub (D cW ϑ : ℝ) {d d' : ℤ → ℝ} {ξ : ℝ}
    (hd : Summable (fun j : ℤ => |d j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)))
    (hd' : Summable (fun j : ℤ => |d' j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)))
    (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    hPacket D cW ϑ d r - hPacket D cW ϑ d' r = hPacket D cW ϑ (d - d') r := by
  obtain ⟨C₀, hC₀⟩ := hDens_weighted hD hcW hϑ0 hϑ1 hξ0 hξ1
  have hb : ∀ j : ℤ, |hDens D cW ϑ j r| ≤ C₀ * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) :=
    fun j => le_trans (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow (by linarith) hξ0.le)) (hC₀ j r hr)
  have hs : ∀ f : ℤ → ℝ,
      Summable (fun j : ℤ => |f j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) →
        Summable fun j : ℤ => f j * hDens D cW ϑ j r := by
    intro f hf
    refine Summable.of_norm_bounded (hf.mul_left C₀) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |f j| * |hDens D cW ϑ j r|
        ≤ |f j| * (C₀ * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) :=
          mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
      _ = C₀ * (|f j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) := by ring
  simp only [hPacket, Pi.sub_apply, sub_mul]
  rw [(hs d hd).tsum_sub (hs d' hd')]
  ring

end Selberg.RadialEuler
