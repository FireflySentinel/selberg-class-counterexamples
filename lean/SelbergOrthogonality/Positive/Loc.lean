module

public import SelbergDefinitions.Positive.Loc
public import SelbergOrthogonality.Positive.AFP

@[expose] public section

noncomputable section
open Real Set Filter

namespace Selberg.Positive

theorem lt_Lnat_iff {L : ℝ} (_hL : 0 ≤ L) (p : ℕ) : p < Lnat L ↔ (p : ℝ) < L := by
  unfold Lnat
  exact Nat.lt_ceil

theorem JJ_pos : (0:ℝ) < JJ := by unfold JJ; norm_num

theorem abs_cu_le {L : ℝ} (hL : 1 ≤ L) {u : ℕ → Fin JJ → ℝ} {ρ : ℕ → ℝ}
    (hu : InBall ρ u) {p : ℕ} (hp : L ≤ p) : |cu L u p| ≤ JJ * ρ (idx L p) := by
  unfold cu
  rw [ite_eq_left hp]
  obtain ⟨h1, h2⟩ := idx_spec hL hp
  have hv := vv_mem hL h1 h2.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r : Fin JJ, |u (idx L p) r * vv L (idx L p) p ^ (r : ℕ)|
      ≤ ∑ _r : Fin JJ, ρ (idx L p) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hv.1 _)]
        calc |u (idx L p) r| * vv L (idx L p) p ^ (r : ℕ) ≤ ρ (idx L p) * 1 :=
              mul_le_mul (hu _ r) (pow_le_one₀ hv.1 hv.2) (pow_nonneg hv.1 _)
                ((abs_nonneg _).trans (hu _ r))
          _ = ρ (idx L p) := mul_one _
    _ = JJ * ρ (idx L p) := by simp

theorem rhoB_le {C θ L : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hL : 2 ≤ L) {p : ℕ}
    (hp : L ≤ p) : JJ * rhoB C θ L (idx L p) ≤ (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3:ℝ))) := by
  obtain ⟨h1, h2⟩ := idx_spec (by linarith : (1:ℝ) ≤ L) hp
  set X := Xs L (idx L p)
  have hX2 : 2 ≤ X := hL.trans (L_le_Xs (by linarith) _)
  have hX0 : 0 < X := by linarith
  have hp2 : (p : ℝ) ≤ 2 * X := h2.le.trans (Xs_succ_le (by linarith) _)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlp : Real.log X ≤ Real.log p := Real.log_le_log hX0 h1
  have hlp2 : Real.log p ≤ 2 * Real.log X := by
    calc Real.log p ≤ Real.log (2 * X) := Real.log_le_log hp0 hp2
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
      _ ≤ 2 * Real.log X := by
        have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
        linarith
  have e1 : (p : ℝ) ^ (-θ) ≥ X ^ (-θ) / 2 := by
    have : (2 * X) ^ (-θ) ≤ (p : ℝ) ^ (-θ) := rpow_le_rpow_of_nonpos hp0 hp2 (by linarith)
    rw [mul_rpow (by norm_num) hX0.le] at this
    have h2θ : (1:ℝ) / 2 ≤ 2 ^ (-θ) := by
      rw [rpow_neg (by norm_num), one_div]
      gcongr
      calc (2:ℝ) ^ θ ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        _ = 2 := rpow_one 2
    have : X ^ (-θ) / 2 ≤ 2 ^ (-θ) * X ^ (-θ) := by
      have := rpow_nonneg hX0.le (-θ)
      nlinarith
    linarith
  have e2 : Real.log p ^ (-(3:ℝ)) ≥ Real.log X ^ (-(3:ℝ)) / 8 := by
    have h := rpow_le_rpow_of_nonpos (lt_of_lt_of_le hlX hlp) hlp2 (by norm_num : -(3:ℝ) ≤ 0)
    rw [mul_rpow (by norm_num) hlX.le] at h
    have h8 : (2:ℝ) ^ (-(3:ℝ)) = 1/8 := by
      rw [rpow_neg (by norm_num)]; norm_num
    rw [h8] at h
    linarith
  unfold rhoB
  have hJ := JJ_pos
  have hXθ : 0 ≤ X ^ (-θ) := rpow_nonneg hX0.le _
  have hl3 : 0 ≤ Real.log X ^ (-(3:ℝ)) := rpow_nonneg hlX.le _
  calc (JJ:ℝ) * (C * X ^ (-θ) * Real.log X ^ (-(3:ℝ)) / (16 * JJ))
      = C * ((X ^ (-θ) / 2) * (Real.log X ^ (-(3:ℝ)) / 8)) := by field_simp; ring
    _ ≤ C * ((p : ℝ) ^ (-θ) * Real.log p ^ (-(3:ℝ))) := by gcongr
    _ = _ := by ring

theorem locmaj_one' {C θ L : ℝ} (hL : 0 ≤ L) {p : ℕ} (hp : L ≤ p) :
    FixedPoint.locmaj C 0 θ (Lnat L) p 1 = (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3:ℝ))) := by
  refine FixedPoint.locmaj_one ?_
  rw [← not_lt, lt_Lnat_iff hL]
  exact not_lt.mpr hp

theorem locmaj_two' {C θ L : ℝ} (hL : 0 ≤ L) {p : ℕ} (hp1 : 1 ≤ p) (hp : L ≤ p) {k : ℕ}
    (hk : 2 ≤ k) : FixedPoint.locmaj C 0 θ (Lnat L) p k = C ^ k := by
  rw [FixedPoint.locmaj_eq_of_two_le hp1 (by rw [← not_lt, lt_Lnat_iff hL]; exact not_lt.mpr hp) hk]
  simp

theorem cu_sub (L : ℝ) (u u' : ℕ → Fin JJ → ℝ) (p : ℕ) : cu L u p - cu L u' p = cu L (u - u') p := by
  unfold cu
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.sub_apply]
    ring
  · simp

theorem Bfac_coeff_le {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW C θ L : ℝ}
    (H : LocH W rad CW C θ L) {u : ℕ → Fin JJ → ℝ} (hu : InBall (rhoB C θ L) u) (p k : ℕ)
    (hp : p.Prime) (hk : 1 ≤ k) :
    ‖PowerSeries.coeff k (Bfac W L u p)‖ ≤ FixedPoint.locmaj C 0 θ (Lnat L) p k := by
  have hC0 : 0 ≤ C := by linarith [H.c1]
  have hL0 : 0 ≤ L := by linarith [H.L2]
  unfold Bfac
  split_ifs with hpL
  · rw [PowerSeries.coeff_one, ite_eq_right (by omega), norm_zero]
    exact FixedPoint.locmaj_nonneg hC0
  · have hpL' : L ≤ p := not_lt.mp hpL
    have hcu : |cu L u p| ≤ FixedPoint.locmaj C 0 θ (Lnat L) p 1 := by
      rw [locmaj_one' hL0 hpL']
      exact (abs_cu_le (by linarith [H.L2]) hu hpL').trans
        (rhoB_le hC0 H.θ0 H.θ1 H.L2.le hpL')
    have hrad : |cu L u p| ≤ rad p := hcu.trans (by rw [locmaj_one' hL0 hpL']; exact H.rad p hpL')
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this
      rw [H.fam.c1 p _ hrad, Complex.norm_real, Real.norm_eq_abs]
      exact hcu
    · have h0 : |(0:ℝ)| ≤ rad p := by rw [abs_zero]; exact H.fam.rad0 p
      have := H.fam.lip p (cu L u p) 0 k hrad h0 hk2
      rw [H.fam.zero p k hk2, sub_zero, sub_zero] at this
      refine this.trans ?_
      rw [locmaj_two' hL0 hp.one_lt.le hpL' hk2]
      have hc1 : |cu L u p| ≤ 1 := hcu.trans (by rw [locmaj_one' hL0 hpL']; exact H.one p hpL')
      calc CW ^ k * |cu L u p| ≤ C ^ k * 1 := by
            gcongr
            · exact H.fam.cw
            · exact H.cw
        _ = C ^ k := mul_one _

theorem Bfac_coeff_sub_le {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW C θ L : ℝ}
    (H : LocH W rad CW C θ L) {u u' : ℕ → Fin JJ → ℝ} (hu : InBall (rhoB C θ L) u)
    (hu' : InBall (rhoB C θ L) u') {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i r, |u i r - u' i r| ≤ D * rhoB C θ L i) (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ‖PowerSeries.coeff k (Bfac W L u p) - PowerSeries.coeff k (Bfac W L u' p)‖ ≤
      D * FixedPoint.locmaj C 0 θ (Lnat L) p k := by
  have hC0 : 0 ≤ C := by linarith [H.c1]
  have hL0 : 0 ≤ L := by linarith [H.L2]
  unfold Bfac
  split_ifs with hpL
  · rw [sub_self, norm_zero]
    exact mul_nonneg hD (FixedPoint.locmaj_nonneg hC0)
  · have hpL' : L ≤ p := not_lt.mp hpL
    have hm1 := locmaj_one' (C := C) (θ := θ) hL0 hpL'
    have hb : JJ * rhoB C θ L (idx L p) ≤ FixedPoint.locmaj C 0 θ (Lnat L) p 1 := by
      rw [hm1]; exact rhoB_le hC0 H.θ0 H.θ1 H.L2.le hpL'
    have hcu : ∀ v : ℕ → Fin JJ → ℝ, InBall (rhoB C θ L) v → |cu L v p| ≤ rad p := by
      intro v hv
      refine (abs_cu_le (by linarith [H.L2]) hv hpL').trans (hb.trans ?_)
      rw [hm1]; exact H.rad p hpL'
    have hdu : InBall (fun i => D * rhoB C θ L i) (u - u') := fun i r => by
      simpa only [Pi.sub_apply] using hd i r
    have hdiff : |cu L u p - cu L u' p| ≤ D * FixedPoint.locmaj C 0 θ (Lnat L) p 1 := by
      rw [cu_sub]
      refine (abs_cu_le (by linarith [H.L2]) hdu hpL').trans ?_
      calc (JJ:ℝ) * (D * rhoB C θ L (idx L p)) = D * (JJ * rhoB C θ L (idx L p)) := by ring
        _ ≤ D * FixedPoint.locmaj C 0 θ (Lnat L) p 1 := mul_le_mul_of_nonneg_left hb hD
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this
      rw [H.fam.c1 p _ (hcu u hu), H.fam.c1 p _ (hcu u' hu'), ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact hdiff
    · refine (H.fam.lip p _ _ k (hcu u hu) (hcu u' hu') hk2).trans ?_
      rw [locmaj_two' hL0 hp.one_lt.le hpL' hk2]
      have h1 : FixedPoint.locmaj C 0 θ (Lnat L) p 1 ≤ 1 := by rw [hm1]; exact H.one p hpL'
      calc CW ^ k * |cu L u p - cu L u' p| ≤ C ^ k * (D * 1) := by
            gcongr
            · exact H.fam.cw
            · exact H.cw
            · exact hdiff.trans (mul_le_mul_of_nonneg_left h1 hD)
        _ = D * C ^ k := by ring

theorem mB_nonneg {C θ L : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ mB C θ L n := by
  unfold mB; split_ifs
  · exact le_rfl
  · exact FixedPoint.maj_nonneg (by linarith) n

theorem abs_Ru_le {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW C θ L : ℝ}
    (H : LocH W rad CW C θ L) {u : ℕ → Fin JJ → ℝ} (hu : InBall (rhoB C θ L) u) (n : ℕ) :
    |Ru W L u n| ≤ mB C θ L n := by
  have hC0 : 0 ≤ C := by linarith [H.c1]
  unfold Ru mB
  split_ifs with hn
  · simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simpa [Bu] using FixedPoint.maj_nonneg (by linarith : (0:ℝ) ≤ 2 * C) 0
    · refine (Complex.abs_re_le_norm _).trans ?_
      exact (FixedPoint.eulerCoeff_norm_le (Bfac_coeff_le H hu) hn0).trans
        (FixedPoint.maj_mono hC0 hn0)

theorem abs_Ru_sub_le {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW C θ L : ℝ}
    (H : LocH W rad CW C θ L) {u u' : ℕ → Fin JJ → ℝ} (hu : InBall (rhoB C θ L) u)
    (hu' : InBall (rhoB C θ L) u') {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i r, |u i r - u' i r| ≤ D * rhoB C θ L i) (n : ℕ) :
    |Ru W L u n - Ru W L u' n| ≤ D * mB C θ L n := by
  have hC0 : 0 ≤ C := by linarith [H.c1]
  unfold Ru mB
  split_ifs with hn
  · simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simpa [Bu] using mul_nonneg hD (FixedPoint.maj_nonneg (by linarith : (0:ℝ) ≤ 2 * C) 0)
    · rw [← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ?_
      exact FixedPoint.eulerCoeff_sub_norm_le hC0 hD (Bfac_coeff_le H hu) (Bfac_coeff_le H hu')
        (Bfac_coeff_sub_le H hu hu' hD hd) hn0

end Selberg.Positive
