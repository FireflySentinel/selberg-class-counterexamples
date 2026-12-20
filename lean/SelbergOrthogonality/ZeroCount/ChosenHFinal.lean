module

public import SelbergOrthogonality.ZeroCount.ChosenHMain

@[expose] public section

noncomputable section

open Complex Finset Filter Topology
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

def mQ (b Q Cls : ℝ) (K : ℝ → ℝ) (lv : JointLevels) : ℝ :=
  Q ^ (-(b / 8)) * Real.sqrt (CLc Cls) * (1 - qTen)⁻¹ +
    K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) * (Real.sqrt (CLc Cls) * (lv.L * (Real.log 2 * gOne)))

theorem blkC_nonneg (hlv : LevelProps d b lv) {A0 CL E : ℝ} (hA0 : 0 ≤ A0) :
    0 ≤ blkC lv A0 CL E := by
  unfold blkC
  have := aCut_pos hlv
  have : (0 : ℝ) ≤ nCut lv := Nat.cast_nonneg _
  positivity

theorem xFac_on_iso {d Q CX T₀ x h R eX : ℝ} {t : ℕ → ℝ} {S : Finset ℕ} {q : ℕ → ℂ}
    (hd0 : 0 < d) (hCX : 0 < CX)
    (hX : ∀ x t : ℝ, 1 / 2 ≤ x → x ≤ 1 → T₀ ≤ t →
      ‖xFac d Q ((x : ℂ) + t * I)‖ ≤ CX * t ^ (d * (1 / 2 - x)))
    (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 3 / 5 ≤ x) (hx1 : x ≤ 1)
    (hR0 : 0 < R) (hR1 : 1 ≤ R) (ht : ∀ u ∈ S, R ≤ t u + h) (hT : T₀ ≤ R)
    (heX : d * (1 / 2 - x) ≤ eX) :
    ∀ u ∈ S, ‖xFac d Q (q u)‖ ≤ CX * R ^ eX := by
  intro u hu
  have hqe : q u = (x : ℂ) + ((t u + h : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [(hq u hu).1]
    · simp [(hq u hu).2]
  rw [hqe]
  have htu := ht u hu
  refine (hX x (t u + h) (by linarith) hx1 (hT.trans htu)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hCX.le
  have hexp : d * (1 / 2 - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le (by linarith)
  calc (t u + h) ^ (d * (1 / 2 - x)) ≤ R ^ (d * (1 / 2 - x)) :=
        Real.rpow_le_rpow_of_nonpos hR0 htu hexp
    _ ≤ R ^ eX := Real.rpow_le_rpow_of_exponent_le hR1 heX

theorem H_point_bound (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) (hd : 3 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {r c : ℝ}
    (hp : ChosenParams d lv γ r c) {CX T₀ : ℝ} (hCX : 0 < CX)
    (hX : ∀ x t : ℝ, 1 / 2 ≤ x → x ≤ 1 → T₀ ≤ t →
      ‖xFac d Q ((x : ℂ) + t * I)‖ ≤ CX * t ^ (d * (1 / 2 - x))) :
    ∃ C : ℝ, ∀ k : ℕ, X.k₀ ≤ k → 1 ≤ jSel γ k → jSel γ k < mScale k →
      8 ≤ Real.log (scaleR k) → 5 ≤ scaleR k → T₀ ≤ scaleR k →  2 ≤ sK k →
      ∀ g : Fin 2, ∀ w : ℂ, ‖w‖ ≤ 2 * r →
      rms (isoSet X.ys X.k₀ k (jSel γ k) g)
          (fun u => Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I + w) - 1) ≤
        Real.sqrt (uCount k (jSel γ k)) * (mQ b Q Cls K lv + C * decayF c k) := by
  have hd0 : 0 < d := by linarith
  have hK0 := kZero_nonneg hspec hQ
  have hQ4 := Real.rpow_pos_of_pos hQ (-(b / 4))
  have hQ8 := Real.rpow_pos_of_pos hQ (-(b / 8))
  have hCL := CLc_nonneg Cls
  have hr0 := hp.r_pos
  have he0 := hlv.eta0_pos
  have hu0 := u0_pos hlv
  have hc1 := hlv.c1_gt
  have hγd : γ / d < 1 / 3 := by rw [div_lt_iff₀ hd0]; linarith
  have hγd0 : 0 ≤ γ / d := by positivity
  set σ₁ := γ / (2 * d) with hσ₁
  set Edir := (1 + lv.eta0) * lv.c1 * (γ / d) + (1 + lv.eta0) * (2 * r) / lv.u0 with hEdir
  set Eref := (1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2) +
    (1 + lv.eta0) * (2 * r) / lv.u0 with hEref
  set E1 := max (Eref - 1 / 2) 0 with hE1
  set eX := d * (1 / 2 - (1 - γ / d - 2 * r)) with heX
  set Ca := Q ^ (-(b / 8)) * (1 - qTen)⁻¹ * Real.sqrt (CLc Cls * 2 ^ X.i₀) +
    K 0 * Q ^ (-(b / 4)) * Real.sqrt ((3 + X.i₀) * (2 ^ X.i₀ * (d / γ))) +
    blkC lv (K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0)) (CLc Cls) Edir +
    CX * blkC lv (K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0)) (CLc Cls) Eref with hCa
  set Cb := K 0 * Q ^ (-(b / 4)) * (2 * d / γ) + tlC lv Q b (K σ₁) +
    CX * (1 + |K σ₁| * Q ^ (-(b / 4)) * 2 ^ X.i₀) +
    CX * blk7C lv (K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0)) (CLc Cls) E1 +
    CX * tlC lv Q b (K σ₁) with hCb
  have hA0 : 0 ≤ K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) := by positivity
  have hqT : 0 < 1 - qTen := by have := qTen_lt_one; linarith
  have hCa0 : 0 ≤ Ca := by
    have := blkC_nonneg hlv (CL := CLc Cls) (E := Edir) hA0
    have := blkC_nonneg hlv (CL := CLc Cls) (E := Eref) hA0
    positivity
  refine ⟨Real.sqrt 2 * Ca + Cb, ?_⟩
  intro k hk hj1 hj2 hL8 hR5 hT₀ hsK g w hw
  set j := jSel γ k with hj
  set R := scaleR k with hRd
  set L := Real.log R with hLd
  set U := (uCount k j : ℝ) with hUd
  set S := isoSet X.ys X.k₀ k j g with hSd
  set t := X.ys k j g with htd
  have hR0 : 0 < R := scaleR_pos k
  have hR1 : 1 ≤ R := by linarith
  have hL0 : 0 ≤ L := log_scaleR_nonneg k
  have hU1 : 1 ≤ U := (uCount_log_bounds k j).1
  have hwre : |w.re| ≤ 2 * r := (Complex.abs_re_le_norm w).trans hw
  have hwim : |w.im| ≤ 2 * r := (Complex.abs_im_le_norm w).trans hw
  rw [abs_le] at hwre hwim
  set x := (1 - γ / d) + w.re with hx
  set h := w.im with hh
  have r1 := hp.r1
  have r2 := hp.r2
  have hx35 : 3 / 5 ≤ x := by linarith
  have hxs : γ / (2 * d) ≤ 1 - x := by
    have : γ / (2 * d) = γ / d / 2 := by field_simp
    linarith
  have hx1σ : x ≤ 1 - σ₁ := by linarith
  have hxl : 1 - γ / d - 2 * r ≤ x := by linarith
  have hxr : x ≤ 1 - γ / d + 2 * r := by linarith
  have hσ₁0 : 0 < σ₁ := by positivity
  set q : ℕ → ℂ := fun u => (((1 - γ / d : ℝ)) : ℂ) + (t u : ℂ) * I + w with hqd
  have hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h := by
    intro u _
    simp [hqd, hx, hh]
  have hF := isoFacts_of hspec (g := g) hk hj1 hj2 hL8
  have hcard := isoSet_card_le X.ys X.k₀ k j g
  have hrange := isoSet_range hspec (g := g) hk hj1 hj2
  have him : ∀ u ∈ S, 2 + |(q u).im| ≤ 3 * R := by
    intro u hu
    rw [(hq u hu).2]
    obtain ⟨h1, h2⟩ := hrange u hu
    have : |t u + h| ≤ 9 / 5 * R + 1 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hIc := icut_spec hlv k
  have hEd : ∀ l, (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - x) ≤ Edir :=
    fun l => expo_direct hlv hγd0 (by linarith) hr0.le hxl l
  have hEr : ∀ l, (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - (1 - x)) ≤ Eref :=
    fun l => expo_refl hlv (by linarith) hr0.le hxr l
  have hE1l : ∀ l, (1 + lv.eta0) / lv.u l * (lv.rho l / 2 - (1 - x)) ≤ E1 :=
    fun l => (expo_refl_one hlv (by linarith) hr0.le hxr l).trans (le_max_left _ _)
  have hEd0 : 0 ≤ Edir := by positivity
  have hEr0 : 0 ≤ Eref := by
    have : 0 ≤ 1 - 2 * (γ / d) := by linarith
    positivity
  have hε : 0 < R⁻¹ := inv_pos.mpr hR0
  have hε1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hD := rms_direct hspec hlv hQ hCL (by linarith) hL0 hF hcard hq hx35 hσ₁0 hx1σ hR1 him hIc
    hEd hEd0 hε hε1
  have hE10 : 0 ≤ E1 := le_max_right _ _
  have hRf := rms_refl hspec hlv hQ hCL (by linarith) hL0 hF hcard hq hx35 hσ₁0 hx1σ hR1 him hIc
    hEr hEr0 hE1l hE10
  have hXF0 : 0 ≤ CX * R ^ eX := by positivity
  have hXF : ∀ u ∈ S, ‖xFac d Q (q u)‖ ≤ CX * R ^ eX :=
    xFac_on_iso hd0 hCX hX hq hx35 (by linarith only [hx1σ, hσ₁0]) hR0 hR1
      (fun u hu => by linarith only [(hrange u hu).1, hwim.1, r1, hR5]) hT₀
      (mul_le_mul_of_nonneg_left (by linarith only [hxl]) hd0.le)
  have hH := rms_H hXF0 hXF hD hRf
  have hsq : Real.sqrt (CLc Cls * U) = Real.sqrt (CLc Cls) * Real.sqrt U := Real.sqrt_mul hCL U
  rw [hsq] at hH
  set V := Real.sqrt U with hVd
  have hV : 0 < V := Real.sqrt_pos.mpr (by linarith)
  have hγ2 : γ / (2 * d) = γ / d / 2 := by field_simp
  have hx2 : γ / d ≤ 2 - 2 * x := by linarith
  have hEdc : Edir ≤ γ / 2 - c := by
    have h' : -(γ / 2) + Edir ≤ -c := hp.edir
    linarith
  have hErc : eX + Eref ≤ γ / 2 - c := by
    have h' : eX + Eref - γ / 2 ≤ -c := hp.eref
    linarith
  have hcs := hp.cs
  have hγdd : γ / d ≤ γ := div_le_self hγ0.le (by linarith)
  have hcγ : c ≤ γ / 2 := by linarith
  have hex : eX ≤ -c := hp.ex
  have he1 : eX + E1 ≤ -c := hp.e1
  have hN := noV_le hlv hQ hK0 hCX.le (Cls := Cls) X.i₀ k hγ0 hd0 hx2 hEdc hErc hcγ
  have hVt := Vt_le hlv hQ hK0 hCX.le (Cls := Cls) (Kσ := K σ₁) X.i₀ k hγ0 hd0
    (by linarith) hxs hp.c_pos hcs hp.ct hex he1
  have hinv := inv_sqrt_uCount_le hγ0.le hsK
  rw [← hj, ← hRd, ← hLd, ← hUd, ← hVd] at hinv
  have hdec : decayF c k = (L + 1) ^ 3 * Real.exp (Real.sqrt L) * R ^ (-c) := by
    unfold decayF; rw [← hRd, ← hLd]
  have hexp1 : 1 ≤ Real.exp (Real.sqrt L) := Real.one_le_exp (Real.sqrt_nonneg _)
  have hCb0 : 0 ≤ Cb := by
    have := tlC_nonneg hlv hQ (K σ₁) (b := b)
    have : 0 ≤ blk7C lv (K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0)) (CLc Cls) E1 := by
      unfold blk7C; have := aCut_pos hlv; have : (0 : ℝ) ≤ nCut lv := Nat.cast_nonneg _
      positivity
    positivity
  have key1 : Ca * ((L + 1) ^ 3 * R ^ (γ / 2 - c)) ≤ V * (Real.sqrt 2 * Ca * decayF c k) := by
    have e1 : R ^ (-(γ / 2)) * R ^ (γ / 2 - c) = R ^ (-c) := by
      rw [← Real.rpow_add hR0]; ring_nf
    have e2 : Ca * ((L + 1) ^ 3 * R ^ (γ / 2 - c)) =
        V * (V⁻¹ * (Ca * ((L + 1) ^ 3 * R ^ (γ / 2 - c)))) := by
      field_simp
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hV.le
    calc V⁻¹ * (Ca * ((L + 1) ^ 3 * R ^ (γ / 2 - c)))
        ≤ (Real.sqrt 2 * Real.exp (Real.sqrt L) * R ^ (-(γ / 2))) *
            (Ca * ((L + 1) ^ 3 * R ^ (γ / 2 - c))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = Real.sqrt 2 * Ca * ((L + 1) ^ 3 * Real.exp (Real.sqrt L) *
            (R ^ (-(γ / 2)) * R ^ (γ / 2 - c))) := by ring
      _ = Real.sqrt 2 * Ca * decayF c k := by rw [e1, hdec]
  have key2 : Cb * ((L + 1) ^ 3 * R ^ (-c)) ≤ Cb * decayF c k := by
    apply mul_le_mul_of_nonneg_left _ hCb0
    rw [hdec]
    have h0 : 0 ≤ (L + 1) ^ 3 * R ^ (-c) := by positivity
    calc (L + 1) ^ 3 * R ^ (-c) = 1 * ((L + 1) ^ 3 * R ^ (-c)) := by ring
      _ ≤ Real.exp (Real.sqrt L) * ((L + 1) ^ 3 * R ^ (-c)) := mul_le_mul_of_nonneg_right hexp1 h0
      _ = _ := by ring
  refine hH.trans ?_
  rw [final_algebra]
  have hm : Q ^ (-(b / 8)) * Real.sqrt (CLc Cls) * (1 - qTen)⁻¹ +
      K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) * (Real.sqrt (CLc Cls) * (lv.L * (Real.log 2 * gOne))) =
      mQ b Q Cls K lv := rfl
  rw [hm]
  calc _ ≤ V * mQ b Q Cls K lv + V * (Real.sqrt 2 * Ca * decayF c k) +
        V * (Cb * decayF c k) := by
        gcongr
        · exact hN.trans key1
        · exact hVt.trans key2
    _ = _ := by ring

end Selberg.ZeroCount
