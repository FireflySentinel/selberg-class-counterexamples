module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.RadialEuler.JointFixed.Decomp.Split
public import SelbergOrthogonality.Radial.System
public import SelbergOrthogonality.Radial.Strip
public import SelbergOrthogonality.Radial.Strip.Gauss
public import SelbergOrthogonality.Radial.Upper

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset Complex

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem cmult_le {c : ℕ → ℂ} {ε : ℝ} (hε : ε ≤ 1) (hc : ∀ p, p.Prime → ‖c p‖ ≤ ε) {n : ℕ}
    (hn : 2 ≤ n) : ‖cmult c n‖ ≤ ε := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have e : cmult c n = c n.minFac * cmult c m := by
    rw [← cmult_prime c hp, ← cmult_mul, ← hm]
  rw [e, norm_mul]
  calc ‖c n.minFac‖ * ‖cmult c m‖ ≤ ε * 1 :=
        mul_le_mul (hc _ hp) (cmult_norm_le (fun p hp => (hc p hp).trans hε) m) (norm_nonneg _)
          ((norm_nonneg _).trans (hc _ hp))
    _ = ε := mul_one ε

theorem decomp_of_fixed (U : Setup) (hd : 3 < U.d)
    (hb : max (1 / U.d) (1 / (2 * (U.d - 2))) < U.b) (hb' : U.b < 1 / 2) (hcW : 0 < U.cW)
    (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1)
    (hys : ∀ k j u g, Chosen U.k₀ k j u → U.ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hc : ∃ C : ℝ, ∀ k j g, U.k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv (U.d / 2) U.cW U.ϑ (U.ys k j g u) x‖ ≤
          C * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k)) :
    ∃ Q₀ : ℝ, ∀ ξ Q : ℝ, 0 < ξ → ξ ≤ 1 → Q₀ ≤ Q →
      ∀ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) (hinit : InitAdm U.gp.D (pstar Q))
        (hlev : LevelAdm U.gp.D (pstar Q)) (x : ℕ ⊕ ℤ → ℝ),
        InnerOK U ξ (jS U.gp (by linarith) hQ h2 hinit hlev) → U.InputOK ξ Q x →
        (∀ p, xb x p = U.bNew ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x p) →
        let X := jData U ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x
        (SelbergClass X.F ∧ IsEntire X.F ∧ HasDegree X.F U.d ∧ OurFE U.d Q X.F X.Λ ∧
          RealCoeff X.F ∧ CompletelyMultiplicative X.F) ∧
        (Differentiable ℂ X.g ∧ (∀ s : ℂ, 1 < s.re → LSeriesHasSum X.F s (X.g s)) ∧
          ∀ s : ℂ, 0 < s.re → X.Λ s = cFac U.d Q s * X.g s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 →
          X.g s = sConst U.b Q * mMain Q (U.d / 2) U.cW U.ϑ s *
              (1 + zZero (U.d / 2) U.cW U.ϑ X.k₀ X.ys s + zPacket X.dd s) +
            eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s + xFac U.d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s)) ∧
        (X.a₀ 1 = 0 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ X.i₀ → X.a₀ n = X.F n) ∧
        (∀ i : ℕ, X.i₀ ≤ i → ∀ n ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)), ∑ l, X.ba i l n = X.F n) ∧
        (∀ s : ℂ, X.Λ (1 - s) = X.Λ s) ∧ ∀ s : ℂ, X.Λ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (X.Λ s) := by
  have hd0 : 0 < U.d := by linarith
  have hd1 : 1 ≤ U.d := by linarith
  have hd1' : 1 < U.d := by linarith
  have hd2 : 2 ≤ U.d := by linarith
  have hd3 : 3 ≤ U.d := by linarith
  have hD : 3 / 2 < U.d / 2 := by linarith
  have hD0 : 0 < U.d / 2 := by linarith
  have hb1 : 1 / U.d < U.b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb0 : 0 < U.b := lt_trans (by positivity) hb1
  have hk : 0 < U.gp.D.k := by have := U.gp.D.two_le; omega
  have hu : 1 / U.d ≤ U.gp.D.u 0 := U.gp.u0_inv.le
  have hku : 1 + 0 < U.gp.D.u 0 * U.gp.D.k := by
    have h := U.gp.k_eta
    have hu0 : 0 < U.gp.D.u 0 := lt_of_lt_of_le (by norm_num) U.gp.u0_ge
    have hη := U.gp.η0_pos
    have h1 : (1 + U.gp.η0) / U.gp.D.u 0 < U.gp.D.k * U.gp.η0 := by linarith
    rw [div_lt_iff₀ hu0] at h1
    nlinarith
  have hku1 : 1 ≤ U.gp.D.u 0 * U.gp.D.k := by linarith
  obtain ⟨B, hB0, hBd⟩ := phi_deriv_bound U.gp.D.k
  obtain ⟨Kw, P₂, hKw0, -, hW⟩ := wsum_uniform U.gp.D (d := U.d) hd1
  obtain ⟨hgc, ⟨Cg, hCg⟩, -, hgsym, hgmel, -, -⟩ := gTilde_props hD hcW hϑ0 hϑ1 hys hc
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0 le_rfl)
  set Pm : ℝ := max 4 P₂ with hPm
  have hPm0 : 0 ≤ 2 * Pm := by have := le_max_left 4 P₂; linarith
  refine ⟨max (max 1 ((2 * Pm) ^ (5 / 4 : ℝ))) ((2 : ℝ) ^ (8 / U.b)), ?_⟩
  intro ξ Q hξ hξ1 hQQ hQ h2 hinit hlev x hIn hx hfix
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQQ)
  have hQPm : 2 * Pm ≤ Q ^ (4 / 5 : ℝ) := by
    have h := (le_max_right _ _).trans ((le_max_left _ _).trans hQQ)
    calc 2 * Pm = ((2 * Pm) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_mul hPm0]; norm_num
      _ ≤ Q ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hPm0 _) h (by norm_num)
  have hPs : Pm ≤ pstar Q := by have := (pstar_bounds hQ1).1; linarith
  have hP4 : 4 ≤ pstar Q := (le_max_left _ _).trans hPs
  have hP2 : P₂ ≤ pstar Q := (le_max_right _ _).trans hPs
  have hQb8 : Q ^ (-(U.b / 8)) ≤ 1 / 2 := by
    have h := (le_max_right _ _).trans hQQ
    have hbne : U.b ≠ 0 := hb0.ne'
    calc Q ^ (-(U.b / 8)) ≤ ((2 : ℝ) ^ (8 / U.b)) ^ (-(U.b / 8)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
      _ = 1 / 2 := by
          rw [← Real.rpow_mul (by norm_num), show 8 / U.b * -(U.b / 8) = -1 by field_simp,
            Real.rpow_neg_one]
          norm_num
  set σ := jS U.gp (by linarith) hQ h2 hinit hlev with hσ
  obtain ⟨heqf, ⟨N, γ, hdom⟩, hsol, -⟩ := hIn.1 x hx
  have hgm : Measurable (U.gL ξ σ x) := hdom.meas
  set a := bCoef (xb x) with ha
  have hr : RealCoeff a := bCoef_realCoeff _
  have hm : CompletelyMultiplicative a := bCoef_cmult _
  have hcp : ∀ p : ℕ, p.Prime → ‖((xb x p : ℝ) : ℂ)‖ ≤ Q ^ (-(U.b / 8)) * wDecay U.cW U.ϑ p := by
    intro p _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx.2.1 p
  have hw1 : ∀ p : ℕ, p.Prime → wDecay U.cW U.ϑ p ≤ 1 := by
    intro p hp'
    unfold wDecay aDecay
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hcW.le
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)) _)
  have hQb0 : 0 ≤ Q ^ (-(U.b / 8)) := Real.rpow_nonneg hQ.le _
  have hcp2 : ∀ p : ℕ, p.Prime → ‖((xb x p : ℝ) : ℂ)‖ ≤ 1 / 2 := fun p hp' =>
    (hcp p hp').trans ((mul_le_of_le_one_right hQb0 (hw1 p hp')).trans hQb8)
  have hap : ∀ p : ℕ, p.Prime → a p = ((xb x p : ℝ) : ℂ) := fun p hp' => by
    rw [ha, bCoef, cmult_prime _ hp']
  have hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1 / 2 := fun p hp' => by
    rw [hap p hp']; exact hcp2 p hp'
  have hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ) := by
    have h := ((wDecay_div_summable hcW hϑ0).comp_injective (Subtype.val_injective (p := Nat.Prime))).mul_left
      (Q ^ (-(U.b / 8)))
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) h
    rw [hap p p.prop]
    show _ ≤ Q ^ (-(U.b / 8)) * (wDecay U.cW U.ϑ (p : ℕ) / ((p : ℕ) : ℝ))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcp p p.prop) (Nat.cast_nonneg _)
  have hS : ∀ i, ∀ p ∈ (σ.cell i).S, p.Prime := fun o => gcell_prime (by linarith) hk o
  have eqb : ∀ p : ℕ, p.Prime → (a p).re =
      σ.Dr (fun s => U.f ξ σ x s + U.G Q x s) (fun n => -comp a n) p := by
    intro p hp'
    rw [hap p hp', Complex.ofReal_re, hfix p]
    unfold Setup.bNew
    split_ifs with hg
    · rfl
    · have hlt : (p : ℝ) < pstar Q / 2 := lt_of_not_ge fun h => hg (And.intro hp' h)
      symm
      unfold Scheme.Dr
      refine (tsum_congr fun o => ite_eq_right_iff.mpr fun hmem => ?_).trans tsum_zero
      exfalso
      obtain ⟨P, hPP, -, -, -, -, hSP, -⟩ :=
        gcell_geom (d := U.d) (Q := Q) hd1 hQ hk h2 hinit hlev o
      have := (hSP p hmem).2.1
      linarith
  have hfb : ∀ t, 0 ≤ t → |U.f ξ σ x t| ≤ sR U.b Q := fun t ht =>
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ.le ht)).trans (hsol.2 t ht)
  have hpb : ∀ r, 0 ≤ r → |U.hp x r| ≤ 1 := fun r hr' =>
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ.le hr')).trans
      (hx.2.2.2.2.2.2 r hr')
  have hpc : ContinuousOn (U.hp x) (Ici 0) := hx.2.2.2.2.2.1
  have hsR : 0 ≤ sR U.b Q := Real.rpow_nonneg hQ.le _
  have hGeq : ∀ r, 0 ≤ r → U.G Q x r = sR U.b Q * (U.gt r + U.hp x r) := fun r hr' => by
    unfold Setup.G gDen
    exact ite_eq_left hr'
  have hGb : ∀ r, 0 ≤ r → |U.G Q x r| ≤ sR U.b Q * (Cg + 1) := fun r hr' => by
    rw [hGeq r hr', abs_mul, abs_of_nonneg hsR]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (hCg r hr') (hpb r hr'))) hsR
  have hgL : ∀ t, 0 ≤ t → |U.gL ξ σ x t| ≤ sR U.b Q * (Cg + 2) := fun t ht => by
    show |-(U.f ξ σ x t + U.G Q x t)| ≤ _
    rw [abs_neg]
    calc |U.f ξ σ x t + U.G Q x t| ≤ |U.f ξ σ x t| + |U.G Q x t| := abs_add_le _ _
      _ ≤ sR U.b Q + sR U.b Q * (Cg + 1) := add_le_add (hfb t ht) (hGb t ht)
      _ = sR U.b Q * (Cg + 2) := by ring
  have hGcont : ContinuousOn (U.G Q x) (Ioi 0) :=
    (((continuousOn_const (c := sR U.b Q)).mul (hgc.add hpc)).mono Ioi_subset_Ici_self).congr
      fun r hr' => hGeq r (le_of_lt hr')
  have hf : ∀ y, 0 < y → IntegrableOn
      (fun s => Real.exp (-π * y * s ^ 2) * U.f ξ σ x s * (Ωc U.d * s ^ (U.d - 1))) (Ioi 0) :=
    fun y hy => thetaD_integrableOn_Ioi hd1' hsol.1.continuousOn (fun t ht => hfb t ht.le) hy
  have hGi : ∀ y, 0 < y → IntegrableOn
      (fun s => Real.exp (-π * y * s ^ 2) * U.G Q x s * (Ωc U.d * s ^ (U.d - 1))) (Ioi 0) :=
    fun y hy => thetaD_integrableOn_Ioi hd1' hGcont (fun t ht => hGb t ht.le) hy
  obtain ⟨Cp, hCp⟩ := packets hD hcW hϑ0 hϑ1 hξ hξ1
  obtain ⟨-, -, hpsym, hpmel, -⟩ := hCp (xd x) hx.2.2.1 hx.2.2.2.2.1
  have hsymG : Radial.Symmetric U.d Q (U.G Q x, 0) := by
    have h := symmetric_split hD0 hGeq hgc hpc hCg hpb Q hgsym hpsym
    rwa [show 2 * (U.d / 2) = U.d by ring] at h
  obtain ⟨-, hsel, hent, hdeg, hfe, hconj, hLs⟩ :=
    Selberg.Radial.axioms σ hS hd1' hQ hr hm hp hs (f := U.f ξ σ x) (G := U.G Q x) hsymG hdom
      hf hGi heqf eqb
  have hWQ : ∀ o : Idx U.gp.D (pstar Q),
      ∀ t ∈ Icc (rad U.d Q (gcell U.gp.D (pstar Q) o.1).a) (rad U.d Q (gcell U.gp.D (pstar Q) o.1).b),
      ∑ p ∈ (gcell U.gp.D (pstar Q) o.1).S,
        |(gcell U.gp.D (pstar Q) o.1).wt U.d Q U.gp.D.k p t| ≤ Kw :=
    fun o t ht => hW hQ hP2 hinit hlev o t ht
  have hKw' : ∀ o : Idx U.gp.D ((2 : ℝ) ^ (i0 Q)),
      ∀ t ∈ Icc (rad U.d Q (gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).a)
        (rad U.d Q (gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).b),
      ∑ p ∈ (gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).S,
        |(gcell U.gp.D ((2 : ℝ) ^ (i0 Q)) o.1).wt U.d Q U.gp.D.k p t| ≤ Kw :=
    fun o t ht => hW hQ hP2 hinit hlev o t ht
  have hcn : ∀ n, |comp a n| ≤ 1 := fun n => by
    unfold comp
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans (cmult_norm_le (c := fun p => ((xb x p : ℝ) : ℂ))
        (fun p hp' => (hcp2 p hp').trans (by norm_num)) n)
    · simp
  have he : ∀ n : ℕ, |comp a n| ≤ 1 * (n : ℝ) ^ (0 : ℝ) := fun n => by
    rw [Real.rpow_zero, mul_one]; exact hcn n
  have hg : ∀ s, 0 < s → |U.f ξ σ x s + U.G Q x s| ≤ gam U.d Q (sR U.b Q * (Cg + 2)) 0 s :=
    fun s hs' => by
      rw [gam, Real.rpow_zero, mul_one]
      have := hgL s hs'.le
      rwa [show U.gL ξ σ x s = -(U.f ξ σ x s + U.G Q x s) from rfl, abs_neg] at this
  have hGb0 : 0 ≤ sR U.b Q * (Cg + 2) := mul_nonneg hsR (by linarith)
  have hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      Lnu U.d Q (0, fun n => (a n).re) s = Lnu U.d Q (U.G Q x, fun _ => 0) s +
        cFac U.d Q s * Efun U.d Q U.gp.D.k σ (fun t => -(U.f ξ σ x t + U.G Q x t)) (comp a) s +
        cFac U.d Q (1 - s) *
          Efun U.d Q U.gp.D.k σ (fun t => -(U.f ξ σ x t + U.G Q x t)) (comp a) (1 - s) :=
    fun s hs0 hs1 => strip_grid U.gp.D (Gb := sR U.b Q * (Cg + 2)) (E := 1) (η := 0) hd3 hQ1 hP4
      hu le_rfl hGb0 zero_le_one hKw0 hB0 hBd hinit hlev hWQ hku hr hm hp (f := U.f ξ σ x)
      (G := U.G Q x) hsymG hdom hf hGi heqf eqb hg he hs0 hs1
  have hBg : ∀ y, 0 < y → |U.gL ξ σ x (rad U.d Q y)| ≤ sR U.b Q * (Cg + 2) := fun y hy =>
    hgL _ (rad_nonneg U.d hQ hy.le)
  have hEf : ∀ w : ℂ, 0 < w.re → w.re < 1 →
      Efun U.d Q U.gp.D.k σ (fun t => -(U.f ξ σ x t + U.G Q x t)) (comp a) w =
        eFull (i0 Q) (U.a0 ξ σ x) (U.v0 ξ σ x) (U.ba ξ σ x) (U.bv ξ σ x) w :=
    fun w hw0 hw1 => efun_eq (i₀ := i0 Q) hd2 hQ1 hk h2 hinit hlev hu hKw' hgm hBg
      (le_max_left _ 1) (fun n => (hcn n).trans (le_max_right _ _)) hku1 hw0 hw1
  have hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      Lnu U.d Q (0, fun n => (a n).re) s * ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ (-s) *
          (Complex.Gamma ((U.d / 2 : ℝ) * s))⁻¹ =
        sConst U.b Q * mMain Q (U.d / 2) U.cW U.ϑ s *
            (1 + zZero (U.d / 2) U.cW U.ϑ U.k₀ U.ys s + zPacket (xd x) s) +
          eFull (i0 Q) (U.a0 ξ σ x) (U.v0 ξ σ x) (U.ba ξ σ x) (U.bv ξ σ x) s +
          xFac U.d Q s *
            eFull (i0 Q) (U.a0 ξ σ x) (U.v0 ξ σ x) (U.ba ξ σ x) (U.bv ξ σ x) (1 - s) := by
    intro s hs0 hs1
    have h1s0 : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have h1s1 : (1 - s).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hL := Lnu_dens (U.d / 2) Q (U.G Q x) s
    rw [show 2 * (U.d / 2) = U.d by ring] at hL
    have hM := mellinTheta_split (u := gTilde (U.d / 2) U.cW U.ϑ U.k₀ U.ys)
      (v := hPacket (U.d / 2) U.cW U.ϑ (xd x)) hD0 hGeq hgc hpc hCg hpb
      (hgmel s hs0 hs1).1 (hpmel s hs0 hs1).1
    rw [(hgmel s hs0 hs1).2, (hpmel s hs0 hs1).2] at hM
    rw [hstrip s hs0 hs1, hEf s hs0 hs1, hEf (1 - s) h1s0 h1s1, hL, hM, g_split hd0 hQ hs0]
    simp only [mMain, mRad, sConst, sR]
    ring
  have hc0 : (0 : ℝ) < Q * Real.pi ^ (-(U.d / 2)) := by positivity
  have hcs : ∀ s : ℂ, ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ s ≠ 0 := fun s => by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hc0.ne')]
    exact Complex.exp_ne_zero _
  have hΓ : ∀ s : ℂ, 0 < s.re → Complex.Gamma ((U.d / 2 : ℝ) * s) ≠ 0 := fun s hs' =>
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.re_ofReal_mul]; exact mul_pos hD0 hs')
  have hdiff : Differentiable ℂ fun s => Lnu U.d Q (0, fun n => (a n).re) s *
      ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ (-s) * (Complex.Gamma ((U.d / 2 : ℝ) * s))⁻¹ := by
    intro s
    refine ((hfe.1 s).mul ?_).mul ?_
    · exact differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hc0.ne'))
    · exact (Complex.differentiable_one_div_Gamma _).comp s (differentiableAt_id.const_mul _)
  have hser : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (Lnu U.d Q (0, fun n => (a n).re) s *
      ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ (-s) * (Complex.Gamma ((U.d / 2 : ℝ) * s))⁻¹) := by
    intro s hs'
    have hΓs := hΓ s (by linarith)
    have hcs' := hcs s
    rw [hfe.2.1 s hs', Complex.cpow_neg]
    have e : ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ s * Complex.Gamma ((U.d / 2 : ℝ) * s) *
        LSeries a s * (((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ s)⁻¹ *
          (Complex.Gamma ((U.d / 2 : ℝ) * s))⁻¹ = LSeries a s := by
      field_simp
    rw [e]
    exact (hLs s hs'.le).1.LSeriesHasSum
  have hlam : ∀ s : ℂ, 0 < s.re → Lnu U.d Q (0, fun n => (a n).re) s = cFac U.d Q s *
      (Lnu U.d Q (0, fun n => (a n).re) s * ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ (-s) *
        (Complex.Gamma ((U.d / 2 : ℝ) * s))⁻¹) := by
    intro s hs'
    have hΓs := hΓ s hs'
    have hcs' := hcs s
    unfold cFac
    rw [Complex.cpow_neg]
    field_simp
  have hE := Selberg.Radial.E_eq σ hS hm (f := U.f ξ σ x) (G := U.G Q x) eqb
  have hre : ∀ n : ℕ, 2 ≤ n → ((((a n).re - if n = 1 then 1 else 0 : ℝ)) : ℂ) = a n :=
    fun n hn => by
      rw [ite_eq_right (show n ≠ 1 by omega), sub_zero]
      exact Complex.ext (by simp) (by simp [hr n])
  have hat0 : U.a0 ξ σ x 1 = 0 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ i0 Q → U.a0 ξ σ x n = a n := by
    have key : ∀ n ∈ Finset.Icc 1 (2 ^ i0 Q),
        U.a0 ξ σ x n = ((((a n).re - if n = 1 then 1 else 0 : ℝ)) : ℂ) := by
      intro n hn
      have h1 : U.a0 ξ σ x n = ((comp a n - σ.Dr (fun s => -(U.f ξ σ x s + U.G Q x s))
          (comp a) n : ℝ) : ℂ) :=
        a0_eq (i₀ := i0 Q) hd1 hQ hk h2 hinit hlev (U.gL ξ σ x) (cMeas (xb x)) hn
      rw [h1, hE n]
    refine ⟨?_, fun n hn2 hn => ?_⟩
    · rw [key 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩)]
      simp [ha, bCoef, cmult_one]
    · rw [key n (Finset.mem_Icc.mpr ⟨by omega, hn⟩), hre n hn2]
  have hatb : ∀ i : ℕ, i0 Q ≤ i → ∀ n ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)),
      ∑ l, U.ba ξ σ x i l n = a n := by
    intro i hi n hn
    have h1 : ∑ l, U.ba ξ σ x i l n = ((comp a n - σ.Dr (fun s => -(U.f ξ σ x s + U.G Q x s))
        (comp a) n : ℝ) : ℂ) :=
      ba_sum_eq (i₀ := i0 Q) hd1 hQ hk h2 hinit hlev (U.gL ξ σ x) (cMeas (xb x)) hi hn
    have hn2 : 2 ≤ n := by
      have h1' := (Finset.mem_Ioc.mp hn).1
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    rw [h1, hE n, hre n hn2]
  intro X
  exact ⟨⟨hsel, hent, hdeg, hfe, hr, hm⟩, ⟨hdiff, hser, hlam⟩, hdec, hat0, hatb,
    fun s => (hfe.2.2 s).symm, hconj⟩

end Selberg.RadialEuler
