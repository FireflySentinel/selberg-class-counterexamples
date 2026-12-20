module

public import SelbergOrthogonality.RadialEuler.JointFixed.Inner
public import SelbergOrthogonality.RadialEuler.JointFixed.Blocks
public import SelbergOrthogonality.RadialEuler.JointFixed.Cost
public import SelbergOrthogonality.RadialEuler.JointFixed.Map
public import SelbergOrthogonality.RadialEuler.JointFixed.Decomp
public import SelbergOrthogonality.RadialEuler.JointFixed.Ratio

@[expose] public section

noncomputable section

open Real Set

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem levelProps {d b : ℝ} (gp : GridParams d b) : LevelProps d b (lvOf gp) where
  u_ge l := gp.D.mono.monotone (Nat.zero_le _)
  u_lt l := lt_of_le_of_lt (gp.D.mono.monotone (Nat.lt_succ_iff.mp l.2)) gp.D.last
  u0_range := ⟨gp.u0_ge, gp.D.first⟩
  c1_gt := gp.c1_gt
  rho_eq _ := rfl
  eta0_pos := gp.η0_pos
  delta0_pos := gp.δ_pos
  margin1 := gp.margin1
  margin2 v h0 h1 := by
    have := gp.margin2 v ⟨h0, h1⟩
    simp only [lvOf]
    rw [neg_div] at this
    exact this
  grid l x h0 h1 := by
    have := gp.grid l (Nat.lt_succ_iff.mp l.2) x ⟨h0, h1⟩
    simp only [lvOf]
    rw [mul_div_assoc]
    exact this
  k_large := gp.k_eta

theorem joint_fixed (hRH : _root_.RiemannHypothesis) {d b cW ϑ : ℝ} (hd : 3 < d)
    (hb : max (1 / d) (1 / (2 * (d - 2))) < b) (hb' : b < 1 / 2) (hcW : 0 < cW) (hϑ0 : 0 < ϑ)
    (hϑ1 : ϑ < 1) :
    ∃ κ η C₂ Cls : ℝ, 0 < κ ∧ 0 < η ∧ ∃ (K : ℝ → ℝ) (lv : JointLevels), LevelProps d b lv ∧
      ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∃ X : JointData lv.L,
        JointSpec d b cW ϑ Q κ η C₂ Cls K lv X := by
  have hb1 : 1 / d < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb2 : 1 / (2 * (d - 2)) < b := lt_of_le_of_lt (le_max_right _ _) hb
  obtain ⟨gp⟩ := exists_grid hd hb1 hb2 hb'
  have hD : 3 / 2 < d / 2 := by linarith
  obtain ⟨k₀, ys, hys, -, hiso, ⟨Cls, hls⟩, hc⟩ := heights_exist hD hcW hϑ0 hϑ1
  let U : Setup := ⟨d, b, cW, ϑ, gp, k₀, ys⟩
  obtain ⟨hgc, ⟨B, hB⟩, ⟨Bw, hBw⟩, -⟩ := gTilde_props hD hcW hϑ0 hϑ1 hys hc
  obtain ⟨K, hK0, Qb, hblocks⟩ := blocks U hd hb hb' hcW hϑ0 hϑ1 hgc hB
  obtain ⟨κ, η, C₂, hκ, hη, hC₂, Qc, hcost⟩ := cost hRH U hd hb hb' hcW hϑ0 hϑ1 K
  have hB' : ∀ r, 0 ≤ r → |U.gt r| ≤ max B Bw := fun r hr => (hB r hr).trans (le_max_left _ _)
  have hBw' : ∀ r, 2 ≤ r →
      |U.gt r| ≤ max B Bw * wDecay U.cW U.ϑ (r ^ (2 * (U.d / 2))) / (1 + Real.log r) := by
    intro r hr
    refine (hBw r hr).trans ?_
    have hl : 0 < 1 + Real.log r := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ r by linarith); linarith
    have hw : 0 ≤ wDecay U.cW U.ϑ (r ^ (2 * (U.d / 2))) := (Real.exp_pos _).le
    gcongr
    exact le_max_right _ _
  obtain ⟨ξ₀, hξ₀, hinner⟩ := inner U hd hb hb' hcW hϑ0 hϑ1 hgc hB' hBw'
  set ξ : ℝ := min (min ξ₀ 1) η / 2 with hξd
  have hm : 0 < min (min ξ₀ 1) η := lt_min (lt_min hξ₀ one_pos) hη
  have hξ : 0 < ξ := by positivity
  have hξ1 : ξ ≤ 1 := by
    have := (min_le_left (min ξ₀ 1) η).trans (min_le_right ξ₀ 1); linarith
  have hξ0 : ξ ≤ ξ₀ := by
    have := (min_le_left (min ξ₀ 1) η).trans (min_le_left ξ₀ 1); linarith
  have hξη : ξ < 2 * η := by
    have := min_le_right (min ξ₀ 1) η; linarith
  obtain ⟨Qi, hQi⟩ := hinner ξ hξ hξ0
  obtain ⟨Qm, hQm⟩ := input_of_mem U hd hcW hϑ0 hϑ1 hκ hξ hξ1 hξη
  obtain ⟨Qd, hQd⟩ := decomp_of_fixed U hd hb hb' hcW hϑ0 hϑ1 hys hc
  obtain ⟨Qr, hQr⟩ := ratio_of_fixed U hd hb hb' hcW hϑ0 hϑ1 hys hc hK0
  refine ⟨κ, η, C₂, Cls, hκ, hη, K, lvOf gp, levelProps gp,
    max (max Qb Qc) (max (max Qi Qm) (max (max Qd Qr) 1)), fun Q hQ => ?_⟩
  have hQb : Qb ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQc : Qc ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ2 : max (max Qi Qm) (max (max Qd Qr) 1) ≤ Q := (le_max_right _ _).trans hQ
  have hQi' : Qi ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ2)
  have hQm' : Qm ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ2)
  have hQ3 : max (max Qd Qr) 1 ≤ Q := (le_max_right _ _).trans hQ2
  have hQd' : Qd ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ3)
  have hQr' : Qr ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ3)
  have hQ1 : 1 ≤ Q := (le_max_right _ _).trans hQ3
  obtain ⟨hQ0, h2, hinit, hlev, hIn⟩ := hQi Q hQi'
  have hin := hQm Q hQm'
  obtain ⟨x, hxK, hfix⟩ := fixed_exists U hd hb hb' hcW hϑ0 hϑ1 hξ hξ1 hξη hC₂ hQ0 h2 hinit hlev
    hIn hin fun x hx => hcost ξ Q hQc hQ0 h2 hinit hlev x
      (hblocks ξ hξ hξ1 Q hQb hQ0 h2 hinit hlev x (hin x hx) (hIn.1 x (hin x hx)).2.2.1)
  have hx := hin x hxK
  have hBS := hblocks ξ hξ hξ1 Q hQb hQ0 h2 hinit hlev x hx (hIn.1 x hx).2.2.1
  have hfb : ∀ p, xb x p = U.bNew ξ (jS U.gp (by linarith) hQ0 h2 hinit hlev) x p :=
    fun p => (congrFun hfix (.inl p)).symm
  have hfd : ∀ j, xd x j = U.dNew ξ (jS U.gp (by linarith) hQ0 h2 hinit hlev) x j :=
    fun j => (congrFun hfix (.inr j)).symm
  obtain ⟨hsel, hlf, hdec, hat0, hatb, hΛ1, hΛc⟩ :=
    hQd ξ Q hξ hξ1 hQd' hQ0 h2 hinit hlev x hIn hx hfb
  obtain ⟨hnz, hcrit⟩ := hQr ξ Q hξ hξ1 hQr' hQ0 h2 hinit hlev x hBS hfd hx.2.2.2.1 hx.2.2.1
    hx.2.2.2.2.1 hlf.2.2 hdec hΛ1 hΛc
  obtain ⟨hxb0, hxb, hxs, hxn, hxc⟩ := hxK
  have hQb8 : Q ^ (-(b / 8)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith [hb1, show 0 < 1 / d by positivity])
  have hprime : ∀ p, p.Prime → ‖(bCoef (xb x)) p‖ ≤ Q ^ (-(b / 8)) * wDecay cW ϑ p := by
    intro p hp
    rw [bCoef, cmult_prime _ hp, Complex.norm_real, Real.norm_eq_abs]
    exact hxb p
  refine ⟨jData U ξ (jS U.gp (by linarith) hQ0 h2 hinit hlev) x, ?_⟩
  exact
    { selberg := hsel
      lfun := hlf
      coeff_prime := hprime
      coeff_le := fun n hn => cmult_le (c := fun p => ((xb x p : ℝ) : ℂ)) hQb8 (fun p hp =>
        (show ‖((xb x p : ℝ) : ℂ)‖ ≤ _ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hxb p).trans
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ aDecay cW ϑ (Real.log p) := mul_nonneg hcW.le (Real.rpow_nonneg
            (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) ϑ)
          linarith)))) hn
      no_zero := hnz
      critical := hcrit
      decomp := hdec
      heights_mem := hys
      heights_iso := hiso
      heights_ls := hls
      dd_symm := hxs
      dd_nonneg := hxn
      sumd := hxc
      pstar := rfl
      atoms_initial := hat0
      atoms_blocks := hatb
      initial_bound := hBS.1
      block_support := hBS.2.1
      block_bound := hBS.2.2.1
      efirst := hBS.2.2.2.1
      etail := hBS.2.2.2.2 }

end Selberg.RadialEuler
