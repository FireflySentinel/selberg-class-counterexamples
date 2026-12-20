module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.RadialEuler.JointFixed.Map.Packet
public import SelbergOrthogonality.RadialEuler.JointFixed.Map.Coeff
public import SelbergOrthogonality.RadialEuler.JointFixed.Map.Close

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset Filter Topology

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem input_of_mem (U : Setup) (hd : 3 < U.d) (hcW : 0 < U.cW) (hϑ0 : 0 < U.ϑ)
    (hϑ1 : U.ϑ < 1) {ξ κ η C₂ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξη : ξ < 2 * η) :
    ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∀ x ∈ kJ U.b U.cW U.ϑ Q κ η C₂, U.InputOK ξ Q x := by
  have hD : 3 / 2 < U.d / 2 := by linarith
  obtain ⟨C, hC⟩ := packets hD hcW hϑ0 hϑ1 hξ hξ1
  have hr1 : (2 : ℝ) ^ (ξ / 2 - η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set R : ℝ := (1 - (2 : ℝ) ^ (ξ / 2 - η))⁻¹ with hR
  have hT : Tendsto (fun Q : ℝ => max C 0 * (C₂ * Q ^ (-κ) * R)) atTop
      (𝓝 (max C 0 * (C₂ * 0 * R))) :=
    (((tendsto_rpow_neg_atTop hκ).const_mul C₂).mul_const R).const_mul _
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (hT.eventually (gt_mem_nhds (show max C 0 * (C₂ * 0 * R) < 1 by simp)))
  refine ⟨Q₀, fun Q hQ x hx => ?_⟩
  have hw := kJ_weighted hξ1 hξη hx
  obtain ⟨h1, h2, h3, h4, -⟩ := hx
  refine ⟨h1, h2, h3, h4, hw.1, ?_⟩
  obtain ⟨hcont, hbnd, -⟩ := hC (xd x) h3 hw.1
  refine ⟨hcont, fun t ht => ?_⟩
  have hpw : packetWeight ξ (xd x) ≤ C₂ * Q ^ (-κ) * R := hw.2
  have hpw0 : 0 ≤ packetWeight ξ (xd x) := tsum_nonneg fun j => by positivity
  have hQ' : max C 0 * (C₂ * Q ^ (-κ) * R) < 1 := hQ₀ Q hQ
  calc (1 + t) ^ ξ * |U.hp x t| ≤ C * packetWeight ξ (xd x) := hbnd t ht
    _ ≤ max C 0 * packetWeight ξ (xd x) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpw0
    _ ≤ max C 0 * (C₂ * Q ^ (-κ) * R) := mul_le_mul_of_nonneg_left hpw (le_max_right _ _)
    _ ≤ 1 := hQ'.le

theorem dNew_neg (U : Setup) {ξ Q : ℝ} (hQ : 0 < Q) (hb0 : 0 < U.b) (hb1 : U.b < 1 / 2)
    {ι : Type*} (σ : Scheme U.d Q U.gp.D.k ι) (x : ℕ ⊕ ℤ → ℝ) (j : ℤ) :
    U.dNew ξ σ x (-j) = U.dNew ξ σ x j := by
  have ht : tDy (-j) = tDy j := by
    unfold tDy
    rw [abs_neg]
  unfold Setup.dNew
  rw [ht]
  congr 1
  refine Finset.sum_congr rfl fun il _ => ?_
  rw [excessU_neg (E := U.blk ξ σ x il.1 il.2) hQ hb0 hb1
    (fun s => blockE_conj (fun n => ba_conj _ _ _ _ _ _ _ _ n) (fun y => bv_conj _ _ _ _ _ _ _ y) s)
    j]

theorem fixed_exists (U : Setup) (hd : 3 < U.d) (hb : max (1 / U.d) (1 / (2 * (U.d - 2))) < U.b)
    (hb' : U.b < 1 / 2) (hcW : 0 < U.cW) (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1)
    {ξ κ η C₂ Q : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξη : ξ < 2 * η) (hC₂ : 0 ≤ C₂)
    (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) (hinit : InitAdm U.gp.D (pstar Q))
    (hlev : LevelAdm U.gp.D (pstar Q))
    (hinner : InnerOK U ξ (jS U.gp (by linarith) hQ h2 hinit hlev))
    (hin : ∀ x ∈ kJ U.b U.cW U.ϑ Q κ η C₂, U.InputOK ξ Q x)
    (hcost : ∀ x ∈ kJ U.b U.cW U.ϑ Q κ η C₂, ∀ m : ℕ,
      ∑ j ∈ rngT m, U.dNew ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x j ≤ capT κ η C₂ Q m) :
    ∃ x ∈ kJ U.b U.cW U.ϑ Q κ η C₂, U.Φ ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x = x := by
  set σ := jS U.gp (by linarith) hQ h2 hinit hlev with hσ
  set K := kJ U.b U.cW U.ϑ Q κ η C₂ with hK
  have hd1 : 1 ≤ U.d := by linarith
  have hd0 : 0 < U.d := by linarith
  have hb0 : 0 < U.b :=
    lt_of_le_of_lt (le_trans (one_div_pos.mpr hd0).le (le_max_left _ _)) hb
  have hQ1 : 1 < Q := one_lt_of_pstar hQ h2
  have hcoef : ∀ x ∈ K, ∀ p, p.Prime → |xb x p| ≤ 1 :=
    fun x hx p hp => kJ_coeff_le hb0.le hcW.le hQ1.le hx p hp
  obtain ⟨hIn1, KL, hKL⟩ := hinner
  have hfc : ∀ x ∈ K, Continuous (U.f ξ σ x) := fun x hx => (hIn1 x (hin x hx)).2.2.1.1
  have hhc : ∀ x ∈ K, ContinuousOn (U.hp x) (Ici 0) := fun x hx => (hin x hx).2.2.2.2.2.1
  have hsR : 0 < sR U.b Q := Real.rpow_pos_of_pos hQ _
  have hGsub : ∀ x x' t, 0 ≤ t → U.G Q x t - U.G Q x' t = sR U.b Q * (U.hp x t - U.hp x' t) := by
    intro x x' t ht
    simp only [Setup.G, gDen, Setup.hp, ht, ↓reduceIte]
    ring
  have hfclose : ∀ x₀ ∈ K, ∀ η' : ℝ, 0 < η' →
      ∀ᶠ x in 𝓝[K] x₀, ∀ t, 0 ≤ t → |U.f ξ σ x t - U.f ξ σ x₀ t| ≤ η' := by
    intro x₀ hx₀ η' hη'
    have hδ : 0 < η' / (2 * (|KL| + 1)) := div_pos hη' (by positivity)
    filter_upwards [hp_close U hd hcW hϑ0 hϑ1 hξ hξ1 hξη hC₂ hQ hx₀ hδ,
      cMeas_close hξ hcoef hx₀ hδ, self_mem_nhdsWithin] with x hh1 hh2 hxK t ht
    have h3 := hKL x x₀ (hin x hxK) (hin x₀ hx₀) _ _ hh1 hh2 t ht
    have hw : 1 ≤ (1 + t) ^ ξ := Real.one_le_rpow (by linarith) hξ.le
    calc |U.f ξ σ x t - U.f ξ σ x₀ t| ≤ (1 + t) ^ ξ * |U.f ξ σ x t - U.f ξ σ x₀ t| :=
          le_mul_of_one_le_left (abs_nonneg _) hw
      _ ≤ KL * (η' / (2 * (|KL| + 1)) + η' / (2 * (|KL| + 1))) := h3
      _ ≤ |KL| * (η' / (2 * (|KL| + 1)) + η' / (2 * (|KL| + 1))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (add_pos hδ hδ).le
      _ ≤ η' := small_mul (abs_nonneg _) hη'.le
  have hnear : ∀ x₀ ∈ K, ∀ S : Finset ℕ, ∀ η' : ℝ, 0 < η' → ∀ᶠ x in 𝓝[K] x₀,
      ContinuousOn (fun t => (U.f ξ σ x t + U.G Q x t) - (U.f ξ σ x₀ t + U.G Q x₀ t)) (Ici 0) ∧
      (∀ t, 0 ≤ t → |(U.f ξ σ x t + U.G Q x t) - (U.f ξ σ x₀ t + U.G Q x₀ t)| ≤ η') ∧
      ∀ n ∈ S, |cMeas (xb x) n - cMeas (xb x₀) n| ≤ η' := by
    intro x₀ hx₀ S η' hη'
    have hs1 : 0 < 1 + sR U.b Q := by linarith
    have hδ : 0 < η' / (1 + sR U.b Q) := div_pos hη' hs1
    filter_upwards [self_mem_nhdsWithin, hfclose x₀ hx₀ _ hδ,
      hp_close U hd hcW hϑ0 hϑ1 hξ hξ1 hξη hC₂ hQ hx₀ hδ, cMeas_close_fin S hη']
      with x hxK hf hh he
    have heq' : ∀ t, 0 ≤ t → (U.f ξ σ x t + U.G Q x t) - (U.f ξ σ x₀ t + U.G Q x₀ t) =
        (U.f ξ σ x t - U.f ξ σ x₀ t) + sR U.b Q * (U.hp x t - U.hp x₀ t) := by
      intro t ht
      have := hGsub x x₀ t ht
      linarith
    refine ⟨?_, fun t ht => ?_, he⟩
    · refine ContinuousOn.congr ?_ (fun t ht => heq' t ht)
      exact ((hfc x hxK).sub (hfc x₀ hx₀)).continuousOn.add
        (continuousOn_const.mul ((hhc x hxK).sub (hhc x₀ hx₀)))
    · rw [heq' t ht]
      have hw : 1 ≤ (1 + t) ^ ξ := Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ t from ht]) hξ.le
      have h1 := hf t ht
      have h2' : |U.hp x t - U.hp x₀ t| ≤ η' / (1 + sR U.b Q) :=
        le_trans (le_mul_of_one_le_left (abs_nonneg _) hw) (hh t ht)
      calc |(U.f ξ σ x t - U.f ξ σ x₀ t) + sR U.b Q * (U.hp x t - U.hp x₀ t)| ≤
            |U.f ξ σ x t - U.f ξ σ x₀ t| + sR U.b Q * |U.hp x t - U.hp x₀ t| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_of_pos hsR]
        _ ≤ η' / (1 + sR U.b Q) + sR U.b Q * (η' / (1 + sR U.b Q)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2' hsR.le)
        _ = η' := by rw [← one_add_mul, mul_div_assoc', mul_div_cancel_left₀ η' hs1.ne']
  have hbcont : ∀ p, ContinuousOn (fun x => U.bNew ξ σ x p) K := by
    intro p
    by_cases hp : goodP Q p
    · obtain ⟨i, hi⟩ := σ.cover p (by exact_mod_cast hp.1.pos)
      have hpa : p ∈ atoms (σ.cell i) := (mem_atoms (σ.good i).a_nonneg (σ.b_nonneg i)).mpr hi
      obtain ⟨A, hA0, hA⟩ := dcell_close (k := U.gp.D.k) hd1 hQ (σ.cell i) (σ.good i).a_nonneg p
      have e : ∀ x, U.bNew ξ σ x p = if p ∈ (σ.cell i).S then
          Dcell U.d Q U.gp.D.k (σ.cell i) (fun s => U.f ξ σ x s + U.G Q x s)
            (fun n => -cMeas (xb x) n) p else 0 := by
        intro x
        unfold Setup.bNew
        rw [ite_eq_left hp]
        exact Scheme.Dr_eq hpa
      intro x₀ hx₀
      refine contWithin_of_close (hnear x₀ hx₀ (atoms (σ.cell i))) (A := A) ?_
      rintro η' hη' x ⟨hc, hg, he⟩
      rw [e x, e x₀]
      split_ifs
      · refine hA _ _ _ _ η' hc hg fun n hn => ?_
        show |-cMeas (xb x) n - -cMeas (xb x₀) n| ≤ η'
        rw [neg_sub_neg, abs_sub_comm]
        exact he n hn
      · rw [sub_self, abs_zero]
        exact mul_nonneg hA0 hη'.le
    · have e : ∀ x, U.bNew ξ σ x p = 0 := fun x => by
        unfold Setup.bNew
        exact ite_eq_right hp
      simp only [e]
      exact continuousOn_const
  have hex : ∀ (i : ℕ) (l : Fin (U.gp.D.M + 1)) (j : ℤ),
      ContinuousOn (fun x => excessU Q U.d U.cW U.ϑ U.b (U.blk ξ σ x i l) j) K := by
    intro i l j x₀ hx₀
    obtain ⟨c, hc⟩ := mInv_bound (by linarith : 2 < U.d) hcW hϑ0 hϑ1 hQ hb0 hb' j
    obtain ⟨S, A, hA0, hA⟩ := blk_close (D := U.gp.D) (i₀ := i0 Q) hd1 hQ i l
    refine contWithin_of_close (hnear x₀ hx₀ S) (A := max c 0 * A) ?_
    rintro η' hη' x ⟨hcn, hg, he⟩
    have hcL : ContinuousOn (fun t => U.gL ξ σ x t - U.gL ξ σ x₀ t) (Ici 0) := by
      refine hcn.neg.congr fun t _ => ?_
      simp only [Setup.gL, Pi.neg_apply]
      ring
    have hgL : ∀ t, 0 ≤ t → |U.gL ξ σ x t - U.gL ξ σ x₀ t| ≤ η' := by
      intro t ht
      rw [show U.gL ξ σ x t - U.gL ξ σ x₀ t =
          -((U.f ξ σ x t + U.G Q x t) - (U.f ξ σ x₀ t + U.G Q x₀ t)) by
            simp only [Setup.gL]; ring, abs_neg]
      exact hg t ht
    have hE : ∀ s ∈ kBox U.b j, ‖U.blk ξ σ x i l s - U.blk ξ σ x₀ i l s‖ ≤ A * η' :=
      fun s hs => hA _ _ _ _ η' hcL hgL he s (by obtain ⟨h1, -, -⟩ := hs; linarith)
    have := excess_close (c := max c 0) (by linarith : U.b ≤ 1 - U.b)
      (fun s hs => (hc s hs).trans (le_max_left _ _)) hE
    rw [← mul_assoc] at this
    exact this
  have hdcont : ∀ j, ContinuousOn (fun x => U.dNew ξ σ x j) K := by
    intro j
    show ContinuousOn (fun x => 16 * ∑ il ∈ incl U.gp.D U.gp.η0 (i0 Q) (tDy j),
      max 0 (excessU Q U.d U.cW U.ϑ U.b (U.blk ξ σ x il.1 il.2) j -
        thT (cOne U.gp.D U.gp.η0) (tDy j))) K
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun il _ =>
      ContinuousOn.sup continuousOn_const ((hex il.1 il.2 j).sub continuousOn_const))
  have hmaps : ∀ x ∈ K, U.Φ ξ σ x ∈ K := by
    intro x hx
    show U.Φ ξ σ x ∈ jointK (goodP Q) (bndP U.b U.cW U.ϑ Q) rngT (capT κ η C₂ Q)
    refine ⟨fun n hn => ?_, fun n => ?_, fun j => ?_, fun j => ?_, fun i => ?_⟩
    · show U.bNew ξ σ x n = 0
      unfold Setup.bNew
      exact ite_eq_right hn
    · show |U.bNew ξ σ x n| ≤ bndP U.b U.cW U.ϑ Q n
      unfold Setup.bNew
      split_ifs with hn
      · exact (hIn1 x (hin x hx)).2.2.2 n hn
      · rw [abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hQ.le _) (Real.exp_pos _).le
    · show U.dNew ξ σ x (-j) = U.dNew ξ σ x j
      exact dNew_neg U hQ hb0 hb' σ x j
    · show 0 ≤ U.dNew ξ σ x j
      unfold Setup.dNew
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    · exact hcost x hx i
  have hcont : ∀ k, ContinuousOn (fun x => U.Φ ξ σ x k) K := by
    intro k
    rcases k with p | j
    · exact hbcont p
    · exact hdcont j
  let Φ' : K → K := fun x => ⟨U.Φ ξ σ x.1, hmaps x.1 x.2⟩
  have hΦ' : Continuous Φ' :=
    (continuous_pi fun k => (hcont k).domRestrict).subtype_mk _
  obtain ⟨x, hx⟩ := jointK_fixed (good := goodP Q) (bnd := bndP U.b U.cW U.ϑ Q) (rng := rngT)
    (cap := capT κ η C₂ Q) (fun n => mul_nonneg (Real.rpow_nonneg hQ.le _) (Real.exp_pos _).le)
    (fun i => mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg hQ.le _))
      (Real.rpow_nonneg (by positivity) _))
    (fun j => ⟨tDy j, mem_rngT_tDy j⟩) Φ' hΦ'
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

end Selberg.RadialEuler
