module

public import SelbergOrthogonality.TwistDirichletGrowth
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section
open Real Complex Filter Set Metric Finset MeasureTheory
open scoped Classical Topology

namespace Selberg

theorem twist_exists_normalized_log {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hzero : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0) :
    ∃ l : ℂ → ℂ, l 0 = 0 ∧
      (∀ z ∈ ball (0:ℂ) R, HasDerivAt l (deriv g z/g z) z) ∧
      ∀ z ∈ ball (0:ℂ) R, (l z).re = Real.log ‖g z‖-Real.log ‖g 0‖ := by
  have h₀ : (0:ℂ) ∈ ball 0 R := mem_ball_self hR
  have : ContractibleSpace (ball (0:ℂ) R) := (convex_ball _ _).contractibleSpace ⟨0,h₀⟩
  have hsC : IsSimplyConnected (ball (0:ℂ) R) := inferInstanceAs (SimplyConnectedSpace _)
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsC isOpen_ball
    hg.continuousOn (by rintro ⟨z,hz,hz'⟩; exact hzero z hz hz')
  refine ⟨fun z => f z-f 0,sub_self _,?_,?_⟩
  · intro z hz
    have hfz := hf.continuousAt (isOpen_ball.mem_nhds hz)
    have hgz := (hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hn : ∀ᶠ w in 𝓝 z, -(Real.pi) < (f w-f z).im ∧ (f w-f z).im < Real.pi := by
      have hg' : ContinuousAt (fun w => f w-f z) z := hfz.sub continuousAt_const
      have hh : ContinuousAt (fun w => (f w-f z).im) z := Complex.continuous_im.continuousAt.comp hg'
      have hcont := hh.tendsto
      have hn := hcont (Ioo_mem_nhds (show -Real.pi < (f z-f z).im by simp [Real.pi_pos])
        (show (f z-f z).im < Real.pi by simp [Real.pi_pos]))
      exact hn
    have heq : (fun w => f z+Complex.log (g w/g z)) =ᶠ[𝓝 z] f := by
      filter_upwards [hn,isOpen_ball.mem_nhds hz] with w hw hwR
      have hwE : Complex.exp (f w-f z) = g w/g z := by
        rw [Complex.exp_sub,show Complex.exp (f w) = g w from he hwR,
          show Complex.exp (f z) = g z from he hz]
      rw [← hwE,Complex.log_exp hw.1 hw.2.le,add_sub_cancel]
    have hD := (hgz.hasDerivAt.div_const (g z)).clog
      (show g z/g z ∈ Complex.slitPlane by rw [div_self (hzero z hz)]; exact Complex.one_mem_slitPlane)
    have hF := (hD.const_add (f z)).congr_of_eventuallyEq heq.symm
    rw [div_self (hzero z hz),div_one] at hF
    exact hF.sub_const (f 0)
  · intro z hz
    have he' (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : (f w).re = Real.log ‖g w‖ := by
      have hF := congrArg norm (he hw)
      change ‖Complex.exp (f w)‖ = ‖g w‖ at hF
      rw [Complex.norm_exp] at hF
      rw [← hF,Real.log_exp]
    rw [Complex.sub_re,he' z hz,he' 0 h₀]

theorem twist_logDerivative_bound {R r ρ M : ℝ} (hR : 0 < R) (hr : r < R)
    (hρ : 0 < ρ) (hM : 0 < M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hzero : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0)
    (hm : ∀ z ∈ ball (0:ℂ) R, Real.log ‖g z‖-Real.log ‖g 0‖ ≤ M)
    {z : ℂ} (hz : ‖z‖+ρ ≤ r) :
    ‖deriv g z/g z‖ ≤ (4*M*r/(R-r))/ρ := by
  obtain ⟨l,hl,hd,hRe⟩ := twist_exists_normalized_log hR hg hzero
  have hd' : DifferentiableOn ℂ l (ball 0 R) := fun w hw => (hd w hw).differentiableAt.differentiableWithinAt
  have hm' : MapsTo l (ball 0 R) {z | z.re ≤ M} := fun w hw => by
    change (l w).re ≤ M
    rw [hRe w hw]
    exact hm w hw
  have hb (w : ℂ) (hw : ‖w‖ ≤ r) : ‖l w‖ ≤ 2*M*r/(R-r) := by
    have hwR := mem_ball_zero_iff.mpr (hw.trans_lt hr)
    apply (Complex.borelCaratheodory_zero hM hd' hm' hR hwR hl).trans
    gcongr
    exact mul_nonneg (by positivity) (le_trans (norm_nonneg w) hw)
  have hzs : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have hzr : ‖l z‖ ≤ 2*M*r/(R-r) := hb z (by linarith)
  have hIncl (w : ℂ) (hw : w ∈ ball z ρ) : ‖w‖ ≤ r := by
    have he : ‖w-z‖ < ρ := by rw [← dist_eq_norm]; exact mem_ball.mp hw
    exact (norm_le_norm_sub_add w z).trans (by linarith)
  have hMaps : MapsTo l (ball z ρ) (closedBall (l z) (4*M*r/(R-r))) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hb w (hIncl w hw)) hzr).trans_eq (by ring))
  have hD := Complex.norm_deriv_le_div_of_mapsTo_ball
    (hd'.mono (fun w hw => mem_ball_zero_iff.mpr ((hIncl w hw).trans_lt hr))) hMaps hρ
  rwa [(hd z hzs).deriv] at hD

theorem twistRpowTail_two_le :
    (∑' n : ℕ, ((n+2:ℕ):ℝ)^(-2:ℝ)) ≤ 3/4 := by
  let f (n : ℕ) := ((n+2:ℕ):ℝ)^(-2:ℝ)
  have hs : Summable f := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have ha : AntitoneOn (fun x : ℝ => x^(-2:ℝ)) (Ici ((2:ℕ):ℝ)) :=
    fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<(2:ℕ)).trans_le hx) h (by norm_num)
  have hi : IntegrableOn (fun x : ℝ => x^(-2:ℝ)) (Ioi ((2:ℕ):ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have ht := AntitoneOn.tsum_comp_add_le_integral 2 ha hi
    (fun x hx => Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ (2:ℕ)).trans (mem_Ioi.mp hx).le) _)
  have he : (∫ x in Ioi ((2:ℕ):ℝ), x^(-2:ℝ)) = 1/2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num)]
    norm_num [Real.rpow_neg_one]
  change ∑' n : ℕ, f n ≤ _
  rw [hs.tsum_eq_zero_add]
  have h₂ : f 0 = 1/4 := by norm_num [f,Real.rpow_neg,Real.rpow_two]
  rw [h₂,show (3/4:ℝ) = 1/4+1/2 by norm_num]
  apply add_le_add le_rfl
  simpa only [f,show ∀ n : ℕ, n+1+2 = n+2+1 from fun _ => by omega,he] using ht

theorem twistDirichletL_center_lower {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : s.re = 2) : 1/4 ≤ ‖χ.LFunction s‖ := by
  have hs' : 1 < s.re := by rw [hs]; norm_num
  rw [χ.LFunction_eq_LSeries hs']
  let f := LSeries.term (fun n : ℕ => χ n) s
  have hsum : Summable f := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs'
  have htail : Summable (fun n : ℕ => f (n+2)) := (summable_nat_add_iff 2).mpr hsum
  have h₀ : ∑ n ∈ range 2, f n = 1 := by simp [f,sum_range_succ]
  have hnorm (n : ℕ) : ‖f (n+2)‖ ≤ ((n+2:ℕ):ℝ)^(-2:ℝ) := by
    unfold f
    rw [LSeries.norm_term_eq,ite_eq_right (by omega : n+2 ≠ 0),hs,Real.rpow_neg (Nat.cast_nonneg _)]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp : Summable (fun n : ℕ => ((n+2:ℕ):ℝ)^(-2:ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hc := (norm_tsum_le_tsum_norm htail.norm).trans
    ((Summable.tsum_le_tsum hnorm htail.norm hp).trans twistRpowTail_two_le)
  change 1/4 ≤ ‖∑' n : ℕ, f n‖
  rw [← hsum.sum_add_tsum_nat_add 2,h₀]
  have hh := norm_sub_le (1+(∑' n : ℕ, f (n+2))) (∑' n : ℕ, f (n+2))
  rw [add_sub_cancel_right] at hh
  linarith [show ‖(1:ℂ)‖ = 1 from norm_one]

end Selberg
