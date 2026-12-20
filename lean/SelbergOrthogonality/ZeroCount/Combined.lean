module

public import Theorems.Riemann
public import SelbergOrthogonality.ZeroCount.PrimMain
public import SelbergOrthogonality.ZeroCount.LawMain
public import SelbergOrthogonality.ZeroCount.MeanMain
public import SelbergOrthogonality.ZeroCount.YZero
public import SelbergOrthogonality.ZeroCount.Profile
public import SelbergOrthogonality.RadialEuler.JointFixed

@[expose] public section

noncomputable section

open Complex Filter Topology Set Asymptotics MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem spec_le_one (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 1 ≤ Q) (hb : 0 ≤ b) :
    ∀ n, ‖X.F n‖ ≤ 1 := by
  intro n
  rcases n with _ | _ | n
  · simp
  · rw [hspec.selberg.1.1]; simp
  · exact (hspec.coeff_le (n + 2) (by omega)).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith))

theorem spec_poly (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) :
    ∃ C > 0, ∃ k : ℕ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → ‖X.g z‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨A, g', h'⟩ := hspec.selberg.2.1
  have hid : g' = X.g := eq_of_series hspec.lfun.1 h'.entire hspec.lfun.2.1
    fun s hs => by simpa using h'.series s hs
  obtain ⟨C, hC, k, hb⟩ := h'.regularized_polynomial_on_strip hspec.selberg.1.1 (1 / 2) 2
  rw [hid] at hb
  exact ⟨C, hC, k, hb⟩

theorem spec_law (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hd : 3 < d) (hQ : 1 ≤ Q) (hb : 0 ≤ b) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hη : 0 < η) :
    PrimitiveFunction X.F ∧ ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (fun T => badZeroCount d X.Λ (e T) T) =o[atTop] fun T => T * Real.log T := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  obtain ⟨⟨hS, hent, hdeg, hfe, hreal, hcm⟩, ⟨hg, hgs, -⟩⟩ := And.intro hspec.selberg hspec.lfun
  have ha0 : X.F 0 = 0 := ArithmeticFunction.map_zero
  have ha1 : X.F 1 = 1 := hS.1
  have ha := spec_le_one hspec hQ hb
  have hgs' : ∀ s : ℂ, 1 < s.re → LSeries X.F s = X.g s := fun s hs => (hgs s hs).LSeries_eq
  have hSc : sConst b Q ≠ 0 := by
    unfold sConst
    exact_mod_cast (Real.rpow_pos_of_pos hQ0 _).ne'
  obtain ⟨r₀, hr₀, hr₀d, hH⟩ := mean_hH hspec hlv hd hQ0 hcW hϑ0 hϑ1 hη
  have hr1 : r₀ < 1 / d := by
    refine hr₀d.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hd0]
    linarith
  have hr3 : r₀ ≤ 1 / 3 := by
    refine hr₀d.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hσ0 : (0 : ℝ) ≤ 1 - 1 / d := by
    have : 1 / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hσ1 : 1 - 1 / d ≤ (1 : ℝ) := by
    have : 0 < 1 / d := by positivity
    linarith
  have hY := small_add
    (zero_small (D := d / 2) (ϑ := ϑ) (by linarith) hcW.le hspec.heights_mem hσ0 hσ1 hr3)
    (packet_small hη hspec.dd_nonneg hspec.sumd hσ0 hσ1 hr3)
  have hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 → X.g s =
      sConst b Q * mMain Q (d / 2) cW ϑ s *
        (1 + (zZero (d / 2) cW ϑ X.k₀ X.ys s + zPacket X.dd s)) +
      (eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s + xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s)) :=
    fun s h0 h1 => by rw [hspec.decomp s h0 h1]; ring
  have hHr := hH r₀ hr₀ le_rfl
  have hloc := hloc_main (Y := fun s => zZero (d / 2) cW ϑ X.k₀ X.ys s + zPacket X.dd s)
    (H := fun s => eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s +
      xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s))
    hd hQ0 hcW hϑ0 hϑ1 hSc hr₀ hr1 ha0 ha1 hcm.2 ha hfe.1 hfe.2.1 hg hgs' hdec hY hHr
  refine ⟨primitive_main hd hQ0 hS hent hdeg hfe hg hgs hreal hcm ha
    (fun t => fun h0 => by have := (hspec.critical t).2; rw [h0] at this; simp at this) hloc, ?_⟩
  exact zero_law_main (Y := fun s => zZero (d / 2) cW ϑ X.k₀ X.ys s + zPacket X.dd s)
    (H := fun s => eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s +
      xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s))
    hd hQ0 hcW hϑ0 hϑ1 hSc hr₀ hr1 ha0 ha1 hcm.2 ha hreal hfe.1 hfe.2.1 hfe.2.2 hg hgs'
    (spec_poly hspec) hdec hY hHr

theorem combined_of_chosen
    (hch : ∀ c ϑ : ℝ, 0 < c → 0 < ϑ → ϑ < 1 → ∀ d : ℝ, 3 < d → ∀ b : ℝ,
      max (1 / d) (1 / (2 * (d - 2))) < b → b < 1 / 2 →
      ∀ (κ η C₂ Cls : ℝ) (K : ℝ → ℝ) (lv : JointLevels), 0 < κ → 0 < η → LevelProps d b lv →
      ∃ Q₁ : ℝ, ∀ Q : ℝ, Q₁ ≤ Q → ∀ X : JointData lv.L, JointSpec d b c ϑ Q κ η C₂ Cls K lv X →
        ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop,
          T ^ (γ - δ) ≤ ((simpleNear X.g (1 - γ / d) δ T).ncard : ℝ)) :
    CombinedTheorem fun _ => True := by
  intro c ϑ hc hϑ hϑ1 d hd b hb1 hb2
  have hb0 : 0 ≤ b := by
    have hd0 : 0 < d := by linarith
    have : 0 < 1 / d := by positivity
    linarith [le_max_left (1 / d) (1 / (2 * (d - 2)))]
  obtain ⟨κ, η, C₂, Cls, hκ, hη, K, lv, hlv, Q₀, hQ₀⟩ :=
    joint_fixed Theorems.riemannHypothesis hd hb1 hb2 hc hϑ hϑ1
  obtain ⟨Q₁, hQ₁⟩ := hch c ϑ hc hϑ hϑ1 d hd b hb1 hb2 κ η C₂ Cls K lv hκ hη hlv
  refine ⟨max (max Q₀ Q₁) 1, fun Q hQ => ?_⟩
  have hQ0 : Q₀ ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hQ1 : Q₁ ≤ Q := (le_max_right _ _).trans ((le_max_left _ _).trans hQ)
  have hQ' : 1 ≤ Q := (le_max_right _ _).trans hQ
  obtain ⟨X, hspec⟩ := hQ₀ Q hQ0
  obtain ⟨hS, hent, hdeg, hfe, hreal, hcm⟩ := hspec.selberg
  obtain ⟨hg, hgs, -⟩ := hspec.lfun
  obtain ⟨hprim, hbad⟩ := spec_law hspec hlv hd hQ' hb0 hc hϑ hϑ1 hη
  refine ⟨X.F, X.g, X.Λ, hprim, hent, hdeg, hfe, hg, hgs, hreal, hcm, fun p hp => ?_,
    hspec.no_zero, hspec.critical, hbad, profile_of hS hd hdeg hg hgs (hQ₁ Q hQ1 X hspec), trivial⟩
  refine (hspec.coeff_prime p hp).trans ?_
  have hw : wDecay c ϑ p = weightW c ϑ p := by
    unfold wDecay weightW aDecay
    rw [neg_mul]
  rw [← hw]
  have h1 : Q ^ (-(b / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ' (by linarith)
  have h0 : 0 ≤ wDecay c ϑ p := (Real.exp_pos _).le
  nlinarith

end Selberg.ZeroCount
