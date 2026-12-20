module

public import SelbergOrthogonality.Artin.MovingRH
public import SelbergOrthogonality.DegreeOne.TwistPole
public import SelbergOrthogonality.DegreeOne.QuotPeriodic
public import SelbergOrthogonality.DegreeOne.DirFactor
public import SelbergOrthogonality.DegreeOne.Character
public import SelbergOrthogonality.DegreeOne.DirZeros

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection Reflection.Data DegreeOne

theorem mul_apply_prime (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f 1 * g p + f p * g 1 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos]

theorem mult_of_euler {b : Coeff} (hr : Ramanujan b) (he : GlobalEuler b) :
    b.IsMultiplicative := by
  obtain ⟨θ, C, β, hθ, hC, hβ, he⟩ := he
  rw [← complete_eq_of_global hr hθ hC hβ he]
  exact complete_mult _

theorem degree_one_char {b : Coeff} (hb : SelbergClass b) {Ab : Archimedean} {mb : ℕ}
    {gb : ℂ → ℂ} (hB : Continuation b Ab mb gb) (hdeg : Ab.degree = 1)
    (hBr : ∀ j, (Ab.shift j).im = 0) :
    ∃ N : ℕ, ∃ ψ : DirichletCharacter ℂ (N + 1),
      ∀ n : ℕ, 0 < n → n.Coprime (N + 1) → b n = ψ n := by
  obtain ⟨Q, hQ, hper⟩ := periodic_of_degree_one hb.1 hB hdeg hBr
  obtain ⟨N, rfl⟩ : ∃ N, Q = N + 1 := ⟨Q - 1, by omega⟩
  obtain ⟨ψ, hψ⟩ := exists_char_of_periodic (mult_of_euler hb.2.1 hb.2.2.1) hQ hper
  exact ⟨N, ψ, hψ⟩

open Classical in
theorem artin_no_deg_one : ArtinNoDegOne := by
  intro d hd L hL A hS hκ χ M v hMd hMg hM1 hv hfe hMz _ hmov havoid
  obtain ⟨R, hR⟩ := havoid {t : ℝ | ∃ N : ℕ, ∃ ψ : DirichletCharacter ℂ (N + 1),
    DirichletCharacter.LFunction ψ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0}
    dirichlet_zeros_countable
  filter_upwards [hR] with y hy hcube b c Ab Ac mb mc gb gc hbS hcS hbC hcC hfac _ hdeg
  have hy' := hy hcube
  obtain ⟨-, -, hFC, hxi⟩ := hmov y
  have hLd : Differentiable ℂ ((A.solY hS hκ.le le_rfl y).Lam χ) :=
    (A.solY hS hκ.le le_rfl y).Lam_entire χ
  have hC0 : ((twC d L χ : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (twistGammaConstant_pos _ _ _).ne')
  have htwr : ∀ j, ((twArch d L χ).shift j).im = 0 := fun j => Complex.ofReal_im _
  have hz : ∀ s, Explicit.xi (twArch d L χ) 0
      (twG d L χ fun s => M s * (A.solY hS hκ.le le_rfl y).Lam χ s) s = 0 → s.re = 1 / 2 := by
    intro s hs
    rw [hxi s] at hs
    rcases mul_eq_zero.mp hs with h | h
    · exact absurd h hC0
    · rcases mul_eq_zero.mp h with h | h
      · exact hMz s h
      · exact (A.solY hS hκ.le le_rfl y).Lam_zero_re χ h
  have hBr : ∀ j, (Ab.shift j).im = 0 := fun j => shift_real_of_factor hFC hz htwr hbC hcC hfac j
  obtain ⟨N, ψ, hψ⟩ := degree_one_char hbS hbC hdeg hBr
  have hcomp := hecke_completed hMd hMg hM1 hv hfe
  have hHr : ∀ j, ((heckeArch χ v hv).shift j).im = 0 := fun _ => Complex.zero_im
  have hhtop : ZeroCount.htop (heckeArch χ v hv) = 0 := by
    unfold ZeroCount.htop
    simp [heckeArch]
  have hord : ∀ s : ℂ, max (max R (ZeroCount.htop (twArch d L χ))) 1 < s.im →
      analyticOrderAt gb s ≤ analyticOrderAt (twistFinitePart (heckeArch χ v hv) 2 M) s := by
    intro s hs
    have hs1 : 1 < s.im := (le_max_right _ _).trans_lt hs
    have hsR : R < s.im := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs
    have hsh : ZeroCount.htop (twArch d L χ) < s.im :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs
    have hne1 : s ≠ 1 := fun h => by
      have h2 : s.im = 0 := by rw [h]; rfl
      linarith
    have hav : (A.solY hS hκ.le le_rfl y).Lam χ s = 0 → gb s ≠ 0 := by
      intro hL0 hg0
      obtain ⟨n, hn⟩ := ((A.solY hS hκ.le le_rfl y).Lam_zero_iff χ s).mp hL0
      have him : s.im = (A.solY hS hκ.le le_rfl y).zeroOrd χ n := by
        rw [hn]
        simp
      apply hy' n (by rw [← him]; exact hsR)
      refine ⟨N, ψ, ?_⟩
      have ht : 1 / 2 < (A.solY hS hκ.le le_rfl y).zeroOrd χ n := by
        rw [← him]
        linarith
      refine zero_of_dirichlet hbS hbC ψ hψ ht ?_
      rw [← hn]
      exact hg0
    have h1 := ord_le_of_lam hFC hbC hcC hfac hC0 hxi hMd hLd hsh hne1 hav
    rw [← hcomp.ord s, ZeroCount.order_xi_im hcomp.cont (by rw [hhtop]; linarith)] at h1
    exact h1
  obtain ⟨binv, hbi, hbm, Q', hQ', hper⟩ := quotient_periodic (twist_artinL_one χ)
    (twist_artinL_euler χ).1 hcomp.cont hbS hbC (by rw [heckeArch_degree, hdeg]; norm_num)
    hHr hBr hord
  have hamul : (twist artinL χ).IsMultiplicative :=
    mult_of_euler (twist_artinL_euler χ).1 (twist_artinL_euler χ).2
  obtain ⟨N', rfl⟩ : ∃ N', Q' = N' + 1 := ⟨Q' - 1, by omega⟩
  obtain ⟨ψ', hψ'⟩ := exists_char_of_periodic (hamul.mul hbm) hQ' hper
  have hc'1 : (twist artinL χ * binv) 1 = 1 := (hamul.mul hbm).map_one
  have hab : b * (twist artinL χ * binv) = twist artinL χ := by
    rw [mul_left_comm, hbi, mul_one]
  have : NeZero ((N + 1) * (N' + 1)) := ⟨by positivity⟩
  exact artin_ne_sum hecke_completion χ ψ ψ' ((N + 1) * (N' + 1)) fun p hp hpN => by
    have hp1 : p.Coprime (N + 1) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpN (dvd_mul_of_dvd_left h _)
    have hp2 : p.Coprime (N' + 1) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpN (dvd_mul_of_dvd_right h _)
    rw [← hab, mul_apply_prime _ _ hp, hbS.1, hc'1, hψ p hp.pos hp1, hψ' p hp.pos hp2]
    ring

theorem twists_of_rankin (h : RankinSelbergInput) : Selberg.TwistsData :=
  twists_theorem h artin_no_deg_one

end Selberg.Artin
