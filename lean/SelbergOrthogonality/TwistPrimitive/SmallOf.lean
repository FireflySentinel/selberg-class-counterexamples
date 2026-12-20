module

public import SelbergOrthogonality.TwistPrimitive.DegTwo
public import SelbergOrthogonality.TwistPrimitive.MovingBasic
public import SelbergOrthogonality.GlobalLog
public import SelbergOrthogonality.SmallDegree
public import SelbergOrthogonality.ZeroCount.RvMXi

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory

namespace Selberg.Explicit

theorem smallAt_of {ι : Type*} {F : (ι → ℝ) → Coeff} {γ : (ι → ℝ) → ℤ → ℝ} {A : Archimedean}
    {g : (ι → ℝ) → ℂ → ℂ} {Mz : ℂ → ℂ} {y : ι → ℝ}
    {aM : Coeff} {AM : Archimedean} {mM : ℕ} {gM : ℂ → ℂ}
    (hF : SelbergClass (F y)) (hFc : Continuation (F y) A 0 (g y))
    (hfix : ∀ s, (∀ n, s ≠ ((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) →
      analyticOrderAt (xi A 0 (g y)) s = analyticOrderAt Mz s)
    (hMd : Differentiable ℂ Mz) (hMline : ∀ s, Mz s = 0 → s.re = 1 / 2)
    (hM : Continuation aM AM mM gM) (hME : GlobalEuler aM) (hM1 : aM 1 = 1)
    (hMo : ∀ s, analyticOrderAt (xi AM mM gM) s = analyticOrderAt Mz s)
    (hMdeg : AM.degree = 2)
    (hnot : ∀ c : Coeff, SelbergClass c → F y ≠ aM * c)
    (hone : ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
      SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
      F y = b * c → c ≠ 1 → Ab.degree = 1 → False)
    (hgap : ∀ (b : Coeff) (A : Archimedean) (m : ℕ) (g : ℂ → ℂ),
      SelbergClass b → Continuation b A m g → 1 < A.degree → A.degree < 2 → False) :
    SmallAt F γ Mz 2 y := by
  intro b c Ab Ac mb mc gb gc hSb hSc hb hc hbc hb1 hc1 hdeg
  rcases lt_or_ge Ab.degree 1 with h1 | h1
  · exact absurd (hb.unit_of_zero_degree ((member_iff_selbergClass b).mpr hSb)
      (hb.degree_zero hSb.1 h1)) hb1
  rcases h1.lt_or_eq with h1 | h1
  swap
  · exact (hone b c Ab Ac mb mc gb gc hSb hSc hb hc hbc hc1 h1.symm).elim
  rcases hdeg.lt_or_eq with h2 | h2
  · exact (hgap b Ab mb gb hSb hb h1 h2).elim
  by_contra hneg
  push Not at hneg
  have hEb := hSb.2.2.1
  have hnat : ∀ s, analyticOrderNatAt (xi AM mM gM) s = analyticOrderNatAt Mz s := fun s => by
    unfold analyticOrderNatAt
    rw [hMo s]
  have hfixN : ∀ s, (∀ n, s ≠ ((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) →
      analyticOrderNatAt (xi A 0 (g y)) s = analyticOrderNatAt Mz s := fun s hs => by
    unfold analyticOrderNatAt
    rw [hfix s hs]
  have hMl : ∀ s, xi AM mM gM s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2 := fun s hs _ _ => by
    have h := ((xi_differentiable hM).analyticAt s).analyticOrderAt_ne_zero.2 hs
    rw [hMo s] at h
    exact hMline s ((hMd.analyticAt s).analyticOrderAt_ne_zero.1 h)
  have hbl : ∀ s, xi Ab mb gb s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2 := fun s hs hc0 h1' => by
    have hz := zero_of_factor hFc hb hc hbc hEb hs hc0 h1'
    by_cases hm : ∃ n, s = ((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I
    · obtain ⟨n, rfl⟩ := hm
      simp
    · push Not at hm
      have h := ((xi_differentiable hFc).analyticAt s).analyticOrderAt_ne_zero.2 hz
      rw [hfix s hm] at h
      exact hMline s ((hMd.analyticAt s).analyticOrderAt_ne_zero.1 h)
  have hw : ∀ W₀ : ℝ, ∃ W, W₀ ≤ W ∧ ∀ t : ℝ, |t - W ^ 4| ≤ W ^ 2 / 4 →
      analyticOrderNatAt (xi Ab mb gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≤
        analyticOrderNatAt (xi AM mM gM) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    intro W₀
    obtain ⟨W, hW0, hW⟩ := hneg W₀
    refine ⟨W, hW0, fun t ht => ?_⟩
    set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I with hsdef
    have hs0 : 0 < s.re := by simp [hsdef]
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg Complex.re h
      simp [hsdef] at this
    rw [hnat s]
    by_cases hm : ∃ n, s = ((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I
    · obtain ⟨n, hn⟩ := hm
      have htn : t = γ y n := by
        have := congrArg Complex.im hn
        simpa [hsdef] using this
      have hxe : analyticOrderNatAt (xi Ab mb gb) s = analyticOrderNatAt gb s := by
        unfold analyticOrderNatAt
        rw [order_xi_eq hb hs0]
      rw [hxe]
      by_contra hlt
      push Not at hlt
      rw [hn] at hlt
      have := hW n hlt
      rw [← htn] at this
      linarith
    · push Not at hm
      have hsplit := label_add hFc hb hc hbc hs0 hs1 (ZeroCount.xi_order_ne_top hFc hF.2.2.1 s)
      rw [← hfixN s hm]
      omega
  have hbeq := deg_two hM hME hMl (hM.xi_summ hM1 hME) hb hEb hbl
    (hb.xi_summ hSb.1 hEb) (h2.trans hMdeg.symm) hw
  rw [hbeq] at hbc
  exact hnot c hSc hbc

end Selberg.Explicit
