module

public import SelbergOrthogonality.Positive.Assemble
public import SelbergOrthogonality.Positive.FtestId

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory ComplexConjugate
open scoped Topology

namespace Selberg.Positive

theorem summable_norm_rpow {B : ArithmeticFunction ℂ} {σ : ℝ}
    (h : LSeriesSummable (fun n => B n) σ) :
    Summable (fun n : ℕ => ‖B n‖ * (n : ℝ) ^ (-σ)) := by
  refine h.norm.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]

theorem symPart_core (hRH : _root_.RiemannHypothesis) {d ℓ e k N : ℕ}
    {δ ε₁ R₀ τ θ KA KB C CW : ℝ}
    (hd3 : 3 ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1 / 5) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 100)
    (hR₀ : 0 ≤ R₀) (hδθ : δ < θ / 2) (hδτ : δ < 3 * τ / 16) (hτ2 : τ < 1 / 2)
    (hτd : τ ≤ 1 / (2 * d)) (hτ0 : 0 ≤ τ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {Z : Finset ℂ} {v : ℕ → ℝ → Fin d → ℂ} {rad T : ℕ → ℝ}
    (hZc : ∀ z ∈ Z, conj z ∈ Z) (hfam : ∀ p, NearOne.TraceFam d (T p) (rad p) CW (v p))
    (hA : NearOne.AHyp d ℓ k N δ R₀ Z (fun p => v p 0))
    {Q : ℝ}
    (hLoc : LocH (fun p b => NearOne.Wv (v p) b) rad CW C θ (Q ^ (7/20 : ℝ)))
    {Rp : Polynomial ℝ} (hRp : Rp.degree < k) {u : ℕ → Fin JJ → ℝ}
    (hu : InBall (rhoB C θ (Q ^ (7/20 : ℝ))) u)
    (P : PK d (cAo d ℓ e (fun p => v p 0)) (ρAo d ℓ e k Z (fun p => v p 0) δ ε₁ R₀) ε₁ δ KA
      (cBo d ℓ e (fun p => v p 0)) (ρBo d ℓ e k Z (fun p => v p 0) δ ε₁ R₀) ε₁ δ KB τ)
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (hUf : ∀ f : Sp τ, (U f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q (cAo d ℓ e (fun p => v p 0))
        (ρAo d ℓ e k Z (fun p => v p 0) δ ε₁ R₀) (cBo d ℓ e (fun p => v p 0))
        (ρBo d ℓ e k Z (fun p => v p 0) δ ε₁ R₀) f)
    (V : Sp τ →L[ℝ] ℝ)
    (hV : ∀ (f : ℝ → ℝ) (hf : SpOK τ f), V (Sp.mk f hf) = ∫ x in Ioi 0, Vfun d Q τ x * f x)
    (hfix : Tmap V (kv (JH.of_PK P) (L_gt hQ).le U hU)
        (fun m i r => Ev P hQ hg m (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) m)
        (Ru (fun p b => NearOne.Wv (v p) b) (Q ^ (7/20 : ℝ))) u = u)
    (hrow : ∀ i r, Summable fun m => mB C θ (Q ^ (7/20 : ℝ)) m *
        |Ev P hQ hg m (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) m|)
    (hrowle : ∀ i r, ∑' m, mB C θ (Q ^ (7/20 : ℝ)) m *
        |Ev P hQ hg m (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) m| ≤
          rhoB C θ (Q ^ (7/20 : ℝ)) i / 2)
    (hρ : ∀ t : ℝ, 0 < t → ρAo d ℓ e k Z (fun p => v p 0) δ ε₁ R₀ t = Rp.eval (Real.log t))
    (hS1 : Summable (fun p : ℕ × ℕ => ‖NearOne.Acoef d ℓ e (fun p => v p 0) p.1‖ *
      ‖Bu (fun p b => NearOne.Wv (v p) b) (Q ^ (7/20 : ℝ)) u p.2‖ *
        ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))
    (hS2 : ∀ j : ℕ, Summable (fun m : ℕ =>
      ‖Bu (fun p b => NearOne.Wv (v p) b) (Q ^ (7/20 : ℝ)) u m‖ / m * |Real.log m| ^ j))
    (hAim : ∀ m, (NearOne.Acoef d ℓ e (fun p => v p 0) m).im = 0)
    (hBim : ∀ m, (Bu (fun p b => NearOne.Wv (v p) b) (Q ^ (7/20 : ℝ)) u m).im = 0)
    (hLs : ∀ p : ℕ, p.Prime → Q ^ (7/20 : ℝ) ≤ p →
      4 * max 1 CW * (p : ℝ) ^ (-(1 - θ / 2)) ≤ 1) :
    HSym (NearOne.Acoef d ℓ e (fun p => v p 0) *
      Bu (fun p b => NearOne.Wv (v p) b) (Q ^ (7/20 : ℝ)) u) d k Q
      (cTheta d Rp k Q (Bu (fun p b => NearOne.Wv (v p) b) (Q ^ (7/20 : ℝ)) u)) := by
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hL2 := hLoc.L2
  have hC0 : 0 ≤ C := by linarith [hLoc.c1]
  have hconj : ∀ p, NearOne.ConjClosed (v p 0) := fun p =>
    NearOne.conjClosed_of_real ((hfam p).real 0)
  have hcb : ∀ p : ℕ, Q ^ (7/20 : ℝ) ≤ p →
      |cu (Q ^ (7/20 : ℝ)) u p| ≤ (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3 : ℝ))) :=
    fun p hp => (abs_cu_le (by linarith) hu hp).trans (rhoB_le hC0 hθ0 hθ1 hL2.le hp)
  have hc : ∀ p : ℕ, p.Prime → Q ^ (7/20 : ℝ) ≤ p → |cu (Q ^ (7/20 : ℝ)) u p| ≤ rad p ∧
      |cu (Q ^ (7/20 : ℝ)) u p| ≤ C * (p : ℝ) ^ (-θ) ∧ |cu (Q ^ (7/20 : ℝ)) u p| ≤ 1 := by
    intro p _ hp
    have hp3 : (3 : ℝ) ≤ p := by
      have : (2 : ℝ) < p := lt_of_lt_of_le hL2 hp
      have : 2 < p := by exact_mod_cast this
      exact_mod_cast this
    have hl := log_rpow_le_one hp3
    have hpθ : 0 ≤ (p : ℝ) ^ (-θ) := by positivity
    refine ⟨(hcb p hp).trans (hLoc.rad p hp), (hcb p hp).trans ?_,
      (hcb p hp).trans (hLoc.one p hp)⟩
    calc (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3 : ℝ))) ≤ (p : ℝ) ^ (-θ) * (C * 1) := by gcongr
      _ = C * (p : ℝ) ^ (-θ) := by ring
  have hBu := NearOne.Bu_props hLoc.fam (K := C) (σ := 1 - θ / 2) hC0 (by linarith) hc hLs
  have hBs := summable_norm_rpow (σ := 1 - θ / 2) (hBu.1 _ (by simp))
  refine hsym_of hd3 hQ0 _ _ hAim hBim hRp hρ hS1 hS2 (fun w hw => ?_)
  obtain ⟨hgA, hgB, Cg, hCg, hgb⟩ :=
    gA_props hRH d ℓ e k N hδ hδ1 hε₁ hε₁' hR₀ hA hconj hZc hd3 hQ0 hw
  have hf := ftest_SpOK hd3 hQ0 hw hτ0 hτ2
  have h := ftest_bu P hd3 hQ hg U hU hUf V hLoc hu hfix hrow hrowle hBs hδθ hδτ hw hf hCg hgA
    hgB hgb
  rw [hV _ hf, V_ftest hd3 hQ0 hτ0 hτd hw] at h
  exact h

end Selberg.Positive
