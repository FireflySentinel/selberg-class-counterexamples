module

public import SelbergOrthogonality.Automorphic.RS.ConvDecay
public import SelbergOrthogonality.Automorphic.RS.TwistNorm
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.Cusp.ExactPoly
public import SelbergOrthogonality.Automorphic.Reduce.HCAlg

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Set Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem WhitOK.per {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (a : ℕ) (h : GL (Fin n) FiniteAdeles) :
    ∃ L, 0 < L ∧ Per a φ h L := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  obtain ⟨L, hL, hLU⟩ := exists_period a U hU h
  refine ⟨L, hL, fun k y => ?_⟩
  have h1 := hφ.rat (unip a (fun e => ((L * k e : ℤ) : ℚ)))⁻¹ (unip a (lat L k) * y, h)
  rw [← h1, rationalPoint_inv, rationalPoint_unip]
  have e : ((unip a (lat L k), unip a (fun e => ((L * k e : ℤ) : FiniteAdeles))) :
      AdelicGL n)⁻¹ * (unip a (lat L k) * y, h) =
      (y, h * (h⁻¹ * unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) * h)) := by
    refine Prod.ext ?_ ?_
    · show (unip a (lat L k))⁻¹ * (unip a (lat L k) * y) = y
      group
    · show (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ * h = _
      have e2 : unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) =
          (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ := by
        rw [← unip_neg]
        congr 1
        funext e
        simp
      rw [e2]
      group
  rw [e]
  exact congrFun (hinv _ (hLU (-k))) (y, h)

theorem WhitOK.nice {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (a : ℕ) : Nice a φ :=
  ⟨hφ.cont, hφ.per a⟩

structure UnfoldClass (β : ℕ → Fin n → ℂ) (φ : AdelicGL n → ℂ) : Prop where
  whit : WhitOK φ
  growth : FormGrowth φ
  cusp : IsCuspForm φ
  decay : SiegelDecay φ
  exact : ∀ᶠ p in atTop, p.Prime → ExactAt φ p (β p)

theorem unfoldClass_of_mem (hn : 2 ≤ n) {V W : Submodule ℂ (AdelicGL n → ℂ)}
    (hVW : IsAutomorphicRep V W) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {β : ℕ → Fin n → ℂ}
    {φ : AdelicGL n → ℂ} (hφV : φ ∈ V) (hex : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ p (β p)) :
    UnfoldClass β φ :=
  ⟨(hVW.1 φ hφV).whitOK, (hVW.1 φ hφV).formGrowth, hc φ hφV,
    fun h _ hr M => cusp_decay_det hVW hn hφV (hc φ hφV) h hr M, hex⟩

theorem WhitOK.rightReal {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (g₀ : GL (Fin n) ℝ) :
    WhitOK (Selberg.rightReal g₀ φ) where
  rat γ g := by
    show φ ((rationalPoint γ * g).1 * g₀, (rationalPoint γ * g).2) = φ (g.1 * g₀, g.2)
    rw [← hφ.rat γ (g.1 * g₀, g.2)]
    congr 1
    exact Prod.ext (mul_assoc _ _ _) rfl
  loc := by
    obtain ⟨U, hU, hUφ⟩ := hφ.loc
    exact ⟨U, hU, fun h hh => funext fun g => congrFun (hUφ h hh) (g.1 * g₀, g.2)⟩
  cont h := (hφ.cont h).comp (continuous_id.mul continuous_const)

theorem heckeL_rightReal (R : Finset (GL (Fin n) FiniteAdeles)) (φ : AdelicGL n → ℂ)
    (g₀ : GL (Fin n) ℝ) : heckeL R (Selberg.rightReal g₀ φ) = Selberg.rightReal g₀ (heckeL R φ) := by
  funext g
  simp only [heckeL_apply, Finset.sum_apply, Selberg.rightFinite, Selberg.rightReal]

theorem exactAt_rightReal {φ : AdelicGL n → ℂ} {p : ℕ} {β : Fin n → ℂ} (h : ExactAt φ p β)
    (g₀ : GL (Fin n) ℝ) : ExactAt (Selberg.rightReal g₀ φ) p β := by
  intro v hv
  obtain ⟨hKv, hH⟩ := h v hv
  refine ⟨fun c hc => ?_, fun k hk1 hk2 R hR => ?_⟩
  · funext g
    exact congrFun (hKv c hc) (g.1 * g₀, g.2)
  · rw [heckeL_rightReal, hH k hk1 hk2 R hR]
    rfl

theorem exactAt_rightFinite {φ : AdelicGL n → ℂ} {p : ℕ} {β : Fin n → ℂ} (h : ExactAt φ p β)
    {h₀ : GL (Fin n) FiniteAdeles}
    (hs : ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} → localComponent v h₀ = 1) :
    ExactAt (Selberg.rightFinite h₀ φ) p β := by
  intro v hv
  obtain ⟨hKv, hH⟩ := h v hv
  have hv1 := hs v hv
  refine ⟨fun c hc => ?_, fun k hk1 hk2 R hR => ?_⟩
  · funext g
    show φ (g.1, g.2 * c * h₀) = φ (g.1, g.2 * h₀)
    rw [mul_assoc, commute_of_support hc.1 hv1, ← mul_assoc]
    exact congrFun (hKv c hc) (g.1, g.2 * h₀)
  · have e : heckeL R (Selberg.rightFinite h₀ φ) = Selberg.rightFinite h₀ (heckeL R φ) := by
      funext g
      simp only [heckeL_apply, Finset.sum_apply, Selberg.rightFinite]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mul_assoc, mul_assoc,
        commute_of_support (fun w hw => localComponent_eq_one_of_mem (hR.1 r hr) hw) hv1]
    rw [e, hH k hk1 hk2 R hR]
    rfl

end Selberg.Automorphic.RS
