module

public import SelbergOrthogonality.TrivialTwist
public import SelbergOrthogonality.Automorphic.Link

@[expose] public section

noncomputable section

namespace Selberg.Automorphic

open Selberg

theorem rhConclusion_of (h : RankinSelbergInput) {d L : ℕ} {X : PrimChar → Prop} (hd : 1 ≤ d)
    (hX : X PrimChar.one) {F : Coeff} {α : ℕ → Fin d → ℂ} (hP : PrimitiveFunction F)
    (hE : IsEntire F) (hD : HasDegree F d) (hR : RealCoeff F) (hU : UnitEuler d F α)
    (hT : ∀ χ : PrimChar, X χ → PrimitiveFunction (twist F χ) ∧ IsEntire (twist F χ) ∧
      Summable (fun p : Nat.Primes => ‖twist F χ p‖ ^ 2 / (p : ℝ)) ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ F Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
        ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) :
    RHConclusion d L X := by
  have hs := (hT _ hX).2.2.1
  rw [twist_trivial] at hs
  exact ⟨F, α, hP, hE, hD, hR, hU, hT, not_nearly_of_summable h hd hU hs⟩

theorem twists_of (h : RankinSelbergInput) {d L : ℕ} (hd : 1 ≤ d) (Q : Fin 3 → LParam)
    (hrep : ∀ i, (Q i).RepProps d ∧ (Q i).arch = archTwists d L ∧
      ∀ p : ℕ, p.Prime → ((Q i).satake p).Nodup)
    (hdist : ∀ i j, i ≠ j → ∀ χ : PrimChar, twist (Q i).finiteL χ ≠ twist (Q j).finiteL χ)
    (han : ∀ i (χ : PrimChar), PrimitiveFunction (twist (Q i).finiteL χ) ∧
      IsEntire (twist (Q i).finiteL χ) ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ (Q i).finiteL Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
        ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2)
    (hlaw : ∀ i j (χ : PrimChar),
      SumAsymp (twist (Q i).finiteL χ) (twist (Q j).finiteL χ) 1 loglog) :
    ∃ P : Bool → LParam,
      (∀ i, (P i).RepProps d ∧ (P i).arch = archTwists d L ∧
        (∀ p : ℕ, p.Prime → ((P i).satake p).Nodup) ∧
        ¬ NearlyAutomorphic (P i).satake) ∧
      ∀ χ : PrimChar, twist (P true).finiteL χ ≠ twist (P false).finiteL χ ∧
        (∀ i, PrimitiveFunction (twist (P i).finiteL χ) ∧ IsEntire (twist (P i).finiteL χ) ∧
          ∃ Λ : ℂ → ℂ, TwistCompletion d L χ (P i).finiteL Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
            ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2) ∧
        ∀ i j, SumAsymp (twist (P i).finiteL χ) (twist (P j).finiteL χ) 1 loglog := by
  obtain ⟨f, hf, hn⟩ := twists_pick h hd Q (fun i => (hrep i).1)
    (fun i j => by have := hlaw i j PrimChar.one; rwa [twist_trivial, twist_trivial] at this) hdist
  exact ⟨fun b => Q (f b), fun b => ⟨(hrep (f b)).1, (hrep (f b)).2.1, (hrep (f b)).2.2, hn b⟩,
    fun χ => ⟨hdist _ _ hf χ, fun b => han (f b) χ, fun b b' => hlaw (f b) (f b') χ⟩⟩

end Selberg.Automorphic
