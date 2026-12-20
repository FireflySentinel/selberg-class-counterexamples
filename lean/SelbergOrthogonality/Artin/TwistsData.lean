module

public import SelbergOrthogonality.Artin.HeckeBridge
public import SelbergOrthogonality.Artin.Twists

@[expose] public section

noncomputable section

namespace Selberg.Artin

def TwistsData (d L : ℕ) (hd : 11 ≤ d) (τ : Fin 3 → ℕ → ℝ) : Prop :=
  (∀ i, (twLP hd L (τ i)).RepProps d ∧ (twLP hd L (τ i)).arch = archTwists d L ∧
      ∀ p : ℕ, p.Prime → ((twLP hd L (τ i)).satake p).Nodup) ∧
    (∀ i (χ : PrimChar), IsEntire (twist (twLP hd L (τ i)).finiteL χ) ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ (twLP hd L (τ i)).finiteL Λ ∧ FiniteOrder Λ ∧
        BoundedStrips Λ ∧ ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2) ∧
    ∀ i j (χ : PrimChar),
      SumAsymp (twist (twLP hd L (τ i)).finiteL χ) (twist (twLP hd L (τ j)).finiteL χ) 1 loglog

def ArtinGood (d L : ℕ) (hd : 11 ≤ d) (τ : ℕ → ℝ) : Prop :=
  (∀ p, |τ p| < 1) ∧ Summable (fun p : Nat.Primes => |τ p| / (p : ℝ)) ∧
    ∀ χ : PrimChar, IsEntire (twist ((artinTypes d hd).Fc τ) χ) ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ ((artinTypes d hd).Fc τ) Λ ∧ FiniteOrder Λ ∧
        BoundedStrips Λ ∧ ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2

theorem twistsData_of {d L : ℕ} (hd : 11 ≤ d) {τ : Fin 3 → ℕ → ℝ}
    (h : ∀ i, ArtinGood d L hd (τ i)) : TwistsData d L hd τ :=
  ⟨fun i => twLP_rep hd L (h i).1, fun i χ => (h i).2.2 χ,
    fun i j χ => twLP_sumAsymp hd L χ (h j).1 (h i).2.1 (h j).2.1⟩

end Selberg.Artin
