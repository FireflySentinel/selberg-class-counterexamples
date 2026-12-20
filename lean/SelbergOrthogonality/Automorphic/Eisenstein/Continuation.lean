module

public import SelbergOrthogonality.Automorphic.Eisenstein.Series
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped SchwartzMap

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def chosenPair (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) : WeakFEPair ℂ :=
  (exists_pair hn Φ Φf g).choose

lemma chosenPair_spec (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) :
    (chosenPair hn Φ Φf g).k = n ∧
      (∀ t ∈ Ioi (0 : ℝ), (chosenPair hn Φ Φf g).f t = thetaA Φ Φf g t) ∧
      (chosenPair hn Φ Φf g).f₀ = Φ 0 * Φf.Φ 0 :=
  (exists_pair hn Φ Φf g).choose_spec

def eisenstein (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (s : ℂ) : ℂ :=
  if hn : 0 < n then (chosenPair hn Φ Φf g).Λ (n * s) else 0

def eisResidue (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) : ℂ :=
  if hn : 0 < n then (chosenPair hn Φ Φf g).ε * (chosenPair hn Φ Φf g).g₀ / n else 0

lemma eisenstein_eq_pair (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n)
    (P : WeakFEPair ℂ) (hk : P.k = n) (hf : ∀ t ∈ Ioi (0 : ℝ), P.f t = thetaA Φ Φf g t)
    (hf₀ : P.f₀ = Φ 0 * Φf.Φ 0) :
    eisenstein Φ Φf g = (fun s => P.Λ (n * s)) ∧ eisResidue Φ Φf g = P.ε * P.g₀ / n := by
  obtain ⟨hk', hf', hf₀'⟩ := chosenPair_spec hn Φ Φf g
  obtain ⟨hΛ, hc⟩ := WeakFEPair.Λ_eq_of_f_eq (chosenPair hn Φ Φf g) P (hk'.trans hk.symm)
    (fun t ht => (hf' t ht).trans (hf t ht).symm) (hf₀'.trans hf₀.symm)
  refine ⟨funext fun s => ?_, ?_⟩
  · simp only [eisenstein, dite_eq_left hn, hΛ]
  · simp only [eisResidue, dite_eq_left hn, hc]

end Selberg.Automorphic.Eisenstein
