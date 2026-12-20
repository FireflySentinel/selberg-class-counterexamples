module

public import Lib.NumberField.Place.ValuationRing
public import New.Zeta.RiemannHypothesis.ErrorTerms

@[expose] public section

theorem NumberField.riemannHypothesis (K : Type) [Field K] [NumberField K] :
    RiemannHypothesis K := by
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare K
  obtain ⟨q, hq, Q, hQ, bound⟩ := ExplicitFormula.exists_hasLadderBound L
  exact .of_hasOneSidedPrimeBound i (bound.hasOneSidedPrimeBound hq hQ)
