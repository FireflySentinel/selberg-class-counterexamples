module

public import Lib.Valuation.AbsoluteValue.Real
public import Mathlib
public import Lib.Field.Automorphism.Complex
public import Lib.Valuation.Extension.Basic
public import Lib.Valuation.Extension.Finite
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.Valuation.Basic
public import Lib.Valuation.Congruence
public import Lib.NumberField.Galois.ConjugatePrimes
public import Lib.NumberField.Place.Average

@[expose] public section

open Module Function Real IsDedekindDomain NumberField

open IntermediateField in

theorem NumberField.exists_isGalois_mem (K : Type*) {L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (s : AlgebraicClosure L) :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M), IsGalois K M ∧ s ∈ M := by
  have := Module.Finite.trans (R := K) L L⟮s⟯
  have := IsAlgClosure.ofAlgebraic K L (AlgebraicClosure L)
  let N := normalClosure K L⟮s⟯ (AlgebraicClosure L)
  have le : L⟮s⟯.restrictScalars K ≤ N := le_normalClosure _
  exact ⟨N.toSubfield.toIntermediateField fun x => le (L⟮s⟯.algebraMap_mem x),
    .of_module_finite K N, inferInstanceAs (IsGalois K N), le (mem_adjoin_simple_self L s)⟩

theorem NumberField.exists_isGalois_isSquare (K : Type) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N),
      IsGalois ℚ N ∧ Fact (IsSquare (-1 : N)) ∧ Nonempty (K →+* N) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
  obtain ⟨N, _, galois, mem⟩ := exists_isGalois_mem ℚ i
  exact ⟨N, _, ‹_›, galois, ⟨⟨i, mem⟩, Subtype.ext hi⟩, ⟨algebraMap K N⟩⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace IsDedekindDomain.HeightOneSpectrum

variable [Algebra K L]

variable (K) in

theorem card_inertia (G : Type*) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia G) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under (𝓞 K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal G]

end IsDedekindDomain.HeightOneSpectrum
