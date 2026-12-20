module

public import SelbergDefinitions.Statement.Automorphic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped RestrictedProduct

namespace Selberg.Automorphic.Reduce

open Selberg

theorem isCompact_adicCompletionIntegers (v : HeightOneSpectrum ℤ) :
    IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
  have hp : Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [← (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.isCompact_image]
  have himg := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).image_eq
  have hset : ((PadicInt.subring (Rat.HeightOneSpectrum.primesEquiv v)) :
      Set ℚ_[(Rat.HeightOneSpectrum.primesEquiv v)]) =
      Metric.closedBall 0 1 := by
    ext x; simp [PadicInt.mem_subring_iff]
  change IsCompact ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) '' _)
  rw [himg, hset]
  exact isCompact_closedBall 0 1

instance compactSpace_adicCompletionIntegers (v : HeightOneSpectrum ℤ) :
    CompactSpace (v.adicCompletionIntegers ℚ) :=
  isCompact_iff_compactSpace.mp (isCompact_adicCompletionIntegers v)

instance factIsOpenIntegers : Fact (∀ v : HeightOneSpectrum ℤ,
    IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
  ⟨fun _ => Valued.isOpen_valuationSubring _⟩

instance t2Space_finiteAdeles : T2Space FiniteAdeles :=
  inferInstanceAs (T2Space
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))

instance weaklyLocallyCompactSpace_finiteAdeles : WeaklyLocallyCompactSpace FiniteAdeles :=
  inferInstanceAs (WeaklyLocallyCompactSpace
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))

instance locallyCompactSpace_finiteAdeles : LocallyCompactSpace FiniteAdeles := inferInstance

instance locallyCompactSpace_matrix {m R : Type*} [Fintype m] [TopologicalSpace R]
    [LocallyCompactSpace R] : LocallyCompactSpace (Matrix m m R) :=
  inferInstanceAs (LocallyCompactSpace (m → m → R))

end Selberg.Automorphic.Reduce
