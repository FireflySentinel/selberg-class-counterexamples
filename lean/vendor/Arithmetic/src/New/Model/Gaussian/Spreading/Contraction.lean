module

public import New.Model.Gaussian.Spreading.CutTightSet
public import Lib.Topology.CompactMinimal

@[expose] public section

open Tensor Real Classical Metric TopologicalSpace NonemptyCompacts NumberField
open Function (update)

noncomputable section

namespace Gaussian

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]

namespace PointedSpread

variable {𝒩 : PointedSpread F}

theorem exists_notMem_hasPrice_zero (narrow : F.ghzRateOn 𝒩.copies < 𝒩.𝒱.massCoeff) :
    ∃ v ∉ 𝒩.copies, 𝒩.HasPrice {v} 0 := by
  let E₀ := spreadSupport 𝒩.Q 𝒩.k
  obtain ⟨d, small⟩ := F.exists_forall_diam_le 𝒩.𝒱.massCoeff
  obtain ⟨ρ, large, contains⟩ := (𝒩.copies ⊔ E₀).isCompact.isBounded.subset_closedBall_lt d 0
  have radius : 0 ≤ ρ := nonempty_closedBall.1 ((𝒩.copies ⊔ E₀).nonempty.mono contains)
  let E : NonemptyCompacts Plane := ⟨⟨_, isCompact_closedBall 0 ρ⟩, nonempty_closedBall.2 radius⟩
  obtain ⟨left, right⟩ : 𝒩.copies ≤ E ∧ E₀ ≤ E := sup_le_iff.1 contains
  have wide : 𝒩.𝒱.massCoeff < F.ghzRateOn E := lt_of_not_ge fun le => by
    linarith [(diam_closedBall_eq 0 radius).symm.trans_le (small E le)]
  have pos : 0 < 𝒩.𝒱.massCoeff := (F.ghzRateOn_nonneg _).trans_lt narrow
  have compact : IsCompact {S ∈ Set.Icc 𝒩.copies E | Convex ℝ (S : Set Plane) ∧ 𝒩.IsTight S} :=
    isCompact_Icc.inter_right (isClosed_setOf_convex.inter (isClosed_hasPrice (by fun_prop)))
  obtain ⟨S, inside, ⟨⟨holds, -⟩, convex, tight⟩, minimal⟩ := compact.exists_le_minimal
    ⟨⟨left, le_rfl⟩, convex_closedBall .., isTight_of_support_le pos wide.le right⟩
  have larger : F.ghzRateOn 𝒩.copies < F.ghzRateOn S := narrow.trans_le (sub_nonneg.1 tight.nonneg)
  obtain ⟨v, new, limit⟩ := exists_small_cap
    (mt F.ghzRateOn_le_of_subset_convexHull larger.not_ge) convex holds
  suffices 𝒩.HasPrice {v} (F.ghzRateOn {v}) from ⟨v, new, by simpa⟩
  refine closure_minimal ?_ (isClosed_hasPrice F.continuous_ghzRateOn) limit
  rintro B ⟨R, ⟨rest, proper⟩, convex', rfl⟩
  have loose : ¬𝒩.IsTight R := fun tight' =>
    proper.not_ge (minimal ⟨⟨rest, proper.le.trans inside⟩, convex', tight'⟩ proper.le)
  exact tight.hasPrice_of_not_isTight convex rest loose

end PointedSpread

namespace Layout

variable {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}
  {q : Plane}

theorem SpreadSizeLE.exists_update (keeps : SpreadSizeLE F 𝒱 Q k)
    (narrow : F.ghzRateOn (k q) < 𝒱.massCoeff) :
    ∃ a ∉ k q, SpreadSizeLE F 𝒱 Q (update k q (k q ⊔ {a})) := by
  let 𝒩 : PointedSpread F := ⟨keeps, q⟩
  obtain ⟨v, new, free⟩ := 𝒩.exists_notMem_hasPrice_zero (by simpa [𝒩])
  refine ⟨v - q, mt mem_singleton_add.2 new, fun T P price => ?_⟩
  let σ : 𝒩.Message (Option (Quotient (T.partitions q))) :=
    { T with
      hasLogBound := price
      value s := some ⟦s⟧
      knows _ _ same := congrArg some (Quotient.sound same) }
  have told : (σ.told {v}).size F σ.weight ≤ exp P := by simpa using free _ σ
  refine (size_le_of_partitionAt F ?_).trans told
  rintro p s t ⟨old, same⟩ q' copied
  obtain rfl | ne := eq_or_ne q'.1 q
  · obtain now | before : p = v ∨ p ∈ 𝒩.copies := by simpa [𝒩, or_comm] using copied
    · exact Quotient.exact (Option.some.inj (same now))
    · exact old q' before
  · exact old q' (by simpa [ne] using copied)

end Layout

end Gaussian
