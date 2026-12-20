module

public import New.Model.Geodesic.ValuedPoints.Segments
public import New.Model.Geodesic.NormedPlane.Minimal
public import New.Seed.Main

@[expose] public section

open Real NumberField

namespace Tensor

open TensorClass

variable {K : Type} [Field K] [NumberField K]

def GeodesicFunctional.ObeysLiouville (F : GeodesicFunctional (𝓞 K)) : Prop :=
  ∀ 𝒱 : WeightedValuedPoints K, F.adelicLogBounds 𝒱 ≤ F.logBounds

theorem Functional.IsMinimal.obeysLiouville {F : GeodesicFunctional (𝓞 K)} (hF : F.IsMinimal) :
    F.ObeysLiouville := by
  intro 𝒱
  obtain ⟨H, below, normed⟩ := F.isLong_adelicLogBounds.exists_dist_eq F.wire_mem_adelicLogBounds
  let G : GeodesicFunctional (𝓞 K) := { F with toFunctional := H, dist_eq_norm_sub := normed }
  have same : H.dist = F.dist := funext₂ fun p q => by rw [normed, F.dist_eq_norm_sub]
  have excess {a : TensorClass (𝓞 K) Plane} {h} (mass_le : a.mass ≤ exp h) :
      H a ≤ F a * exp (𝒱.massCoeff * h) := by
    refine le_mul_exp_of_forall_lt_exp (F.nonneg a) fun x lt => ?_
    rw [add_comm]
    have adelic : (a, x + 𝒱.massCoeff * h) ∈ F.adelicLogBounds 𝒱 :=
      𝒱.add_massCoeff_mul_mem_adelicLogBounds lt.le mass_le
    exact (below adelic :)
  suffices le : ⇑H ≤ F.toFunctional from fun q hq => (hF.le_of_le same le q.1).trans (below hq)
  intro a
  let h := log a.mass
  refine le_of_forall_pow_le_pow_mul_exp (c := 𝒱.massCoeff * h) (d := 0) (F.nonneg a)
    fun (n : ℕ) pos => ?_
  calc H a ^ n ≤ H.comap ((n : ℝ) • id) a := by
        simpa using G.rpow_le_comap_smul id a (Nat.one_le_cast.2 pos)
    _ ≤ F.comap ((n : ℝ) • id) a * exp (𝒱.massCoeff * h) := excess (by simp [h, le_exp_log])
    _ = _ := by simp [hF.isHomogeneous.comap_smul id a (Nat.cast_pos.2 pos)]

theorem exists_obeysLiouville (K : Type) [Field K] [NumberField K] :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsHomogeneous ∧ F.ObeysLiouville :=
  have ⟨F, curved, minimal⟩ := (PlaneNet.hasNonTreeFunctional K).exists_isCurved_isMinimal
  ⟨F, curved, minimal.isHomogeneous, minimal.obeysLiouville⟩

end Tensor
