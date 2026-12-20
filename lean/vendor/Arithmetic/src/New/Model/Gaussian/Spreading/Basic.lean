module

public import New.Model.Geodesic.Main
public import New.Model.Gaussian.Layout.Sums

@[expose] public section

open Finset Tensor Real Classical TopologicalSpace Gaussian Layout NumberField
open Fintype (card)

noncomputable section

namespace Tensor

namespace Partitions

variable {Θ : Type} {κ : Partitions Plane Θ} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}

variable (Q k) in

abbrev _root_.Tensor.spreadSupport : NonemptyCompacts Plane :=
  (insert 0 Q).sup' (insert_nonempty ..) fun q => {q} + k q

variable (κ Q k) in

def spread : Layout Θ where
  support := spreadSupport Q k
  partitionAt p := ⟨fun s t => ∀ q : Q, p ∈ {q.1} + k q → κ q s t, fun _ _ _ => Setoid.refl' ..,
    fun h q hq => Setoid.symm' _ (h q hq), fun h h' q hq => Setoid.trans' _ (h q hq) (h' q hq)⟩
  partitionAt_of_notMem hp _ _ q hq :=
    absurd (le_sup' (fun q => {q} + k q) (mem_insert_of_mem q.2) hq) hp

@[simp] theorem partitionAt_spread {p : Plane} {s t : Θ} :
    (κ.spread Q k).partitionAt p s t ↔ ∀ q : Q, p ∈ {q.1} + k q → κ q s t := .rfl

theorem spread_le {p q} (hq : q ∈ Q) (hp : p ∈ {q} + k q) : (κ.spread Q k).partitionAt p ≤ κ q :=
  fun _ _ known => known ⟨q, hq⟩ hp

theorem size_spread_mono {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
    {μ : Θ → 𝓞 K} [Fintype Θ] {Q' k'} (hQ : Q ⊆ Q') (hk : ∀ q ∈ Q, k q ≤ k' q) :
    (κ.spread Q k).size F μ ≤ (κ.spread Q' k').size F μ :=
  size_le_of_partitionAt F fun _ _ _ known q hq =>
    spread_le (hQ q.2) (add_le_add_right (hk q q.2) _ hq) known

theorem convexOn_size_spread {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
    (μ : Θ → 𝓞 K) [Fintype Θ] : ConvexOn ℝ .univ fun k => (κ.spread Q k).size F μ := by
  refine convexOn_size F fun k k' θ θ' add_eq p s t known q hq => ?_
  obtain ⟨x, hx, x', hx', eq⟩ : ∃ x ∈ k q, ∃ x' ∈ k' q, θ • x + θ' • x' = p - q := by
    simpa [NonemptyCompacts.mem_smul_add_smul] using hq
  have centre : θ • (q + x) + θ' • (q + x') = p := by
    linear_combination (norm := module) add_eq • q.1 + eq
  exact mean_le centre (spread_le q.2 (by simpa)) (spread_le q.2 (by simpa)) known

end Partitions

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}

namespace WeightedValuedPoints

theorem single_mem_adelicLogBounds (U : Type) [Fintype U] (q : Plane) :
    (classOf (.single U q) 1, 𝒱.massCoeff * log (card U)) ∈ F.adelicLogBounds 𝒱 := by
  have free : (classOf (.single U q) 1, 0) ∈ F.logBounds :=
    F.isAsympMonotone.le_exp (single_isAsympRestriction_scalar_one (by simp) q) (by simp)
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds free (mass_one_le U)

end WeightedValuedPoints

end Tensor

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane} {q : Plane}

variable (F 𝒱 Q k) in

def SpreadSizeLE : Prop :=
  ∀ (T : WeightedSamples (𝓞 K) Plane) P,
    (classOf T.partitions T.weight, P) ∈ F.adelicLogBounds 𝒱 →
      (T.partitions.spread Q k).size F T.weight ≤ exp P

theorem spreadSizeLE_zero (hF : F.ObeysLiouville) : SpreadSizeLE F 𝒱 Q 0 := by
  refine fun T _ price => ciSup_le fun _ => .trans (F.isAsympMonotone.monotone ?_) (hF 𝒱 price :)
  exact IsSimulatedBy.of_le fun p _ _ known =>
    Partitions.restrict_apply.2 fun _ q same => (by simpa using same : p = q) ▸ known

theorem SpreadSizeLE.ghzRateOn_le [F.IsHomogeneous] (keeps : SpreadSizeLE F 𝒱 Q k) (hq : q ∈ Q) :
    F.ghzRateOn (k q) ≤ 𝒱.massCoeff := by
  have le := calc exp (F.ghzRateOn ({q} + k q) * log (card Bool))
    _ ≤ ((Partitions.single Bool q).spread Q k).size F 1 :=
        exp_le_size F fun _ mem _ _ known => by simpa using Partitions.spread_le hq mem known
    _ ≤ exp (𝒱.massCoeff * log (card Bool)) :=
        keeps ⟨.single Bool q, 1⟩ _ (𝒱.single_mem_adelicLogBounds ..)
  simpa [log_pos] using le

theorem isClosed_spreadSizeLE : IsClosed {k | SpreadSizeLE F 𝒱 Q k} := by
  have continuous (T : WeightedSamples (𝓞 K) Plane) :
      Continuous fun k => (T.partitions.spread Q k).size F T.weight :=
    NonemptyCompacts.continuous_pi_of_convexOn Q.finite_toSet (fun _ => size_nonneg ..)
      (fun _ _ => Partitions.size_spread_mono subset_rfl) (Partitions.convexOn_size_spread ..)
  simp only [SpreadSizeLE, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous _) continuous_const

end Gaussian.Layout
