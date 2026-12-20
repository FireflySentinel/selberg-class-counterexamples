module

public import New.Model.Gaussian.Spreading.Basic

@[expose] public section

open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)

noncomputable section

namespace Gaussian

open Layout Classical

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}

variable (F) in

structure PointedSpread : Type 1 where
  {𝒱 : WeightedValuedPoints K}
  {Q : Finset Plane}
  {k : Plane → NonemptyCompacts Plane}
  keeps : SpreadSizeLE F 𝒱 Q k
  point : Plane

namespace PointedSpread

variable (𝒩 : PointedSpread F) (S : NonemptyCompacts Plane) {M M' : Type}

abbrev copies : NonemptyCompacts Plane := {𝒩.point} + 𝒩.k 𝒩.point

structure Message (M : Type) : Type 1 extends WeightedSamples (𝓞 K) Plane where
  {P : ℝ}
  hasLogBound : (classOf partitions weight, P) ∈ F.adelicLogBounds 𝒩.𝒱
  value : Ω → M
  knows : partitions 𝒩.point ≤ .ker value

variable {𝒩}

namespace Message

variable (σ : 𝒩.Message M) (σ' : 𝒩.Message M')

abbrev told : Layout σ.Ω := (σ.partitions.spread 𝒩.Q 𝒩.k).refineByFibres σ.value S

abbrev prod : 𝒩.Message (M × M') where
  toWeightedSamples := σ.kron σ'.toWeightedSamples
  hasLogBound := add_mem σ.hasLogBound σ'.hasLogBound
  value := Prod.map σ.value σ'.value
  knows _ _ same := Prod.ext (σ.knows same.1) (σ'.knows same.2)

variable (𝒩) in

abbrev bareIndex (U : Type) [Fintype U] : 𝒩.Message U where
  toWeightedSamples := ⟨.single U 𝒩.point, 1⟩
  hasLogBound := 𝒩.𝒱.single_mem_adelicLogBounds ..
  value := id
  knows _ _ same := by simpa using same

theorem partitionAt_spread_bareIndex {U : Type} [Fintype U] {p} {u u' : U} :
    (p ∈ 𝒩.copies → u = u') → ((bareIndex 𝒩 U).partitions.spread 𝒩.Q 𝒩.k).partitionAt p u u' := by
  simp +contextual [-Prod.forall]

abbrev map (f : M → M') : 𝒩.Message M' :=
  { σ with
    value := f ∘ σ.value
    knows := σ.knows.trans fun _ _ => congrArg f }

abbrev pow (n : ℕ) : 𝒩.Message (Fin n → M) where
  toWeightedSamples := ⟨.pi fun _ => σ.partitions, fun s => ∏ l, σ.weight (s l)⟩
  P := n • σ.P
  hasLogBound := by
    rw [classOf_pow]
    exact nsmul_mem σ.hasLogBound n
  value s := σ.value ∘ s
  knows _ _ same := funext fun l => σ.knows (same l)

end Message

open Message

variable (𝒩) in

def HasPrice (r : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M))

variable (𝒩) in

abbrev IsTight : Prop := 𝒩.HasPrice S (F.ghzRateOn S - 𝒩.𝒱.massCoeff)

variable {S} {r : ℝ}

theorem HasPrice.of_le_add (x : ℝ) (le : ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M) + x)) :
    𝒩.HasPrice S r := fun M _ _ σ => by
  refine le_of_forall_pow_le_pow_mul_exp (c := x) (d := 0) (exp_nonneg _) fun n _ => ?_
  have sizes : (σ.told S).size F σ.weight ^ n ≤ ((σ.pow n).told S).size F (σ.pow n).weight := by
    rw [← size_pow]
    exact size_le_of_partitionAt F fun _ _ _ ⟨old, new⟩ l =>
      ⟨fun q hq => old q hq l, fun hp => congrFun (new hp) l⟩
  simpa [← exp_nat_mul, ← exp_add, mul_add, mul_left_comm r] using
    sizes.trans (le _ (σ.pow n))

theorem HasPrice.nonneg (price : 𝒩.HasPrice S r) : 0 ≤ r := by
  simpa [size, log_pos] using price _ ((bareIndex 𝒩 Unit).map fun _ => true)

theorem isTight_of_support_le {E} (pos : 0 < 𝒩.𝒱.massCoeff) (wide : 𝒩.𝒱.massCoeff ≤ F.ghzRateOn E)
    (inside : spreadSupport 𝒩.Q 𝒩.k ≤ E) : 𝒩.IsTight E := by
  intro M _ _ σ
  set V := F.ghzRateOn E
  set l := 𝒩.𝒱.massCoeff
  have V_pos : 0 < V := pos.trans_le wide
  let ν (i ω) := if i = σ.value ω then σ.weight ω else 0
  let Z (i) := (σ.told E).size F (ν i)
  obtain ⟨h, mass_le : mass σ.weight ≤ exp h, u, implied, P_eq : _ = σ.P⟩ := σ.hasLogBound
  set c := ∑ j, 𝒩.𝒱.weight j * u j
  have part_le (i y) (small : mass (ν i) ≤ exp y) : Z i ≤ exp (c + l * y) := by
    have simulated : classOf σ.partitions (ν i) ≤ classOf σ.partitions σ.weight :=
      IsSimulatedBy.ite (σ.knows.trans fun _ _ => congrArg (i = ·))
    have bound : (classOf σ.partitions (ν i), c + l * y) ∈ F.adelicLogBounds 𝒩.𝒱 :=
      ⟨y, small, u, fun j => ValuedPoint.mem_localLogBounds_of_le (implied j) simulated, rfl⟩
    refine .trans (size_le_of_isSimulatedBy F ?_) (𝒩.keeps { σ with weight := ν i } _ bound)
    exact .of_le_on_support fun _ _ hs _ ht known =>
      ⟨known, fun _ => (ite_ne_right_iff.1 hs).1.symm.trans (ite_ne_right_iff.1 ht).1⟩
  have root_le (i) : Z i ^ l⁻¹ ≤ mass (ν i) * exp (c / l) :=
    le_mul_exp_of_forall_lt_exp mass_nonneg fun y lt => by
      grw [part_le i y lt.le, ← exp_mul]
      · exact exp_le_exp.2 (le_of_eq (by field))
      · exact size_nonneg ..
  have total : ∑ i, Z i ^ l⁻¹ ≤ exp h * exp (c / l) := by
    grw [root_le, ← sum_mul]
    simpa [ν, mass, sum_comm (γ := M), apply_ite norm, exp_pos] using mass_le
  have subadditive : (σ.told E).size F σ.weight ≤ (∑ i, Z i ^ V⁻¹) ^ V := by
    have support : (σ.told E).support = E := sup_eq_right.2 inside
    have parts : σ.weight = ∑ i, ν i := by simp [ν, sum_fn]
    simpa only [support, parts] using size_sum_le F (L := σ.told E) (by rwa [support]) ν
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ Z i ^ V⁻¹ := rpow_nonneg (size_nonneg ..) _
  rw [← rpow_le_rpow_iff (size_nonneg ..) (exp_nonneg _) (inv_pos.2 pos)]
  calc (σ.told E).size F σ.weight ^ l⁻¹
    _ ≤ (∑ i, Z i ^ V⁻¹) ^ (V / l) := by
        grw [subadditive, ← rpow_mul (sum_nonneg nonneg), div_eq_mul_inv]
        exact size_nonneg ..
    _ ≤ card M ^ (V / l - 1) * ∑ i, Z i ^ l⁻¹ := by
        simpa [Z, ← rpow_mul, size_nonneg, V_pos.ne', div_eq_mul_inv] using
          rpow_sum_le_const_mul_sum_rpow_of_nonneg univ ((one_le_div pos).2 wide) nonneg
    _ ≤ _ := by
        grw [total, rpow_def_of_pos (by positivity), ← exp_add, ← exp_add, ← exp_mul, ← P_eq]
        exact exp_le_exp.2 (le_of_eq (by field))

theorem isClosed_hasPrice {r : NonemptyCompacts Plane → ℝ} (hr : Continuous r) :
    IsClosed {S | 𝒩.HasPrice S (r S)} := by
  simp only [HasPrice, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

end PointedSpread

end Gaussian
