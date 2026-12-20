module

public import Lib.Valuation.AbsoluteValue.Real
public import New.Model.Gaussian.Spreading.Main
public import New.Model.Gaussian.Spreading.Triangle
public import Lib.NumberField.House.Bounds
public import Lib.NumberField.Place.Basic
public import Lib.NumberField.Prime.Weight

@[expose] public section

open Finset Filter NumberField IsDedekindDomain Topology Tensor Real Bornology Classical
  TopologicalSpace Pointwise ValuedPoint
open Fintype (card)

noncomputable section

namespace Tensor.GeodesicFunctional

variable {K O' : Type} [Field K] [NumberField K] [CommRing O'] [Algebra (𝓞 K) O']
  {F : GeodesicFunctional (𝓞 K)}

variable (F) in

theorem exists_rel_map_boundBaseChange (v : ValuedPoint O') :
    ∀ b : TensorClass v.Ω Plane, ∃ x, (b, x) ≼ F.logBounds.map v.boundBaseChange :=
  exists_rel_of_wire_le 0 fun p =>
    ⟨_, ⟨(.wire _ 0 p, F.dist 0 p * log 2), by simp, rfl⟩, by simp [TensorClass.wire]⟩

theorem exists_localFunctional_eq {v : ValuedPoint O'}
    (trivial : ∀ z ≠ 0, v.val (algebraMap (𝓞 K) O' z) = 1) (hF : F.ObeysLiouville) :
    ∃ G : F.LocalFunctional v, ∀ a, G.functional (.map (algebraMap (𝓞 K) v.Ω) a) = F a := by
  let 𝒱 : WeightedValuedPoints K := {
    valuedPoint (_ : Unit) := v
    weight := 1
    sum_weight := by simp
    massCoeff := 0
    product_formula ne small _ := by simpa [trivial _ ne] using small () }
  have least (a y) (implied : (a, y) ∈ v.localLogBounds F.logBounds) : F a ≤ exp y := by
    have adelic : (a, y) ∈ F.adelicLogBounds 𝒱 :=
      ⟨log a.mass, le_exp_log _, fun _ => y, fun _ => implied, by simp [𝒱]⟩
    exact (hF 𝒱 adelic :)
  obtain ⟨G, -, eq⟩ : ∃ G : Functional v.Ω Plane,
      F.logBounds.map v.boundBaseChange ≤ G.logBounds ∧
        ∀ a, G (.map (algebraMap (𝓞 K) v.Ω) a) = F a :=
    F.exists_comp_eq (F.exists_rel_map_boundBaseChange v) _ (fun q hq => ⟨q, hq, rfl⟩) least
  exact ⟨{ G with
    comap_ghz y := by simpa using eq (.push y (.ghz Bool))
    le a := (eq a).le }, eq⟩

end Tensor.GeodesicFunctional

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {k : NonemptyCompacts Plane}

theorem size_spread_mul_le (S T : WeightedSamples (𝓞 K) Plane) (Q Q') :
    (S.partitions.spread Q fun _ => k).size F S.weight *
      (T.partitions.spread Q' fun _ => k).size F T.weight ≤
        ((S.kron T).partitions.spread (Q ∪ Q') fun _ => k).size F (S.kron T).weight :=
  (size_prod ..).ge.trans (size_le_of_partitionAt F (by simp +contextual [forall_and]))

variable (F k) in

def pins : AddSubmonoid (TensorClass (𝓞 K) Plane × ℝ) := F.logBounds ⊓ {
  carrier := {(S, z) | ∃ (T : WeightedSamples (𝓞 K) Plane) (h : ℝ) (Q : Finset Plane),
    classOf T.partitions T.weight = S ∧
    mass T.weight ≤ exp h ∧
    exp (z + F.ghzRateOn k * h) ≤ (T.partitions.spread Q fun _ => k).size F T.weight}
  zero_mem' := ⟨⟨⊤, (1 : Unit → 𝓞 K)⟩, 0, ∅, rfl, by simp [mass, house], by simp [size]⟩
  add_mem' := by
    rintro ⟨_, z⟩ ⟨_, z'⟩ ⟨S, h, Q, rfl, mass_le, large⟩ ⟨T, h', Q', rfl, mass_le', large'⟩
    refine ⟨S.kron T, h + h', Q ∪ Q', rfl, mass_kron_le_exp mass_le mass_le', ?_⟩
    grw [mul_add, add_add_add_comm, exp_add, large, large', size_spread_mul_le]
    bound }

variable [F.IsHomogeneous]

theorem push_ghz_mem_pins {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    (.push y (.ghz Bool), F.ghzRate y * log (card Bool)) ∈ pins F k := by
  let U : WeightedSamples (𝓞 K) Plane := ⟨.push ⊥ y, (1 : Bool → 𝓞 K)⟩
  let S : NonemptyCompacts Plane := ⟨⟨_, (Set.finite_range y).isCompact⟩, Set.range_nonempty y⟩
  let L := U.partitions.spread (univ.image y) fun _ => k
  have value : F (.push y (.ghz Bool)) = exp (F.ghzRate y * log (card Bool)) := F.comap_ghz ..
  have discrete : ∀ p ∈ S + k, L.partitionAt p ≤ ⊥ := by
    rintro p ⟨_, ⟨v, rfl⟩, mem⟩
    calc L.partitionAt p ≤ U.partitions (y v) := Partitions.spread_le (by simp) ⟨_, rfl, mem⟩
      _ ≤ ⊥ := fun _ _ same => Partitions.push_apply.1 same v rfl
  refine ⟨value.le, U, log (card Bool), univ.image y, rfl, mass_one_le _, ?_⟩
  calc exp (F.ghzRate y * log (card Bool) + F.ghzRateOn k * log (card Bool))
    _ ≤ exp (F.ghzRateOn (S + k) * log (card Bool)) := by
        grw [F.ghzRateOn_add, add_mul, F.ghzRate_le_ghzRateOn (S := S) (⟨·, rfl⟩)]
    _ ≤ L.size F 1 := exp_le_size F discrete

variable (k) in

theorem exists_add_mem_localLogBounds {O' : Type} [CommRing O'] [Algebra (𝓞 K) O']
    {v : ValuedPoint O'} {p : TensorClass (𝓞 K) Plane × ℝ}
    (small : ∀ G : F.LocalFunctional v, G.functional (p.1.map (algebraMap (𝓞 K) v.Ω)) < exp p.2) :
    ∃ e ∈ pins F k, p + e ∈ v.localLogBounds F.logBounds := by
  let ι : TensorClass (𝓞 K) Plane × ℝ →+ _ := v.boundBaseChange
  have lt (G : Functional v.Ω Plane) (obeys : F.logBounds.map ι ≤ G.logBounds)
      (eq : ∀ e ∈ (pins F k).map ι, G e.1 = exp e.2) : G (ι p).1 < exp p.2 :=
    small { G with
      comap_ghz y := by simpa [ι, F.comap_ghz] using eq _ ⟨_, push_ghz_mem_pins y, rfl⟩
      le T := le_of_forall_lt_exp (F.nonneg T) fun y lt => (obeys ⟨(T, y), lt.le, rfl⟩ :) }
  obtain ⟨_, ⟨e, pin, rfl⟩, restriction⟩ : ∃ e' ∈ (pins F k).map ι, ι p + e' ≼ F.logBounds.map ι :=
    exists_add_rel_of_forall_lt (F.exists_rel_map_boundBaseChange v)
      (AddSubmonoid.monotone_map inf_le_left) lt
  rw [← map_add] at restriction
  exact ⟨e, pin, restriction⟩

theorem size_spread_le (keeps : ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => k)
    (rate : F.ghzRateOn k = 𝒱.massCoeff) {Ω : Type} [Fintype Ω] (L : Layout Ω) {μ : Ω → 𝓞 K} {h}
    {y : 𝒱.ι → ℝ} (mass_le : mass μ ≤ exp h)
    (small : ∀ i (G : F.LocalFunctional (𝒱.valuedPoint i)),
      L.size G.functional (algebraMap (𝓞 K) _ ∘ μ) < exp (y i)) (Q) :
    (L.partitionAt.spread Q fun _ => k).size F μ ≤
      exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) := by
  let T : WeightedSamples (𝓞 K) Plane := ⟨L.partitionAt.restrict Q, μ⟩
  refine (size_le_of_partitionAt F (L := T.partitions.spread Q fun _ => k)
    (by simp +contextual [T])).trans ?_
  let a := classOf T.partitions μ
  obtain ⟨⟨b, z⟩, pin, common⟩ : ∃ s ∈ pins F k,
      ∀ i, (a, y i) + s ∈ (𝒱.valuedPoint i).localLogBounds F.logBounds := by
    choose e pin cost using fun i => exists_add_mem_localLogBounds k (p := (a, y i))
      fun G => (apply_tensorOn_le_size ..).trans_lt (small i G)
    refine ⟨∑ j, e j, sum_mem fun j _ => pin j, fun i => ?_⟩
    have others : ∑ j ∈ univ.erase i, e j ∈ F.logBounds := sum_mem fun j _ => (pin j).1
    rw [← add_sum_erase _ e (mem_univ i), ← add_assoc]
    exact add_mem_localLogBounds (cost i) (subset_localLogBounds others) (by simp)
  obtain ⟨S, h', Q', rfl, mass_le' : mass S.weight ≤ exp h', gain : exp (z + F.ghzRateOn k * h') ≤
      (S.partitions.spread Q' fun _ => k).size F S.weight⟩ := pin.2
  refine le_of_mul_le_mul_right ?_ (exp_pos (z + F.ghzRateOn k * h'))
  calc _ ≤ ((T.kron S).partitions.spread (Q ∪ Q') fun _ => k).size F (T.kron S).weight := by
        grw [gain, size_spread_mul_le]
        exact size_nonneg ..
    _ ≤ exp (∑ i, 𝒱.weight i * (y i + z) + 𝒱.massCoeff * (h + h')) :=
        keeps _ _ _ ⟨h + h', mass_kron_le_exp mass_le mass_le', (y · + z), common, rfl⟩
    _ = exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) * exp (z + F.ghzRateOn k * h') := by
        simp [mul_add, sum_add_distrib, ← sum_mul, ← exp_add, rate]
        ring

variable (𝒱) in

theorem exists_nonempty_localFunctional (hF : F.ObeysLiouville) :
    ∃ i, Nonempty (F.LocalFunctional (𝒱.valuedPoint i)) := by
  by_contra! none
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  have small : (1 : ℝ) ≤ exp (-1) := by
    simpa [size] using size_spread_le keeps rate (discreteOn 0 Unit) (μ := 1) (h := 0) (y := -1)
      (mass_le := by simp [mass, house]) (small := fun i => (none i).elim) ∅
  norm_num at small

variable {K : Type} [Field K] [NumberField K] {h t : ℝ}

theorem _root_.Tensor.exists_valuedPoint_val_eq_exp_ord (E : Type) [Field E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (ht : 0 < t) :
    ∃ w : ValuedPoint (𝓞 E),
      ∀ a : 𝓞 K, a ≠ 0 → w.val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))) := by
  have base : 1 < NNReal.mk _ (exp_nonneg t) := one_lt_exp_iff.2 ht
  let v := (𝔭.valuation K).map ⟨_, (WithZeroMulInt.toNNReal_strictMono base).monotone⟩
  obtain ⟨u, hu⟩ := FunctionField.exists_valuation_comap_eq (K := E) v
  have integral (a : 𝓞 E) : u a ≤ 1 :=
    (Valuation.integer.integers u).mem_of_integral a.isIntegral_coe.tower_top
  refine ⟨⟨u.comap (algebraMap (𝓞 E) E), integral⟩, fun a ha => ?_⟩
  calc (u (algebraMap K E a) : ℝ) = 𝔭.adicAbv base (a : K) := congr($hu a)
    _ = _ := by simp [𝔭.adicAbv_eq_exp, ha, mul_comm]

variable {O' : Type} [CommRing O'] [Algebra (𝓞 K) O'] {v : HeightOneSpectrum (𝓞 K) → ValuedPoint O'}
  {P : Finset (HeightOneSpectrum (𝓞 K))}

theorem sum_normalizedLogNorm_mul_ord_le {z : 𝓞 K} (ne : z ≠ 0) (le : ‖z‖ ≤ exp h) :
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * 𝔭.ord (z : K) ≤ h := by
  have one_le : 1 ≤ ‖z‖ := one_le_house_of_isIntegral z.isIntegral_coe (by simpa)
  calc _ ≤ normalizedLogAbsNorm (z : K) := sum_normalizedLogNorm_mul_divisor_le P z
    _ ≤ h := (normalizedLogAbsNorm_le_log_of_house_le (one_le.trans le) le).trans_eq (log_exp h)

def _root_.Tensor.WeightedValuedPoints.ofPrimes (ht : 0 < t)
    (hv : ∀ 𝔭 (a : 𝓞 K), a ≠ 0 → (v 𝔭).val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))))
    {w : ℝ} (total : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = w) (pos : 0 < w) :
    WeightedValuedPoints K where
  valuedPoint (𝔭 : P) := v 𝔭
  weight 𝔭 := w⁻¹ * 𝔭.1.normalizedLogNorm
  sum_weight := by simp [← mul_sum, sum_attach, total, pos.ne']
  massCoeff := w⁻¹ * t
  product_formula {z y h} ne small le := by
    have deep (𝔭 : P) : -(t * 𝔭.1.ord (z : K)) ≤ y 𝔭 := exp_le_exp.1 (hv _ z ne ▸ small 𝔭)
    grw [← sum_normalizedLogNorm_mul_ord_le (P := P) ne le, ← deep, mul_sum, ← sum_coe_sort P]
    · simp [mul_mul_mul_comm]
    · exact (mul_pos (inv_pos.2 pos) (HeightOneSpectrum.normalizedLogNorm_pos _)).le

end Gaussian.Layout
