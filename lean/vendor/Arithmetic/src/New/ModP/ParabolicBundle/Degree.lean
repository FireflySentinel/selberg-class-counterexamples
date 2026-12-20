module

public import New.ModP.ParabolicBundle.LimitBundleFiltration

@[expose] public section

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal

noncomputable section

namespace ParabolicBundle.LimitBundleFiltration

open WeightCone BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (ξ : LimitBundleFiltration X)

def DegreeLE (d : ℝ) : Prop := ∃ (ζ : ℕ → BundleFiltration M) (D : ℕ → ℝ),
  Represents ζ ξ ∧ Tendsto D (hyperfilter ℕ) (𝓝 d) ∧
    ∀ k, (ζ k).HasFiniteDegreeSteps ∧ (ζ k).quotientDegree / scale X k ≤ D k

def HasFiniteDegree : Prop := ∃ d, ξ.DegreeLE d

def degree : ℝ := sInf {d | ξ.DegreeLE d}

variable {ξ} {d d' : ℝ} (z : X)

theorem degreeLE_const : (const z).DegreeLE 0 :=
  let ⟨_, _, jumps, limit⟩ := exists_isIntegralApproximation z
  ⟨_, 0, represents_mapUltralimit _ limit, tendsto_const_nhds,
    fun k => ⟨.const ((jumps k).isFinite.smul _), by simp [quotientDegree_const]⟩⟩

variable (X) in

theorem isClosed_degreeLE : IsClosed {q : LimitBundleFiltration X × ℝ | q.1.DegreeLE q.2} :=
  isClosed_setOf_exists_represents Nat.hyperfilter_le_atTop
    (S := fun k (ζ : BundleFiltration M) D =>
      ζ.HasFiniteDegreeSteps ∧ ζ.quotientDegree / scale X k ≤ D)

namespace DegreeLE

variable (h : ξ.DegreeLE d)
include h

theorem nonneg : 0 ≤ d :=
  let ⟨_, _, _, limit, bound⟩ := h
  ge_of_tendsto' limit fun k =>
    (div_nonneg (quotientDegree_nonneg _) (by positivity)).trans (bound k).2

theorem mono (le : d ≤ d') : ξ.DegreeLE d' :=
  let ⟨ζ, D, hζ, limit, bound⟩ := h
  ⟨ζ, fun k => max (D k) d', hζ, by simpa [le] using limit.max (tendsto_const_nhds (x := d')),
    fun k => (bound k).imp_right le_max_of_le_left⟩

theorem smul (c : ℝ≥0) : DegreeLE (c • ξ) (c * d) :=
  let ⟨_, _, hζ, limit, bound⟩ := h
  ⟨_, _, hζ.smul c, limit.const_mul _, fun k =>
    ⟨(bound k).1.smul c, by grw [quotientDegree_smul, mul_div_assoc, (bound k).2]⟩⟩

theorem pullback (φ : RationalMap K) : (ξ.pullback φ).DegreeLE (φ.degree * d) :=
  let ⟨_, _, hζ, limit, bound⟩ := h
  ⟨_, _, represents_mapUltralimit _ hζ, limit.const_mul _,
    fun k => ⟨(bound k).1.pullback
      φ, by grw [(bound k).1.quotientDegree_pullback_le, mul_div_assoc, (bound k).2]⟩⟩

theorem degree_le : ξ.degree ≤ d := csInf_le ⟨0, fun _ => nonneg⟩ h

end DegreeLE

theorem degree_nonneg (ξ : LimitBundleFiltration X) : 0 ≤ ξ.degree :=
  Real.sInf_nonneg fun _ => DegreeLE.nonneg

theorem hasFiniteDegree_const : (const z).HasFiniteDegree := ⟨0, degreeLE_const z⟩

theorem degree_const : (const z).degree = 0 :=
  (degreeLE_const z).degree_le.antisymm (degree_nonneg _)

theorem HasFiniteDegree.degreeLE (hξ : ξ.HasFiniteDegree) : ξ.DegreeLE ξ.degree :=
  ((isClosed_degreeLE X).preimage (.prodMk_right ξ)).csInf_mem hξ ⟨0, fun _ => DegreeLE.nonneg⟩

theorem HasFiniteDegree.pullback (hξ : ξ.HasFiniteDegree) (φ : RationalMap K) :
    (ξ.pullback φ).HasFiniteDegree :=
  ⟨_, hξ.degreeLE.pullback φ⟩

theorem degreeLE_iff : ξ.DegreeLE d ↔ ξ.HasFiniteDegree ∧ ξ.degree ≤ d :=
  ⟨fun h => ⟨⟨d, h⟩, h.degree_le⟩, fun h => h.1.degreeLE.mono h.2⟩

end ParabolicBundle.LimitBundleFiltration
