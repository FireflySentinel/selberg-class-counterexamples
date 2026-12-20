module

public import New.ModP.DigitProfile.Basic
public import New.ModP.Family.Steps
public import New.ModP.Saturation.Least
public import New.ModP.SpectralMeasure.ResidueReduction

@[expose] public section

open Function Topology Discrete CatZeroCone MetricLattice CompleteMetricLattice
  MeasureTheory
open Filter hiding map_inf map_sup map_bot map_top
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

namespace Indicator

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {p : ℕ} [Fact p.Prime]
  {n k : ℕ} {e : Indicator X (ZMod (p ^ n))}

local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

theorem restrict_pow_eq_bot (le : n ≤ k) : p ^ k ⋆ e = ⊥ :=
  restrict_eq_bot fun _ => by simp [ZMod.natCast_pow_eq_zero_of_le p le]

open CenteredFamily in

theorem preimage_bot_pow (le : k ≤ n) :
    (preimage ⊥ (P k) : Indicator X (ZMod (p ^ n))) = restrict ⊤ (reductionHom le) := by
  have onto := isBalanced_reduction (p := p) le
  ext1
  calc _ = comap (map 1 _ onto) _ onto := kernel_eq_comap_map onto (exact_nsmul_reductionHom le)
    _ = _ := by rw [one_map, ← restrict_eq_comap]; rfl

end Indicator

open Indicator

theorem DigitProfile.antitone_superlevel (a : DigitProfile) (θ : ℝ≥0) :
    Antitone fun i => (a i).superlevel θ :=
  fun _ _ le => Profile.superlevel_mono (a.antitone le) le_rfl

variable {p : ℕ} [Fact p.Prime]

variable (p) in

abbrev periodMeasure (𝔥 : ℝ≥0) : MeasureTheory.Measure ℝ :=
  Real.mulHaar.restrict (.Ioc (1 / 𝔥) (p / 𝔥))

instance {𝔥 : ℝ≥0} : MeasureTheory.IsFiniteMeasure (periodMeasure p 𝔥) := by
  obtain rfl | pos := eq_zero_or_pos 𝔥
  · exact ⟨by simp⟩
  · exact Real.isFiniteMeasure_mulHaar_restrict_Ioc (by simpa) _

structure SpectralMeasure (W : GaussianModel 𝔽̄_[p]) (𝔥 : ℝ≥0) where
  part (n : ℕ) :
    BoundedLatticeHom {U : Set ℝ // MeasurableSet U} (Indicator W.M.Filtration (ZMod (p ^ n)))
  val_part n U : val (part n U) = n * (periodMeasure p 𝔥).real U
  restrict_part_le {k n} (le : k ≤ n) U : (part k U).restrict (reductionHom le) ≤ part n U
  step_leastSaturating {n θ} {Y : Indicator W.M.Filtration (ZMod (p ^ n))} (pos : 0 < θ)
    (killed : p ⋆ Y = ⊥) : Y.family.leastSaturating.step θ =
      part n ⟨{μ | θ ≤ 𝔥 * μ}, by measurability⟩ ⊓ Y

namespace SpectralMeasure

variable {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥) {i j k n : ℕ}
  {U U' : ℕ → {U : Set ℝ // MeasurableSet U}} {V : {U : Set ℝ // MeasurableSet U}}

local notation "P" k:max => nsmulAddMonoidHom (p ^ k)
local notation "ℓ" => MeasureTheory.Measure.real (periodMeasure p 𝔥)

theorem kernel_part (le : k ≤ n) (U) :
    (S.part n U).kernel (P k) = (S.part k U).restrict (reductionHom le) := by
  let e (V) := (S.part k V).restrict (reductionHom le)
  have torsion : preimage ⊥ (P k) = e U ⊔ e Uᶜ := by
    rw [← restrict_sup, ← map_sup, sup_compl_eq_top, map_top, preimage_bot_pow le]
  have disjoint : Disjoint (e Uᶜ) (S.part n U) :=
    (disjoint_compl_left.map (S.part n)).mono_left (S.restrict_part_le le Uᶜ)
  rw [Indicator.kernel, torsion, inf_comm, sup_inf_assoc_of_le _ (S.restrict_part_le le U),
    disjoint.eq_bot, sup_bot_eq]

theorem val_kernel_part (le : k ≤ n) (U) : val ((S.part n U).kernel (P k)) = k * ℓ U := by
  rw [S.kernel_part le, val_restrict (isBalanced_reduction le), S.val_part]

theorem restrict_part_pow (le : j + k ≤ n) (U) :
    p ^ j ⋆ (S.part n U).kernel (P (j + k)) = (S.part n U).kernel (P k) := by
  set e := (S.part n U).kernel (P (j + k))
  have killed : p ^ k ⋆ p ^ j ⋆ e = ⊥ := by
    rw [restrict_nsmul_restrict_nsmul, ← pow_add, restrict_kernel]
  have small : val (e.kernel (P j)) ≤ j * ℓ U :=
    (val_mono (inf_le_inf_right _ inf_le_left)).trans_eq (S.val_kernel_part (by omega) U)
  have nullity : (j + k : ℕ) * ℓ U ≤ j * ℓ U + val (p ^ j ⋆ e) := by
    grw [← small, val_kernel_add, S.val_kernel_part le]
  exact eq_of_le_of_val_le (le_kernel_iff.2 ⟨(restrict_nsmul_le _).trans inf_le_left, killed⟩)
    (by simpa [S.val_kernel_part (le_add_self.trans le), add_mul] using nullity)

variable (n U) in

def digitPart : Indicator W.M.Filtration (ZMod (p ^ n)) :=
  ⨅ i, (S.part n (U i)).preimage (P i)

theorem le_digitPart_iff {e} : e ≤ S.digitPart n U ↔ ∀ i : ℕ, p ^ i ⋆ e ≤ S.part n (U i) := by
  simp only [digitPart, le_iInf_iff, (gc_restrict_preimage _ _).le_iff_le]

theorem restrict_digitPart_le (le : U i ≤ V) : p ^ i ⋆ S.digitPart n U ≤ S.part n V :=
  (S.le_digitPart_iff.1 le_rfl i).trans (OrderHomClass.mono _ le)

theorem digitPart_le_part (le : U 0 ≤ V) : S.digitPart n U ≤ S.part n V := by
  simpa using S.restrict_digitPart_le (n := n) le

theorem le_digitPart_iff_of_killed {e} (killed : p ^ k ⋆ e = ⊥) :
    e ≤ S.digitPart n U ↔ ∀ i < k, p ^ i ⋆ e ≤ S.part n (U i) := by
  refine S.le_digitPart_iff.trans ⟨fun le i _ => le i, fun low i => ?_⟩
  obtain lt | ⟨l, rfl⟩ := (lt_or_ge i k).imp_right exists_add_of_le
  · exact low i lt
  ·
    grw [pow_add, ← restrict_nsmul_restrict_nsmul, restrict_nsmul_le, killed, bot_le]

theorem digitPart_inf : S.digitPart n (U ⊓ U') = S.digitPart n U ⊓ S.digitPart n U' :=
  eq_of_forall_le_iff fun e => by
    simp only [le_inf_iff, le_digitPart_iff, Pi.inf_apply, map_inf, forall_and]

variable (n) in

theorem val_digitPart (anti : Antitone U) :
    val (S.digitPart n U) = ∑ i ∈ .range n, ℓ (U i) := by
  set L := S.digitPart n U
  let v (k : ℕ) := val (p ^ k ⋆ L)
  have step (k) (lt : k < n) : v k = ℓ (U k) + v (k + 1) := by
    let e := S.part n (U k)
    have torsion : e.kernel (P (k + 1)) ≤ L :=
      (S.le_digitPart_iff_of_killed restrict_kernel).2 fun i lt => by
        grw [restrict_nsmul_le, Indicator.kernel, inf_le_left, ← anti (by omega : i ≤ k)]
    have lower : e.kernel (P 1) ≤ p ^ k ⋆ L :=
      (S.restrict_part_pow lt _).ge.trans (restrict_mono torsion)
    have kernel : (p ^ k ⋆ L).kernel (P 1) = e.kernel (P 1) :=
      (inf_le_inf_right _ (S.restrict_digitPart_le le_rfl)).antisymm (le_inf lower inf_le_right)
    calc _ = val (e.kernel (P 1)) + val (p ^ 1 ⋆ p ^ k ⋆ L) := by rw [← kernel, val_kernel_add]
      _ = _ := by
        rw [S.val_kernel_part (by omega), restrict_nsmul_restrict_nsmul, ← pow_add]
        simp [v]
  calc val L = v 0 - v n := by simp [v, restrict_pow_eq_bot, val_bot]
    _ = ∑ k ∈ .range n, (v k - v (k + 1)) := (Finset.sum_range_sub' v n).symm
    _ = _ := Finset.sum_congr rfl fun k mem => by simp [step k (Finset.mem_range.1 mem)]

variable (n)

theorem exists_step_eq_digitPart (a : DigitProfile) :
    ∃ (x : CenteredFamily W.M.Filtration (ZMod (p ^ n))) (_ : x.IsSelfAbsorbing),
      x.step = fun θ => S.digitPart n fun i => (a i).superlevel θ := by
  let Z (θ) := S.digitPart n fun i => (a i).superlevel θ
  have anti : Antitone Z := fun _ _ le =>
    S.le_digitPart_iff.2 fun i => S.restrict_digitPart_le (by gcongr)
  have left (θ) : Tendsto Z (𝓝[<] θ) (𝓝 (Z θ)) := by
    simp only [anti.tendsto_iff_val, Z, comp_def, S.val_digitPart n (a.antitone_superlevel _)]
    exact tendsto_finsetSum _ fun i _ => (a i).tendsto_measureReal_superlevel _ θ
  have top : Z 0 = ⊤ := top_unique (S.le_digitPart_iff.2 (by simp [Profile.superlevel_eq_top]))
  obtain ⟨ϱ, le⟩ := (a 0).exists_upper_bound
  have empty : (a 0).superlevel (ϱ + 1) = ⊥ :=
    Profile.superlevel_eq_bot fun μ => (le μ).trans_lt (by simp)
  have zero : Z (ϱ + 1) = ⊥ := bot_unique ((S.digitPart_le_part empty.le).trans_eq (map_bot _))
  exact CenteredFamily.exists_step_eq anti left top zero

@[irreducible] def filtration (a : DigitProfile) :
    CenteredFamily W.M.Filtration (ZMod (p ^ n)) := (S.exists_step_eq_digitPart n a).choose

instance isSelfAbsorbing_filtration (a : DigitProfile) : (S.filtration n a).IsSelfAbsorbing := by
  unfold filtration
  exact (S.exists_step_eq_digitPart n a).choose_spec.1

theorem step_filtration (a : DigitProfile) (θ) :
    (S.filtration n a).step θ = S.digitPart n fun i => (a i).superlevel θ := by
  unfold filtration
  exact congrFun (S.exists_step_eq_digitPart n a).choose_spec.2 θ

variable {σ : Type} [Fintype σ] (A : σ → DigitProfile)

def piFiltration : CenteredFamily W.M.Filtration (σ → ZMod (p ^ n)) :=
  coneSum .univ fun α => (S.filtration n (A α)).comap _ (isBalanced_eval α)

theorem piFiltration_eq_coneSum {E : SampleSpace → σ → ZMod (p ^ n)} (hE : Uniform E) :
    S.piFiltration n A E = coneSum Finset.univ fun α => S.filtration n (A α) (E · α) := by
  simp [piFiltration, CenteredFamily.coneSum_apply, hE, comp_def]

end SpectralMeasure

end ModP
