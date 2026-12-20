module

public import Lib.Analysis.Normed.MarkovKakutani

@[expose] public section

open Topology

namespace Filter

variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {μ : (ι → ℝ) →ₗ[ℝ] ℝ}

variable (l μ) in

structure IsGeneralizedLimit : Prop where
  mem_Icc {f a b} : (∀ᶠ i in l, f i ∈ Set.Icc a b) → μ f ∈ Set.Icc a b

theorem Eventually.boundedAtFilter {a b} (mem : ∀ᶠ i in l, f i ∈ Set.Icc a b) :
    l.BoundedAtFilter f :=
  .of_bound (max |a| |b|) <| mem.mono fun _ ⟨lower, upper⟩ => by
    simpa using abs_le_max_abs_abs lower upper

theorem BoundedAtFilter.exists_abs_le (hf : l.BoundedAtFilter f) : ∃ B, ∀ᶠ i in l, |f i| ≤ B := by
  simpa using Asymptotics.isBigO_iff.1 hf

namespace IsGeneralizedLimit

variable (hμ : l.IsGeneralizedLimit μ)
include hμ

theorem apply_eq_of_tendsto {a} (h : Tendsto f l (𝓝 a)) : μ f = a := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [← Metric.mem_closedBall, Real.closedBall_eq_Icc]
  exact hμ.mem_Icc (h.eventually (Icc_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)))

theorem map_const (a) : μ (fun _ => a) = a := hμ.apply_eq_of_tendsto tendsto_const_nhds

theorem le_apply {a} (hf : l.BoundedAtFilter f) (le : ∀ᶠ i in l, a ≤ f i) : a ≤ μ f :=
  have ⟨_, bound⟩ := hf.exists_abs_le
  (hμ.mem_Icc ((le.and bound).mono fun _ => .imp_right le_of_abs_le)).1

theorem mono (hf : l.BoundedAtFilter f) (hg : l.BoundedAtFilter g) (le : f ≤ᶠ[l] g) :
    μ f ≤ μ g := by
  simpa using hμ.le_apply (f := g - f) (hg.sub hf) (le.mono fun _ => sub_nonneg.2)

theorem convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : E → ι → ℝ}
    (bounded : ∀ a, l.BoundedAtFilter (s a)) (convex : ∀ i, ConvexOn ℝ .univ (s · i)) :
    ConvexOn ℝ .univ fun a => μ (s a) := by
  refine ⟨convex_univ, fun a _ b _ θ θ' hθ hθ' sum => ?_⟩
  rw [← map_smul, ← map_smul, ← map_add]
  exact hμ.mono (bounded _) (((bounded a).smul θ).add ((bounded b).smul θ'))
    (.of_forall fun i => (convex i).2 trivial trivial hθ hθ' sum)

end IsGeneralizedLimit

local notation "E" => boundedFilterSubmodule ℝ (β := ℝ) l

theorem exists_isGeneralizedLimit_eq (ν : E →+ ℝ)
    (mem_Icc : ∀ f a b, (∀ᶠ i in l, f.1 i ∈ Set.Icc a b) → ν f ∈ Set.Icc a b) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (μ ·.1) = ν := by
  have homogeneous (t : ℝ) (f : E) : ν (t • f) = t * ν f := by
    obtain ⟨B, hB⟩ := f.2.exists_abs_le
    let line : ℝ →+ ℝ := .mk' (ν <| · • f) (by simp [add_smul])
    have small (s : ℝ) : ∀ᶠ i in l, |s * f.1 i| ≤ B * |s| :=
      hB.mono fun i hi => by grw [abs_mul, hi, mul_comm]
    have continuous := AddMonoidHomClass.continuous_of_bound line B fun s =>
      abs_le.2 (mem_Icc _ _ _ ((small s).mono fun _ => abs_le.1))
    simpa [line] using map_real_smul line continuous t 1
  obtain ⟨μ, extension⟩ := ({ ν with map_smul' := homogeneous } : E →ₗ[ℝ] ℝ).exists_extend
  have eq : (μ ·.1) = ν := funext fun f => congr($extension f)
  rw [← eq] at mem_Icc
  exact ⟨μ, ⟨fun mem => mem_Icc ⟨_, mem.boundedAtFilter⟩ _ _ mem⟩, eq⟩

theorem exists_isGeneralizedLimit_nonneg_invariant {A : Type*} {T : A → ι → ι}
    (comm : ∀ a a', (T a).Commute (T a')) (keeps : ∀ a, Tendsto (T a) l l)
    (C : AddSubmonoid (ι → ℝ)) (closed : ∀ a, ∀ c ∈ C, c ∘ T a ∈ C)
    {b : ℝ} (hC : ∀ c ∈ C, ∃ᶠ i in l, b ≤ c i) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (∀ c ∈ C, l.BoundedAtFilter c → 0 ≤ μ c) ∧
      ∀ a f, l.BoundedAtFilter f → μ (f ∘ T a) = μ f := by
  let R (f g : E) (x : ℝ) := ∃ c ∈ C, ∀ᶠ i in l, g.1 i + c i ≤ f.1 i + x
  have of_le {f g : E} {x} (le : ∀ᶠ i in l, g.1 i ≤ f.1 i + x) : R f g x :=
    ⟨0, zero_mem _, by simpa⟩
  have prices : IsPriceList R := by
    constructor
    case trans =>
      rintro f g h x y ⟨c, hc, le⟩ ⟨c', hc', le'⟩
      exact ⟨c + c', add_mem hc hc', (le.and le').mono fun i le => by simp; linarith⟩
    case add_right =>
      rintro f g x ⟨c, hc, le⟩ e
      exact ⟨c, hc, le.mono fun i le => by simp; linarith⟩
    case add_right_comm => exact fun _ _ _ => of_le (by simp [add_right_comm])
    case zero_add => exact fun _ => ⟨of_le (by simp), of_le (by simp)⟩
    case exists_price =>
      exact fun f g => (g - f).2.exists_abs_le.imp fun B hB =>
        of_le (hB.mono fun i hi => sub_le_iff_le_add'.1 (le_of_abs_le hi))
    case bddBelow =>
      refine ⟨b, fun x ⟨c, hc, le⟩ => ?_⟩
      obtain ⟨i, ge, le : 0 + c i ≤ 0 + x⟩ := ((hC c hc).and_eventually le).exists
      linarith
  let pull (a) (f : E) : E := ⟨f.1 ∘ T a, f.2.comp_tendsto (keeps a)⟩
  have kept (a) {f g x} : R f g x → R (pull a f) (pull a g) x :=
    fun ⟨c, hc, le⟩ => ⟨c ∘ T a, closed a c hc, (keeps a).eventually le⟩
  have commute (a a') : (pull a).Commute (pull a') :=
    fun f => Subtype.ext (congrArg (f.1 ∘ ·) (comm a' a).comp_eq)
  have maps (a) : ∀ ν ∈ additiveValues R, ν ∘ pull a ∈ additiveValues R :=
    fun ν hν => comp_mem_additiveValues hν rfl (fun _ _ => rfl) fun _ _ _ => kept a
  obtain ⟨ν, ⟨hν, additive⟩, fixed⟩ := prices.isCompact_additiveValues.exists_forall_comp_eq
    convex_additiveValues prices.additiveValues_nonempty commute maps
  have mem_Icc (f a b) (mem : ∀ᶠ i in l, f.1 i ∈ Set.Icc a b) : ν f ∈ Set.Icc a b := by
    constructor
    · simpa [hν.1] using hν.2 f 0 (-a) (of_le (mem.mono (by simp +contextual)))
    · simpa [hν.1] using hν.2 0 f b (of_le (mem.mono (by simp +contextual)))
  obtain ⟨μ, limit, rfl : _ = ν⟩ := exists_isGeneralizedLimit_eq (.mk' ν additive) mem_Icc
  refine ⟨μ, limit, fun c hc bounded => ?_, fun a f bounded => congrFun (fixed a) ⟨f, bounded⟩⟩
  simpa using hν.2 ⟨c, bounded⟩ 0 0 ⟨c, hc, by simp⟩

end Filter
