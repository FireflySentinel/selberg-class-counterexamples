module

public import New.Seed.Tensor.Duality

@[expose] public section

open Filter MeasureTheory Real

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {P : Type}

open scoped Pointwise in

theorem IsAsympRestriction.of_outcomes {W Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {diag : P → W} {ev : Ω → W → P} {s : TensorClass K P} {x δ B C}
    (h : IsAsympRestriction δ {(.push diag s, x)} B) (undo : ∀ ω, ev ω ∘ diag = id)
    (read : ∀ q ∈ B, ∃ y, Integrable y μ ∧ ∫ ω, y ω ∂μ = q.2 ∧
      (∀ ω, (q.1.push (ev ω), y ω) ∈ C) ∧ (Set.range fun ω => (q.1.push (ev ω), y ω)).Finite) :
    IsAsympRestriction δ {(s, x)} C := by
  obtain ⟨Z, subset, hZ, h⟩ := h.exists_finite
  choose! y integrable eq mem finite using fun q (hq : q ∈ Z) => read q (subset hq)
  let outcomes := ⋃ q ∈ Z, Set.range fun ω => (q.1.push (ev ω), y q ω)
  suffices placed : ∀ k : ℕ, ∀ b ∈ k • Z, ∃ ω, ∃ z ≤ b.2, (b.1.push (ev ω), z) ∈ k • outcomes by
    have approximated : IsAsympRestriction δ {(s.push id, x)} outcomes :=
      h.reposition (hZ.biUnion finite) fun k b hb =>
        have ⟨ω, evaluated⟩ := placed k b hb
        ⟨ev ω, undo ω, evaluated⟩
    have valid : outcomes ⊆ C := Set.iUnion₂_subset fun q hq => Set.range_subset_iff.2 (mem q hq)
    simpa using approximated.mono valid
  intro k b hb
  obtain ⟨q, hq, rfl⟩ := Set.mem_nsmul_iff_sum.1 hb
  obtain ⟨ω, le⟩ : ∃ ω, ∑ l, y (q l) ω ≤ (∑ l, q l).2 := by
    have each (l) (_ : l ∈ Finset.univ) : Integrable (y (q l)) μ := integrable _ (hq l)
    simpa [integral_finsetSum _ each, eq, hq, Prod.snd_sum] using
      exists_le_integral (integrable_finsetSum _ each)
  have product : ∑ l, ((q l).1.push (ev ω), y (q l) ω) ∈ k • outcomes :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => Set.mem_biUnion (hq l) ⟨ω, rfl⟩, rfl⟩
  exact ⟨ω, _, le, by simpa [← prod_mk_sum, Prod.fst_sum] using product⟩

abbrev RandomPoint (P : Type) : Type := SimpleFunc (Set.Ico (0 : ℝ) 1) P

attribute [local instance] Measure.Subtype.measureSpace

namespace RandomPoint

instance : IsProbabilityMeasure (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet]⟩

def of (p : P) : RandomPoint P := .const _ p

@[simp] theorem of_apply (p : P) (ω) : of p ω = p := rfl

noncomputable def along (a b : P) (r : ℝ) : RandomPoint P :=
  .piecewise {ω | ω.1 < r} (by measurability) (of b) (of a)

theorem along_apply (a b : P) (r ω) : along a b r ω = if ω.1 < r then b else a := by
  simp [along, Set.piecewise]

@[simp] theorem along_zero (a b : P) : along a b 0 = of a :=
  SimpleFunc.ext fun ⟨_, nonneg, _⟩ => by simp [along_apply, nonneg]

@[simp] theorem along_one (a b : P) : along a b 1 = of b :=
  SimpleFunc.ext fun ⟨_, _, lt_one⟩ => by simp [along_apply, lt_one]

@[simp] theorem along_self (a : P) (r) : along a a r = of a := SimpleFunc.piecewise_same ..

@[simp] theorem integrable (x : RandomPoint ℝ) : Integrable x := x.integrable_of_isFiniteMeasure

theorem integral_along (s t : ℝ) {r} (hr : r ∈ Set.Icc 0 1) :
    ∫ ω, along s t r ω = (1 - r) * s + r * t := by
  classical
  let A : Set (Set.Ico (0 : ℝ) 1) := (↑) ⁻¹' Set.Iio r
  have hA : MeasurableSet A := by measurability
  have chance : volume.real A = r := by
    simp [A, measureReal_def, volume_preimage_coe, Set.inter_comm, hr.1, hr.2]
  calc _ = (∫ _ in A, t) + ∫ _ in Aᶜ, s :=
        integral_piecewise hA integrableOn_const integrableOn_const
    _ = _ := by simp [chance, probReal_compl_eq_one_sub hA, add_comm]

end RandomPoint

namespace Functional

open RandomPoint

variable {F : Functional K P} {r u w : ℝ}

variable (F) in

structure IsMeanExtension (G : Functional K (RandomPoint P)) : Prop where
  comap_eq : G.comap of = F
  le_exp_mean (a) (x : RandomPoint ℝ) : (∀ ω, F.comap (· ω) a ≤ exp (x ω)) → G a ≤ exp (∫ ω, x ω)

theorem _root_.Tensor.TensorClass.finite_range_push (a : TensorClass K (RandomPoint P)) :
    (Set.range fun ω => a.push (· ω)).Finite := by
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  have places : (Set.range fun ω (X : Q) => X.1 ω).Finite :=
    (Set.Finite.pi' fun X : Q => X.1.finite_range).subset (by grind)
  simpa only [TensorClass.push_push, ← Set.range_comp, Function.comp_def] using
    places.image (TensorClass.push · (classOf T.partitions T.weight))

variable (F) in

def meanLogBounds : AddSubmonoid (TensorClass K (RandomPoint P) × ℝ) where
  carrier :=
    {q | ∃ x : RandomPoint ℝ, ∫ ω, x ω = q.2 ∧ ∀ ω, (q.1.push (· ω), x ω) ∈ F.logBounds}
  zero_mem' := ⟨0, by simp⟩
  add_mem'
    | ⟨x, eq, le⟩, ⟨y, eq', le'⟩ => ⟨x + y, by simp [integral_add, eq, eq'], fun ω => by
      simpa using add_mem (le ω) (le' ω)⟩

theorem le_exp_of_rel_meanLogBounds {b : TensorClass K P} {x}
    (cost : (b.push of, x) ≼ F.meanLogBounds) : F b ≤ exp x := by
  suffices rel : (b, x) ≼ F.logBounds from (F.isAsympMonotone.le_exp rel fun _ bound => bound :)
  refine cost.of_outcomes volume (ev := fun ω X => X ω) (fun _ => rfl)
    fun ⟨a, _⟩ ⟨y, mean, bound⟩ => ⟨y, y.integrable, mean, bound, ?_⟩
  exact (a.finite_range_push.prod y.finite_range).subset (Set.range_pair_subset ..)

private theorem meanLogBounds_of_const {a : TensorClass K (RandomPoint P)} {x : ℝ}
    (h : ∀ ω, F.comap (· ω) a ≤ exp x) : (a, x) ∈ F.meanLogBounds :=
  ⟨of x, by simp, h⟩

private theorem exists_rel_meanLogBounds (a : TensorClass K (RandomPoint P)) :
    ∃ x, (a, x) ≼ F.meanLogBounds := by
  let outcomes (ω : Set.Ico (0 : ℝ) 1) : TensorClass K P := a.push (· ω)
  have hfin : (Set.range outcomes).Finite := a.finite_range_push
  have hbounded : BddAbove ((fun b : TensorClass K P => F b) '' Set.range outcomes) :=
    (hfin.image (fun b : TensorClass K P => F b)).bddAbove
  obtain ⟨b, hb⟩ := hbounded
  have hupper (ω : Set.Ico (0 : ℝ) 1) : F.comap (· ω) a ≤ b := by
    change F (outcomes ω) ≤ b
    exact hb (Set.mem_image_of_mem _ (Set.mem_range_self ω))
  exact ⟨log b, isAsympRestriction_of_mem (meanLogBounds_of_const fun ω =>
    (hupper ω).trans (le_exp_log b))⟩

variable (F) in
theorem exists_isMeanExtension : ∃ G, F.IsMeanExtension G := by
  have old (q) (le : q ∈ F.logBounds) : (.push of q.1, q.2) ∈ F.meanLogBounds :=
    meanLogBounds_of_const (by simpa [Function.comp_def])
  have least (b x) : (.push of b, x) ≼ F.meanLogBounds → F b ≤ exp x := le_exp_of_rel_meanLogBounds
  obtain ⟨G, obeys, keeps⟩ : ∃ G : Functional K (RandomPoint P),
      F.meanLogBounds ≤ G.logBounds ∧ ∀ b, G (b.push of) = F b :=
    F.exists_comp_eq exists_rel_meanLogBounds (TensorClass.push of) old least
  exact ⟨G, {
    comap_eq := DFunLike.ext _ _ keeps
    le_exp_mean a x h := obeys (x := (a, _)) ⟨x, rfl, h⟩ }⟩

namespace IsMeanExtension

variable {G : Functional K (RandomPoint P)} (hG : F.IsMeanExtension G)
include hG

theorem dist_of (a b : P) : G.dist (of a) (of b) = F.dist a b := by rw [← hG.comap_eq, dist_comap]

theorem dist_le_mean {X Y} {x : RandomPoint ℝ} (h : ∀ ω, F.dist (X ω) (Y ω) ≤ x ω) :
    G.dist X Y ≤ ∫ ω, x ω := by
  have bound : G (.wire K X Y) ≤ exp (∫ ω, (log 2 • x) ω) :=
    hG.le_exp_mean _ _ (by simpa [mul_comm (log 2), log_pos] using h)
  simpa [integral_mul_const, mul_comm (log 2), log_pos] using bound

theorem comap_along_le (hr : r ∈ Set.Icc 0 1) {V : Type} {a c : V → P} {x s t}
    (ha : F.comap a x ≤ exp s) (hc : F.comap c x ≤ exp t) :
    G.comap (fun v => along (a v) (c v) r) x ≤ exp ((1 - r) * s + r * t) := by
  rw [← integral_along s t hr]
  refine hG.le_exp_mean (.push _ x) _ fun ω => ?_
  by_cases ω.1 < r <;> simp [along_apply, Function.comp_def, *]

theorem dist_along_le (hu : u ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (q a b : P) :
    G.dist (along q a u) (along q b w) ≤ 2 * F.dist a b + |w * F.dist q b - u * F.dist q a| := by
  wlog le : u ≤ w generalizing u w a b
  · rw [G.dist_comm, F.dist_comm a, abs_sub_comm]
    exact this hw hu b a (le_of_not_ge le)
  calc _ ≤ ∫ ω, (along 0 (F.dist a b - F.dist q b) u + along 0 (F.dist q b) w) ω := by
        refine hG.dist_le_mean fun ω => ?_
        simp only [SimpleFunc.coe_add, Pi.add_apply, along_apply]
        grind [dist_self]
    _ = u * (F.dist a b - F.dist q b) + w * F.dist q b := by
        simp [integral_add, integral_along, hu, hw]
    _ ≤ _ := by
        grw [← le_abs_self]
        nlinarith [F.dist_triangle q b a, F.dist_comm a b, F.dist_nonneg a b, hu.1, hu.2]

theorem isBetween_along (hr : r ∈ Set.Icc 0 1) (a b : P) :
    G.IsBetween r (of a) (along a b r) (of b) := by
  have left : G.dist (of a) (along a b r) ≤ r * F.dist a b := by
    simpa [abs_of_nonneg, hr.1, F.dist_nonneg] using hG.dist_along_le (u := 0) (by simp) hr a b b
  have right : G.dist (along a b r) (of b) ≤ (1 - r) * F.dist a b := by
    simpa [← one_sub_mul, abs_of_nonneg, hr.2, F.dist_nonneg] using
      hG.dist_along_le (w := 1) hr (by simp) a b b
  have triangle := G.dist_triangle (of a) (along a b r) (of b)
  constructor <;> rw [hG.dist_of] at * <;> linarith

end IsMeanExtension

end Functional

end Tensor
