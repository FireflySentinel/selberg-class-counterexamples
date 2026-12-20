module

public import Mathlib

@[expose] public section

open Filter Topology Set

theorem uniformContinuous_uncurry_of_dist_le {α β γ : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {f : α → β → γ}
    (h : ∀ a a' b b', dist (f a b) (f a' b') ≤
      dist a a' + dist b b') : UniformContinuous f.uncurry :=
  (LipschitzWith.uncurry (fun b => .mk_one fun a a' => by simpa using h a a' b b)
    fun a => .mk_one fun b b' => by simpa using h a a b b').uniformContinuous

theorem DenseRange.exists_continuous_extension {ι α β : Type*} [PseudoMetricSpace α]
    [MetricSpace β] [CompleteSpace β] {a : ι → α} {b : ι → β} (dense : DenseRange a)
    (dist_le : ∀ i j, dist (b i) (b j) ≤ dist (a i) (a j)) :
    ∃ f : α → β, Continuous f ∧ ∀ i, f (a i) = b i := by
  let := PseudoMetricSpace.induced a inferInstance
  have inducing : IsUniformInducing a := ⟨rfl⟩
  have uniform : UniformContinuous b := (LipschitzWith.mk_one dist_le).uniformContinuous
  exact ⟨_, (uniformContinuous_uniformly_extend inducing dense uniform).continuous,
    uniformly_extend_of_ind inducing dense uniform⟩

theorem Set.mem_uIcc_of_apply {α β : Type*} [Lattice α] [Lattice β] {e : α → β}
    (le_iff : ∀ {a b}, e a ≤ e b ↔ a ≤ b) {x y z : α} (mem : e z ∈ uIcc (e x) (e y)) :
    z ∈ uIcc x y :=
  have mono : Monotone e := fun _ _ => le_iff.2
  ⟨le_iff.1 ((mono.map_inf_le x y).trans mem.1), le_iff.1 (mem.2.trans (mono.le_map_sup x y))⟩

class IsSortingLattice (X : Type*) [PseudoMetricSpace X] [Lattice X] (p : outParam ℕ) : Prop where
  sort (x x' y y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ^ p + dist (x ⊔ y) (x' ⊔ y') ^ p ≤ dist x x' ^ p + dist y y' ^ p

namespace IsSortingLattice

variable {X : Type*} [PseudoMetricSpace X] [Lattice X] {p : ℕ} [IsSortingLattice X p] [NeZero p]
include p

theorem dist_inf_le (x x' y y' : X) : dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_left (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))

theorem dist_sup_le (x x' y y' : X) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_right (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))

instance (priority := 100) : TopologicalLattice X where
  continuous_inf := (uniformContinuous_uncurry_of_dist_le dist_inf_le).continuous
  continuous_sup := (uniformContinuous_uncurry_of_dist_le dist_sup_le).continuous

instance (priority := 100) [T2Space X] : OrderClosedTopology X :=
  ⟨by simpa only [← inf_eq_left] using isClosed_eq continuous_inf continuous_fst⟩

end IsSortingLattice

open IsSortingLattice

theorem completeSpace_of_monotone_or_antitone {L : Type*} [MetricSpace L] [Lattice L] {p : ℕ}
    [IsSortingLattice L p] [NeZero p]
    (converges : ∀ {u : ℕ → L}, Monotone u ∨ Antitone u → CauchySeq u →
      ∃ z, Tendsto u atTop (𝓝 z)) : CompleteSpace L := by
  refine Metric.complete_of_convergent_controlled_sequences (1 / 2 / 2 ^ ·) (fun _ => by positivity)
    fun u fast => ?_
  replace fast (n) : dist (u n) (u (n + 1)) < 1 / 2 / 2 ^ n := fast n _ _ le_rfl n.le_succ
  let j (n : ℕ) := partialSups fun k => u (n + k)
  have slow (n k : ℕ) : dist (j n k) (j n (k + 1)) ≤ 1 / 2 ^ n / 2 / 2 ^ k :=
    calc _ = dist (j n k ⊔ u (n + k)) (j n k ⊔ u (n + k + 1)) := by
          rw [sup_of_le_left (le_partialSups (fun k => u (n + k)) k), partialSups_add_one,
            add_assoc]
      _ ≤ 1 / 2 / 2 ^ (n + k) := by grw [dist_sup_le, dist_self, zero_add, fast]
      _ = _ := by ring
  choose J limit using fun n =>
    converges (.inl (j n).monotone) (cauchySeq_of_le_geometric_two (slow n))
  have near (n : ℕ) : dist (J n) (u n) ≤ 1 / 2 ^ n := by
    simpa [j, dist_comm] using dist_le_of_le_geometric_two_of_tendsto₀ (slow n) (limit n)
  have cauchy : CauchySeq J := cauchySeq_of_le_geometric_two (C := 4) fun n => by
    grw [dist_triangle4_right _ _ (u n), near, near, fast]
    exact le_of_eq (by ring)
  have lub (n : ℕ) : IsLUB (Set.range fun k => u (n + k)) (J n) := by
    simpa only [IsLUB, j, upperBounds_range_partialSups] using
      isLUB_of_tendsto_atTop (j n).monotone (limit n)
  have anti : Antitone J := antitone_nat_of_succ_le fun n =>
    (lub _).mono (lub n) (Set.range_subset_iff.2 fun k => ⟨1 + k, by simp [add_assoc]⟩)
  obtain ⟨z, hz⟩ := converges (.inr anti) cauchy
  exact ⟨z, hz.congr_dist <| squeeze_zero (fun _ => dist_nonneg) near <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

class ValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  val_mono : Monotone val

export ValuedLattice (val)

class MetricLattice (L : Type*) [Lattice L] extends ValuedLattice L, MetricSpace L where
  dist_eq : ∀ a b, dist a b = val (a ⊔ b) - val (a ⊓ b)
  val_mono := fun a b le => by
    simpa [le] using (dist_nonneg (x := a) (y := b)).trans_eq (dist_eq a b)

class CompleteMetricLattice (L : Type*) extends
    Lattice L, BoundedOrder L, MetricLattice L, CompleteSpace L where
  val_bot : val (⊥ : L) = 0

namespace MetricLattice

export ValuedLattice (val val_sup_add_val_inf val_mono)

variable {L L' : Type*} [Lattice L] [Lattice L'] {a b c : L}

section Valued

variable [ValuedLattice L]

theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  rw [← val_sup_add_val_inf (u ⊓ a), ← inf_inf_distrib_left]
  exact add_le_add_left (val_mono le_inf_sup) _

def relVal (a b : L) : ℝ := val a - val (a ⊓ b)

theorem relVal_nonneg (a b : L) : 0 ≤ relVal a b :=
  sub_nonneg.mpr (val_mono inf_le_left)

theorem relVal_eq_val_sup_sub (a b : L) : relVal a b = val (a ⊔ b) - val b := by
  rw [relVal]
  linarith [val_sup_add_val_inf a b]

theorem relVal_of_le (h : a ≤ b) : relVal a b = 0 := by
  rw [relVal, inf_of_le_left h, sub_self]

theorem relVal_of_ge (h : b ≤ a) : relVal a b = val a - val b := by
  rw [relVal, inf_eq_right.mpr h]

theorem val_sub_val (a b : L) : val a - val b = relVal a b - relVal b a := by
  rw [relVal, relVal, inf_comm b a]
  ring

theorem relVal_triangle (a b c : L) : relVal a c ≤ relVal a b + relVal b c := by
  simp only [relVal, inf_comm a b]
  linarith [val_inf_supermodular b a c, val_mono (inf_le_left : b ⊓ (a ⊔ c) ≤ b),
    val_mono (inf_le_right : b ⊓ (a ⊓ c) ≤ a ⊓ c)]

theorem relVal_mono {a a' b b' : L} (ha : a ≤ a') (hb : b' ≤ b) : relVal a b ≤ relVal a' b' := by
  linarith [relVal_triangle a a' b, relVal_triangle a' b' b, relVal_of_le ha, relVal_of_le hb]

theorem relVal_inf_le (a b b' : L) : relVal a (b ⊓ b') ≤ relVal a b + relVal a b' := by
  simp only [relVal]
  linarith [val_inf_supermodular a b b', val_mono (inf_le_left : a ⊓ (b ⊔ b') ≤ a)]

theorem relVal_le_of_le_sup (h : a ≤ b ⊔ c) : relVal a c ≤ relVal b c :=
  (relVal_mono h le_rfl).trans_eq (by simp [relVal_eq_val_sup_sub])

theorem relVal_le_of_inf_le (h : a ⊓ b ≤ c) : relVal a c ≤ relVal a b :=
  (relVal_mono le_rfl h).trans_eq (by simp [relVal])

theorem relVal_inf_add_relVal_sup_le (a b a' b' : L) :
    relVal (a ⊓ a') (b ⊓ b') + relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' := by
  have le : a ⊓ b ⊔ a' ⊓ b' ≤ (a ⊔ a') ⊓ (b ⊔ b') := by order
  simp only [relVal, inf_inf_inf_comm a a']
  linarith [val_mono le, val_sup_add_val_inf a a', val_sup_add_val_inf (a ⊓ b) (a' ⊓ b')]

theorem relVal_finset_inf_le_sum [OrderTop L] {ι : Type*} (s : Finset ι) (a : L) (b : ι → L) :
    relVal a (s.inf b) ≤ ∑ i ∈ s, relVal a (b i) :=
  s.apply_sup_le_sum (α := Lᵒᵈ) (f := relVal (L := L) a) (relVal_of_le le_top) (relVal_inf_le ..)

end Valued

variable [MetricLattice L] [MetricLattice L']

theorem dist_of_le (h : a ≤ b) : dist a b = val b - val a := by
  rw [dist_eq, sup_of_le_right h, inf_of_le_left h]

theorem eq_of_le_of_val_le (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  dist_le_zero.1 (by rwa [dist_of_le h, sub_nonpos])

instance (priority := 100) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y z hxz := by
    refine (eq_of_le_of_val_le (a := x ⊔ y ⊓ z) (by order) ?_).ge
    have join : (x ⊔ y) ⊓ z ⊔ y = x ⊔ y ⊓ z ⊔ y := by order
    have meet : (x ⊔ y) ⊓ z ⊓ y = (x ⊔ y ⊓ z) ⊓ y := by order
    rw [← add_le_add_iff_right (val y), ← val_sup_add_val_inf, join, meet, val_sup_add_val_inf]

theorem relVal_nonpos_iff : relVal a b ≤ 0 ↔ a ≤ b :=
  ⟨fun h => inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h)),
    fun h => (relVal_of_le h).le⟩

theorem tendsto_iff_tendsto_val {ι : Type*} {l : Filter ι} {u : ι → L}
    (h : ∀ i, u i ≤ a ∨ a ≤ u i) :
    Tendsto u l (𝓝 a) ↔ Tendsto (val ∘ u) l (𝓝 (val a)) := by
  have dist_val (i) : dist (u i) a = dist (val (u i)) (val a) := by
    rw [dist_eq, Real.dist_eq, ← max_sub_min_eq_abs']
    obtain le | le := h i <;> simp [le, val_mono le]
  simp only [Metric.tendsto_nhds, dist_val, Function.comp_apply]

theorem dist_eq_val_add_sub (a b : L) : dist a b = val a + val b - 2 * val (a ⊓ b) := by
  linarith [dist_eq a b, val_sup_add_val_inf a b]

theorem dist_add_dist_eq (low : (a ⊔ c) ⊓ b ≤ c) (high : c ≤ a ⊔ b) :
    dist a c + dist c b = dist a b := by
  have modular := val_sup_add_val_inf (a ⊔ c) b
  rw [show (a ⊔ c) ⊓ b = c ⊓ b by order, show a ⊔ c ⊔ b = a ⊔ b by order] at modular
  simp only [dist_eq_val_add_sub]
  linarith [val_sup_add_val_inf a c, val_sup_add_val_inf a b]

theorem dist_add_dist_sub_le {a' : L} (le : a' ≤ a) (h : a ⊓ b ≤ c) :
    dist a c + dist c b - dist a b ≤ dist a' c + dist c b - dist a' b := by
  have change : relVal (a ⊓ b) a' ≤ relVal (a ⊓ c) a' := relVal_mono (le_inf inf_le_left h) le_rfl
  simp only [dist_eq_val_add_sub, relVal, inf_right_comm a _ a', inf_of_le_right le] at change ⊢
  linarith

theorem relVal_eq_dist (a b : L) : relVal a b = dist (a ⊓ b) a := (dist_of_le inf_le_left).symm

theorem dist_eq_relVal_add_relVal (a b : L) : dist a b = relVal a b + relVal b a := by
  rw [dist_eq_val_add_sub, relVal, relVal, inf_comm b a]
  ring

instance (priority := 100) : IsSortingLattice L 1 where
  sort a b a' b' := by
    simp only [pow_one, dist_eq_relVal_add_relVal]
    linarith [relVal_inf_add_relVal_sup_le a b a' b', relVal_inf_add_relVal_sup_le b a b' a']

theorem lipschitzWith_val : LipschitzWith 1 (val : L → ℝ) := .of_le_add fun a b => by
  linarith [val_sub_val a b, dist_eq_relVal_add_relVal a b, relVal_nonneg b a]

theorem lipschitzWith_inf (u : L) : LipschitzWith 1 (u ⊓ ·) :=
  .mk_one fun a b => by simpa using dist_inf_le u u a b

@[fun_prop] theorem continuous_val : Continuous (val : L → ℝ) := lipschitzWith_val.continuous

theorem dist_apply_le_of_val_sub_le {f : L → L'} (hf : Monotone f)
    (gap : val (f (a ⊔ b)) - val (f (a ⊓ b)) ≤ val (a ⊔ b) - val (a ⊓ b)) :
    dist (f a) (f b) ≤ dist a b := by
  grw [dist_eq, dist_eq, ← gap, val_mono (hf.le_map_sup a b), val_mono (hf.map_inf_le a b)]

instance : MetricLattice Lᵒᵈ where
  toMetricSpace := inferInstance
  val (a : L) := -val a
  val_sup_add_val_inf (a b : L) := by
    change -val (a ⊓ b) + -val (a ⊔ b) = -val a + -val b
    linarith [val_sup_add_val_inf a b]
  dist_eq (a b : L) := (dist_eq a b).trans (neg_sub_neg _ _).symm

variable [CompleteSpace L]

instance : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›

section Net

variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] {u : ι → L} {C : ℝ}

theorem exists_tendsto_of_antitone (anti : Antitone u) (le : ∀ i, C ≤ val (u i)) :
    ∃ b, Tendsto u atTop (𝓝 b) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun η pos => ?_⟩)
  obtain ⟨n, almost_inf⟩ : ∃ n, val (u n) < (⨅ i, val (u i)) + η / 2 :=
    exists_lt_of_ciInf_lt (by linarith)
  have near : ∀ᶠ j in atTop, dist (u j) (u n) < η / 2 := (eventually_ge_atTop n).mono fun j ge => by
    linarith [dist_of_le (anti ge), ciInf_le ⟨C, forall_mem_range.2 le⟩ j]
  exact ⟨Metric.ball (u n) (η / 2), near, fun _ h _ h' =>
    Metric.ball_half_subset _ (Metric.mem_ball_comm.1 h') h⟩

theorem exists_tendsto_of_monotone (mono : Monotone u) (le : ∀ i, val (u i) ≤ C) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  exists_tendsto_of_antitone (L := Lᵒᵈ) mono fun i => neg_le_neg (le i)

end Net

instance (priority := 100) : SupConvergenceClass L where
  tendsto_coe_atTop_isLUB a s ha := by
    obtain trivial | directed := eq_or_neBot (atTop : Filter s)
    · simp [trivial]
    obtain ⟨_, _⟩ := atTop_neBot_iff.1 directed
    obtain ⟨b, hb⟩ := exists_tendsto_of_monotone (Subtype.mono_coe (· ∈ s))
      fun x => val_mono (ha.1 x.2)
    rwa [ha.unique (by simpa using isLUB_of_tendsto_atTop (Subtype.mono_coe (· ∈ s)) hb)]

instance (priority := 100) : InfConvergenceClass L :=
  ⟨SupConvergenceClass.tendsto_coe_atTop_isLUB (α := Lᵒᵈ)⟩

theorem exists_isLUB [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun F : Finset s => F.sup Subtype.val := fun _ _ => Finset.sup_mono
  obtain ⟨b, limit⟩ := exists_tendsto_of_monotone mono fun _ => val_mono le_top
  exact ⟨b, fun a ha => by simpa using mono.ge_of_tendsto limit {⟨a, ha⟩},
    fun c upper => le_of_tendsto' limit fun F => Finset.sup_le fun a _ => upper a.2⟩

end MetricLattice

namespace CompleteMetricLattice

open MetricLattice

noncomputable instance (priority := 100) {L : Type*} [i : CompleteMetricLattice L] :
    CompleteLattice L where
  __ := i
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := (exists_isLUB s).choose_spec
  isGLB_sInf s := isLUB_lowerBounds.1 (exists_isLUB (lowerBounds s)).choose_spec

variable {L : Type*} [CompleteMetricLattice L]

theorem val_nonneg (a : L) : 0 ≤ val a :=
  val_bot.symm.trans_le (val_mono bot_le)

theorem val_le_val_top (a : L) : val a ≤ val (⊤ : L) :=
  val_mono le_top

theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm

theorem eq_top_of_val_top_le {a : L} (h : val (⊤ : L) ≤ val a) : a = ⊤ :=
  eq_of_le_of_val_le le_top h

theorem val_sup_le (a b : L) : val (a ⊔ b) ≤ val a + val b := by
  linarith [val_sup_add_val_inf a b, val_nonneg (a ⊓ b)]

theorem val_finset_sup_le_sum {ι : Type*} (s : Finset ι) (a : ι → L) :
    val (s.sup a) ≤ ∑ i ∈ s, val (a i) :=
  s.apply_sup_le_sum val_bot (val_sup_le ..)

noncomputable instance (S : L) : CompleteMetricLattice (Iic S) where
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := dist_eq a.1 b.1
  val_bot := val_bot
  toCompleteSpace := isClosed_Iic.completeSpace_coe

end CompleteMetricLattice

section Hom

open MetricLattice CompleteMetricLattice

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

variable (L L') in

structure MetricLatticeHom extends BoundedOrderHom L L' where
  val_map : ∀ a, val (toFun a) = val a
  map_bot' := eq_bot_of_val_nonpos ((val_map ⊥).trans val_bot).le

instance : CoeFun (MetricLatticeHom L L') fun _ => L → L' := ⟨fun f => f.toFun⟩

theorem MetricLatticeHom.lipschitzWith (f : MetricLatticeHom L L') : LipschitzWith 1 (f : L → L') :=
  .mk_one fun _ _ => dist_apply_le_of_val_sub_le f.monotone' (by rw [f.val_map, f.val_map])

@[fun_prop]
theorem MetricLatticeHom.continuous (f : MetricLatticeHom L L') : Continuous (f : L → L') :=
  f.lipschitzWith.continuous

end Hom
