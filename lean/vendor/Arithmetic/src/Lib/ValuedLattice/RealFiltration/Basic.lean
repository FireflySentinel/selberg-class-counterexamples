module

public import Lib.ValuedLattice.Basic

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}

section

variable {ι : Type*} [LinearOrder ι] {s : ι → L} {a : ι}

theorem Antitone.tendsto_iff_val (hs : Antitone s) {l : Filter ι} :
    Tendsto s l (𝓝 (s a)) ↔ Tendsto (val ∘ s) l (𝓝 (val (s a))) :=
  tendsto_iff_tendsto_val fun b => (le_total a b).imp (hs ·) (hs ·)

variable [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι]

theorem Antitone.tendsto_nhdsLT_iInf {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] {s : ι → L} (hs : Antitone s) (a : ι) :
    Tendsto s (𝓝[<] a) (𝓝 (⨅ b ∈ Iio a, s b)) := by
  rw [← tendsto_comp_coe_Iio_atTop, iInf_subtype']
  exact tendsto_atTop_iInf (hs.comp_monotone (Subtype.mono_coe _))

theorem Antitone.continuousWithinAt_Iio_of_iInf_le (hs : Antitone s)
    (le : ⨅ b ∈ Iio a, s b ≤ s a) : ContinuousWithinAt s (Iio a) a :=
  (hs.tendsto_nhdsLT_iInf a).trans_eq <| by rw [le.antisymm (le_iInf₂ fun _ lt => hs lt.le)]

end

theorem Antitone.countable_not_continuousAt_of_val (hs : Antitone s) :
    {a | ¬ContinuousAt s a}.Countable := by
  simpa only [ContinuousAt, hs.tendsto_iff_val] using!
    (val_mono.comp_antitone hs).countable_not_continuousAt

theorem Antitone.stronglyMeasurable_of_val (hs : Antitone s) : StronglyMeasurable s :=
  .of_countable_not_continuousAt hs.countable_not_continuousAt_of_val

namespace MetricLattice

noncomputable def tail (s : ℝ → L) (a : ℝ) : ℝ := dist (s a) (if a ≤ 0 then ⊤ else ⊥)

theorem tail_nonneg (a : ℝ) : 0 ≤ tail s a := dist_nonneg

theorem tail_eq (a : ℝ) : tail s a = if a ≤ 0 then val (⊤ : L) - val (s a) else val (s a) := by
  split_ifs <;> simp [tail, dist_eq, val_bot, *]

theorem _root_.Antitone.integrable_mul_tail (hs : Antitone s) {w g : ℝ → ℝ} (hg : Integrable g)
    (R : ℝ) (le : ∀ a, R < |a| → |w a| * tail s a ≤ g a) (hw : Continuous w := by fun_prop) :
    Integrable fun a => |w a| * tail s a := by
  have measurable : StronglyMeasurable (tail s) := hs.stronglyMeasurable_of_val.dist
    (.ite measurableSet_Iic stronglyMeasurable_const stronglyMeasurable_const)
  have bounded (a) : |tail s a| ≤ |val (⊤ : L)| := by
    grind [tail_eq, val_nonneg, val_le_val_top (s a)]
  have locally : LocallyIntegrable (tail s) :=
    (locallyIntegrable_const (val (⊤ : L))).mono measurable.aestronglyMeasurable
      (.of_forall bounded)
  refine (locally.continuous_mul hw.abs).integrable_of_isBigO_cocompact
    (.of_norm_eventuallyLE ?_) (hg.integrableAtFilter _)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with a far
  simpa [abs_of_nonneg (tail_nonneg a)] using le a far

end MetricLattice

variable (L) in

structure RealFiltration where
  step : ℝ → L
  antitone_step : Antitone step
  continuousWithinAt_step : ∀ a, ContinuousWithinAt step (Iio a) a
  integrable_mul : Integrable fun a => |a| * tail step a

theorem Antitone.integrable_mul_of_mem_uIcc (anti : Antitone s) (x y : RealFiltration L)
    (between : ∀ a, s a ∈ uIcc (x.step a) (y.step a)) : Integrable fun a => |a| * tail s a := by
  have le (a) : tail s a ≤ tail x.step a + tail y.step a := by
    have modular := val_sup_add_val_inf (x.step a) (y.step a)
    simp only [tail_eq]
    split_ifs
    · have meet : val (x.step a ⊓ y.step a) ≤ val (s a) := val_mono (between a).1
      grind [val_le_val_top]
    · have join : val (s a) ≤ val (x.step a ⊔ y.step a) := val_mono (between a).2
      grind [val_nonneg]
  exact anti.integrable_mul_tail (x.integrable_mul.fun_add y.integrable_mul) (R := 0) fun a _ => by
    grw [le, mul_add]

namespace RealFiltration

noncomputable def ofInt {s : ℤ → L} (anti : Antitone s) {m n : ℤ} (top : s m = ⊤) (bot : s n = ⊥) :
    RealFiltration L where
  step a := s ⌈a⌉
  antitone_step := anti.comp_monotone Int.ceil_mono
  continuousWithinAt_step a := (tendsto_pure_nhds s _).comp <|
    (tendsto_ceil_left_pure_ceil a).mono_left (nhdsWithin_mono a Iio_subset_Iic_self)
  integrable_mul := by
    refine (anti.comp_monotone Int.ceil_mono).integrable_mul_tail (integrable_zero ..)
      (|(m : ℝ)| + |(n : ℝ)|) fun a far => ?_
    obtain nonpos | pos := le_or_gt a 0
    · have low : ⌈a⌉ ≤ m := Int.ceil_le.2 (by grind)
      simp [tail, nonpos, eq_top_mono (anti low) top]
    · have high : n ≤ ⌈a⌉ := Int.le_ceil_iff.2 (by grind)
      simp [tail, pos.not_ge, eq_bot_mono (anti high) bot]

def mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (x : RealFiltration L)
    (f : BoundedOrderHom L L') (lipschitz : LipschitzWith 1 f) : RealFiltration L' where
  step := f ∘ x.step
  antitone_step := (OrderHomClass.mono f).comp_antitone x.antitone_step
  continuousWithinAt_step a :=
    lipschitz.continuous.continuousAt.comp_continuousWithinAt (x.continuousWithinAt_step a)
  integrable_mul := by
    have le (a) : tail (f ∘ x.step) a ≤ tail x.step a := by
      simpa [tail, apply_ite f] using
        lipschitz.dist_le_mul (x.step a) (if a ≤ 0 then ⊤ else ⊥)
    exact ((OrderHomClass.mono f).comp_antitone x.antitone_step).integrable_mul_tail
      x.integrable_mul 0 fun a _ => by grw [le]

theorem step_injective : Function.Injective (step : RealFiltration L → ℝ → L) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

@[ext] theorem ext {x y : RealFiltration L} (h : ∀ a, x.step a = y.step a) : x = y :=
  step_injective (funext h)

@[fun_prop] theorem stronglyMeasurable_step (x : RealFiltration L) : StronglyMeasurable x.step :=
  x.antitone_step.stronglyMeasurable_of_val

theorem integrable_tail (x : RealFiltration L) : Integrable (tail x.step) := by
  simpa using x.antitone_step.integrable_mul_tail (w := 1) x.integrable_mul 1 fun a far =>
    mul_le_mul_of_nonneg_right (by simpa using far.le) (tail_nonneg a)

theorem integrable_sub_of_lipschitzWith (x y : RealFiltration L) {χ : L → ℝ} {C : ℝ≥0}
    (lipschitz : LipschitzWith C χ) : Integrable fun a => χ (x.step a) - χ (y.step a) := by
  have continuous := lipschitz.continuous
  have le (a) : dist (χ (x.step a)) (χ (y.step a)) ≤ C * (tail x.step a + tail y.step a) :=
    lipschitz.dist_le_mul_of_le (dist_triangle_right ..)
  exact ((x.integrable_tail.add y.integrable_tail).const_mul C).mono' (by fun_prop) (.of_forall le)

instance : Max (RealFiltration L) where
  max x y :=
    have anti := x.antitone_step.sup y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).sup (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

instance : Min (RealFiltration L) where
  min x y :=
    have anti := x.antitone_step.inf y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).inf (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

noncomputable instance : PartialOrder (RealFiltration L) := .lift step step_injective

noncomputable instance : Lattice (RealFiltration L) :=
  step_injective.lattice step .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

theorem le_def {x y : RealFiltration L} : x ≤ y ↔ ∀ a, x.step a ≤ y.step a := Iff.rfl

theorem step_sup (x y : RealFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl

theorem step_inf (x y : RealFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl

noncomputable def indicator (S : L) : RealFiltration L :=
  ofInt (s := fun k => if k ≤ 0 then ⊤ else if k ≤ 1 then S else ⊥) (m := 0) (n := 2)
    (fun k l le => by grind [le_top, bot_le]) rfl rfl

theorem step_indicator (S : L) (a : ℝ) :
    (indicator S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  simp [indicator, ofInt, Int.ceil_le]

noncomputable instance : Zero (RealFiltration L) := ⟨indicator ⊥⟩

theorem step_zero (a : ℝ) : (0 : RealFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ :=
  (step_indicator ⊥ a).trans (by rw [ite_self])

noncomputable def lovasz (χ : L → ℝ) (x : RealFiltration L) : ℝ :=
  ∫ a, χ (x.step a) - χ (step 0 a)

theorem lovasz_indicator (χ : L → ℝ) (S : L) : lovasz χ (indicator S) = χ S - χ ⊥ := by
  have box (a) : χ ((indicator S).step a) - χ (step 0 a) =
      (Ioc 0 1).indicator (fun _ => χ S - χ ⊥) a := by
    grind [step_indicator, step_zero, Set.indicator]
  simp [lovasz, box]

theorem lovasz_zero (χ : L → ℝ) : lovasz χ (0 : RealFiltration L) = 0 := by simp [lovasz]

theorem lovasz_mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (χ : L' → ℝ)
    (x : RealFiltration L) {f : BoundedOrderHom L L'} {lipschitz} :
    lovasz χ (x.mapLipschitz f lipschitz) = lovasz (χ ∘ f) x := by
  simp [lovasz, mapLipschitz, step_zero, apply_ite f]

noncomputable def mean (x : RealFiltration L) : ℝ := lovasz val x

theorem mean_sub_mean_eq_integral (x y : RealFiltration L) :
    x.mean - y.mean = ∫ a, (val (x.step a) - val (y.step a)) := by
  simp only [mean, lovasz, ← integral_sub, integrable_sub_of_lipschitzWith _ _ lipschitzWith_val,
    sub_sub_sub_cancel_right]

theorem mean_mono : Monotone (mean : RealFiltration L → ℝ) := fun x y le => by
  rw [← sub_nonneg, mean_sub_mean_eq_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (val_mono (le a))

theorem mean_sup_add_mean_inf (x y : RealFiltration L) :
    (x ⊔ y).mean + (x ⊓ y).mean = x.mean + y.mean := by
  rw [← sub_eq_sub_iff_add_eq_add, mean_sub_mean_eq_integral, mean_sub_mean_eq_integral]
  congr with a
  exact sub_eq_sub_iff_add_eq_add.2 (val_sup_add_val_inf ..)

noncomputable instance : ValuedLattice (RealFiltration L) where
  val := mean
  val_sup_add_val_inf := mean_sup_add_mean_inf
  val_mono := mean_mono

theorem val_eq_mean (x : RealFiltration L) : val x = x.mean := rfl

theorem relVal_step_mul_le (x y : RealFiltration L) {a b : ℝ} (le : b ≤ a) :
    relVal (x.step a) (y.step b) * (a - b) ≤ relVal x y := by
  have integrable : Integrable fun c => relVal (x.step c) (y.step c) :=
    x.integrable_sub_of_lipschitzWith (x ⊓ y) lipschitzWith_val
  have below (c) (mem : c ∈ Icc b a) :
      relVal (x.step a) (y.step b) ≤ relVal (x.step c) (y.step c) :=
    relVal_mono (x.antitone_step mem.2) (y.antitone_step mem.1)
  calc _ = relVal (x.step a) (y.step b) * volume.real (Icc b a) := by simp [le]
    _ ≤ ∫ c in Icc b a, relVal (x.step c) (y.step c) := setIntegral_ge_of_const_le_real
        measurableSet_Icc measure_Icc_lt_top.ne below integrable.integrableOn
    _ ≤ ∫ c, relVal (x.step c) (y.step c) :=
        setIntegral_le_integral integrable (.of_forall fun _ => relVal_nonneg ..)
    _ = _ := (mean_sub_mean_eq_integral x (x ⊓ y)).symm

theorem le_of_relVal_nonpos {x y : RealFiltration L} (h : relVal x y ≤ 0) : x ≤ y := fun a => by
  have earlier (b) (lt : b < a) : x.step a ≤ y.step b := relVal_nonpos_iff.1 <|
    nonpos_of_mul_nonpos_left ((x.relVal_step_mul_le y lt.le).trans h) (sub_pos.2 lt)
  exact ge_of_tendsto (y.continuousWithinAt_step a) (eventually_nhdsWithin_of_forall earlier)

theorem eq_of_le_of_mean_le {x y : RealFiltration L} (h : x ≤ y) (hmean : y.mean ≤ x.mean) :
    x = y :=
  h.antisymm (le_of_relVal_nonpos ((relVal_of_ge h).trans_le (sub_nonpos.2 hmean)))

def shift (x : RealFiltration L) (c : ℝ) : RealFiltration L :=
  have anti : Antitone (x.step <| · - c) := fun _ _ h => x.antitone_step (sub_le_sub_right h c)
  { step a := x.step (a - c)
    antitone_step := anti
    continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· - c)) (by fun_prop)
      fun _ lt => sub_lt_sub_right lt c
    integrable_mul := by
      refine anti.integrable_mul_tail ((x.integrable_mul.const_mul 2).comp_sub_right c) (2 * |c|)
        fun a far => ?_
      have moved : tail (x.step <| · - c) a = tail x.step (a - c) := by grind [tail]
      rw [moved, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by grind) (tail_nonneg _) }

theorem step_shift (x : RealFiltration L) (c a : ℝ) : (x.shift c).step a = x.step (a - c) :=
  rfl

theorem shift_zero (x : RealFiltration L) : x.shift 0 = x := by
  ext a
  rw [step_shift, sub_zero]

theorem shift_shift (x : RealFiltration L) (c d : ℝ) :
    (x.shift c).shift d = x.shift (c + d) := by
  ext a
  simp only [step_shift, sub_sub, add_comm]

theorem lovasz_shift (χ : L → ℝ) {x : RealFiltration L}
    (h : Integrable fun a => χ (x.step a) - χ (step 0 a)) (c : ℝ) :
    lovasz χ (x.shift c) = lovasz χ x + c * (χ ⊤ - χ ⊥) := by
  let f (a : ℝ) := χ (x.step a) - χ (step 0 a)
  let box (p q : ℝ) := (Ioc p q).indicator fun _ => χ ⊤ - χ ⊥
  have moved (a : ℝ) :
      χ ((x.shift c).step a) - χ (step 0 a) = f (a - c) + (box 0 c - box c 0) a := by
    grind [step_zero, step_shift, Set.indicator, Pi.sub_apply]
  have integrable (p q : ℝ) : Integrable (box p q) := by simp [box, integrable_indicator_iff]
  have gain : ∫ a, (box 0 c - box c 0) a = c * (χ ⊤ - χ ⊥) := by
    rw [integral_sub' (integrable 0 c) (integrable c 0)]
    simp [box, ← sub_mul]
  simp only [lovasz, moved]
  rw [integral_add (h.comp_sub_right c) ((integrable 0 c).sub (integrable c 0)),
    integral_sub_right_eq_self f, gain]

theorem mean_shift (x : RealFiltration L) (c : ℝ) :
    (x.shift c).mean = x.mean + c * val (⊤ : L) := by
  simpa [val_bot] using!
    lovasz_shift val (x.integrable_sub_of_lipschitzWith 0 lipschitzWith_val) c

noncomputable def const (c : ℝ) : RealFiltration L := shift 0 c

theorem step_const (c a : ℝ) : (const c : RealFiltration L).step a = if a ≤ c then ⊤ else ⊥ := by
  simp only [const, step_shift, step_zero, sub_nonpos]

theorem const_zero : (const 0 : RealFiltration L) = 0 := shift_zero 0

theorem const_mono : Monotone (const : ℝ → RealFiltration L) :=
  fun _ _ le a => antitone_step 0 (sub_le_sub_left le a)

theorem const_le_iff {x : RealFiltration L} {c : ℝ} : const c ≤ x ↔ x.step c = ⊤ := by
  refine ⟨fun le => by simpa [step_const] using le c, fun top a => ?_⟩
  rw [step_const]
  split_ifs with low
  · exact top.ge.trans (x.antitone_step low)
  · exact bot_le

theorem le_const_iff {x : RealFiltration L} {c : ℝ} : x ≤ const c ↔ ∀ a > c, x.step a = ⊥ :=
  le_def.trans (forall_congr' fun a => by by_cases ha : a ≤ c <;> simp [step_const, ha, ← not_le])

noncomputable instance : SMul ℝ≥0 (RealFiltration L) where
  smul t x := if ht : t = 0 then 0 else
    have pos : (0 : ℝ) < t := by positivity
    { step a := x.step (a / t)
      antitone_step _ _ h := x.antitone_step (by gcongr)
      continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· / (t : ℝ)))
        (by fun_prop) fun _ lt => div_lt_div_of_pos_right lt pos
      integrable_mul := by
        simpa [tail, div_le_iff₀ pos, abs_div, ← mul_assoc, mul_div_cancel₀ _ pos.ne'] using
          (x.integrable_mul.comp_div pos.ne').const_mul t }

theorem step_smul {t : ℝ≥0} (ht : t ≠ 0) (x : RealFiltration L) (a : ℝ) :
    (t • x).step a = x.step (a / t) :=
  congrArg (step · a) (dite_eq_right ht)

noncomputable instance : SMulWithZero ℝ≥0 (RealFiltration L) where
  zero_smul _ := dite_eq_left rfl
  smul_zero t := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact dite_eq_left rfl
    ext a
    simp only [step_smul ht.ne', step_zero, div_le_iff₀ (NNReal.coe_pos.2 ht), zero_mul]

theorem step_le_step_smul (t : ℝ≥0) (x : RealFiltration L) (a : ℝ) :
    x.step a ≤ (t • x).step (t * a) := by
  obtain rfl | ne := eq_or_ne t 0 <;> simp [step_zero, step_smul, *]

theorem lovasz_smul (χ : L → ℝ) (t : ℝ≥0) (x : RealFiltration L) :
    lovasz χ (t • x) = t * lovasz χ x := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [lovasz_zero]
  rw [lovasz, ← smul_zero t]
  simpa [lovasz, step_smul ht, -smul_zero] using
    Measure.integral_comp_div (fun a => χ (x.step a) - χ (step 0 a)) t

theorem mean_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).mean = t * x.mean :=
  lovasz_smul val t x

protected theorem smul_inf (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊓ y) = c • x ⊓ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_inf, step_smul ne]

theorem smul_le_smul_of_le (t : ℝ≥0) {x y : RealFiltration L} (h : x ≤ y) : t • x ≤ t • y :=
  Monotone.of_map_inf (RealFiltration.smul_inf t) h

theorem smul_shift (t : ℝ≥0) (x : RealFiltration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [shift_zero]
  · exact ext fun _ => by simp [step_shift, step_smul ht, sub_div, ht]

theorem smul_const (t : ℝ≥0) (c : ℝ) : t • (const c : RealFiltration L) = const (t * c) := by
  rw [const, smul_shift, smul_zero, const]

variable {x y : RealFiltration L} {R : ℝ} {𝒟 : Set L}

def IsBounded (x : RealFiltration L) (R : ℝ) : Prop := x ∈ Icc (const (-R)) (const R)

theorem IsBounded.mono (h : x.IsBounded R) {R' : ℝ} (le : R ≤ R') : x.IsBounded R' :=
  Icc_subset_Icc (const_mono (neg_le_neg le)) (const_mono le) h

theorem IsBounded.top (h : x.IsBounded R) : ∀ a ≤ -R, x.step a = ⊤ :=
  fun _ le => const_le_iff.1 ((const_mono le).trans h.1)

theorem IsBounded.bot (h : x.IsBounded R) : ∀ a > R, x.step a = ⊥ := le_const_iff.1 h.2

theorem IsBounded.smul (h : x.IsBounded R) (t : ℝ≥0) : (t • x).IsBounded (t * R) := by
  rw [IsBounded, ← mul_neg, ← smul_const, ← smul_const]
  exact ⟨smul_le_smul_of_le t h.1, smul_le_smul_of_le t h.2⟩

def StepsIn (x : RealFiltration L) (𝒟 : Set L) : Prop := ∀ a, x.step a ∈ 𝒟

theorem stepsIn_zero (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) : (0 : RealFiltration L).StepsIn 𝒟 :=
  fun a => by grind [step_zero]

theorem StepsIn.shift (h : x.StepsIn 𝒟) (c : ℝ) : (x.shift c).StepsIn 𝒟 :=
  fun _ => h _

theorem StepsIn.smul (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (t : ℝ≥0) :
    (t • x).StepsIn 𝒟 := by
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [zero_smul] using stepsIn_zero top bot
  · exact fun a => step_smul ht x a ▸ h (a / t)

def IsFinite (x : RealFiltration L) : Prop := (range x.step).Finite

theorem StepsIn.isFinite (h : x.StepsIn 𝒟) (finite : 𝒟.Finite) : x.IsFinite :=
  finite.subset (range_subset_iff.2 h)

theorem IsFinite.exists_stepsIn (h : x.IsFinite) :
    ∃ 𝒟 : Set L, 𝒟.Finite ∧ ⊤ ∈ 𝒟 ∧ ⊥ ∈ 𝒟 ∧ x.StepsIn 𝒟 :=
  ⟨insert ⊤ (insert ⊥ (range x.step)), (h.insert ⊥).insert ⊤, by simp, by simp, by simp [StepsIn]⟩

theorem IsFinite.smul (h : x.IsFinite) (t : ℝ≥0) : (t • x).IsFinite :=
  let ⟨_, finite, top, bot, steps⟩ := h.exists_stepsIn
  (steps.smul top bot t).isFinite finite

theorem IsFinite.shift (h : x.IsFinite) (c : ℝ) : (x.shift c).IsFinite :=
  (StepsIn.shift mem_range_self c).isFinite h

noncomputable def truncate (x : RealFiltration L) (R : ℝ≥0) : RealFiltration L :=
  x ⊓ const R ⊔ const (-R)

theorem step_truncate (x : RealFiltration L) (R : ℝ≥0) (a : ℝ) :
    (x.truncate R).step a = if a ≤ -R then ⊤ else if a ≤ R then x.step a else ⊥ := by
  simp only [truncate, step_sup, step_inf, step_const]
  split_ifs <;> simp

theorem truncate_zero : x.truncate 0 = 0 := by simp [truncate, const_zero]

theorem isBounded_truncate (x : RealFiltration L) (R : ℝ≥0) : (x.truncate R).IsBounded R :=
  ⟨le_sup_right, sup_le inf_le_right (const_mono (neg_le_self R.2))⟩

theorem StepsIn.truncate (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (R : ℝ≥0) :
    (x.truncate R).StepsIn 𝒟 := by
  intro a
  rw [step_truncate]
  split_ifs
  exacts [top, h a, bot]

end RealFiltration
