module

public import Lib.CatZero.Basic
public import Lib.ValuedLattice.RealFiltration.Lovasz

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

open IsSortingLattice

open Real in

theorem Real.integral_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ a, (|a| - R)⁺ * exp (C - |a|) = 2 * exp (C - R) := by
  calc _ = 2 * ∫ a in Ioi R, (a - R)⁺ * exp (C - a) := by
        rw [integral_comp_abs (f := fun a => (a - R)⁺ * exp (C - a)),
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hR)
            fun a mem => by simp [notMem_Ioi.1 mem.2]]
    _ = 2 * ∫ t in Ioi 0, exp (C - R) * (exp (-t) * t ^ (2 - 1 : ℝ)) := by
        rw [← (measurePreserving_add_right _ R).setIntegral_preimage_emb
          (measurableEmbedding_addRight R), preimage_add_const_Ioi, sub_self]
        exact congrArg _ <| setIntegral_congr_fun measurableSet_Ioi fun t (pos : 0 < t) => by
          norm_num [pos.le, exp_sub, exp_add, exp_neg]
          ring
    _ = _ := by rw [integral_const_mul, ← Gamma_eq_integral two_pos, Gamma_two, mul_one]

theorem Real.integrable_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable fun a => (|a| - R)⁺ * exp (C - |a|) :=
  .of_integral_ne_zero ((integral_posPart_mul_exp C hR).trans_ne (by positivity))

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}

theorem Antitone.integrable_mul_of_tails_le_exp (anti : Antitone s) {C : ℝ}
    (tails : ∀ a, tail s a ≤ Real.exp (C - |a|)) : Integrable fun a => |a| * tail s a :=
  anti.integrable_mul_tail (Real.integrable_posPart_mul_exp C le_rfl) 0
    fun a _ => by grw [tails, sub_zero, posPart_of_nonneg (abs_nonneg a)]

namespace RealFiltration

variable (x y z : RealFiltration L)

noncomputable def levelGap (q : ℝ × ℝ) : ℝ :=
  if q.2 < q.1 then relVal (x.step q.1) (y.step q.2) else relVal (y.step q.2) (x.step q.1)

theorem levelGap_nonneg (q : ℝ × ℝ) : 0 ≤ levelGap x y q :=
  ite_nonneg (relVal_nonneg ..) (relVal_nonneg ..)

theorem stronglyMeasurable_levelGap : StronglyMeasurable (levelGap x y) := by
  unfold levelGap
  simp only [relVal_eq_dist]
  exact .ite (by measurability) (by fun_prop) (by fun_prop)

theorem integral_levelGap_truncate (R : ℝ≥0) (a : ℝ) :
    ∫ b, levelGap x (x.truncate R) (a, b) = (|a| - R)⁺ * tail x.step a := by
  let I : Set ℝ := if a ≤ 0 then Icc a (-R) else Ioo R a
  have gap (b) : levelGap x (x.truncate R) (a, b) = I.indicator (fun _ => tail x.step a) b := by
    have nonneg := R.coe_nonneg
    rw [levelGap, step_truncate, tail_eq, Set.indicator]
    by_cases low : b ≤ -R
    ·
      grind [relVal, inf_top_eq, top_inf_eq]
    by_cases middle : b ≤ R
    ·
      grind [= relVal_of_le, x.antitone_step, Antitone]
    ·
      grind [relVal, inf_bot_eq, bot_inf_eq, val_bot]
  have measurable : MeasurableSet I := .ite' (by simp) (by simp)
  have length : volume I = .ofReal (|a| - R) := by grind [Real.volume_Icc, Real.volume_Ioo]
  simp [gap, measurable, Measure.real, length, ENNReal.toReal_ofReal', posPart_def]

theorem integrable_levelGap : Integrable (levelGap x y) := by
  let g (x : RealFiltration L) := {q : ℝ × ℝ | |q.2| ≤ |q.1|}.indicator fun q => tail x.step q.1
  have le (S T : L) : relVal S T ≤ val S ∧ relVal S T ≤ val (⊤ : L) - val T :=
    ⟨sub_le_self _ (val_nonneg _), by grw [relVal_eq_val_sup_sub, val_le_val_top (S ⊔ T)]⟩
  have bound : levelGap x y ≤ g x + g y ∘ Prod.swap := fun (a, b) => by
    grind [levelGap, tail_eq, tail_nonneg, Set.indicator, Pi.add_apply,
      le (x.step a) (y.step b), le (y.step b) (x.step a)]
  have integrable (x) : Integrable (g x) := by
    have line (a b) : g x (a, b) = (Icc (-|a|) |a|).indicator (fun _ => tail x.step a) b := by
      simp [g, Set.indicator, abs_le]
    have measurable : AEStronglyMeasurable (g x) :=
      x.integrable_tail.1.comp_fst.indicator (by measurability)
    refine (integrable_prod_iff measurable).2
      ⟨.of_forall fun a => by simp [line, integrable_indicator_iff], ?_⟩
    simpa [line, norm_indicator_eq_indicator_norm, add_mul, abs_of_nonneg (tail_nonneg _)] using
      x.integrable_mul.fun_add x.integrable_mul
  exact ((integrable x).add (integrable y).swap).mono_nonneg
    (stronglyMeasurable_levelGap ..).aestronglyMeasurable (.of_forall (levelGap_nonneg x y))
    (.of_forall bound)

@[irreducible] noncomputable instance : Dist (RealFiltration L) :=
  ⟨fun x y => √(2 * ∫ q, levelGap x y q)⟩

unseal instDist

protected theorem dist_nonneg : 0 ≤ dist x y := Real.sqrt_nonneg _

protected theorem dist_comm : dist x y = dist y x := by
  have off : ∀ᵐ q : ℝ × ℝ, q.2 ≠ q.1 :=
    (Measure.ae_prod_iff_ae_ae (by measurability)).2 (.of_forall fun a => Measure.ae_ne _ a)
  have swap : ∫ q, levelGap x y q = ∫ q, levelGap y x q := (integral_prod_swap _).symm.trans
    (integral_congr_ae (off.mono fun q ne => by grind [levelGap]))
  exact congr(√(2 * $swap))

theorem dist_sq_eq_integral : dist x y ^ 2 = 2 * ∫ q, levelGap x y q :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg (levelGap_nonneg x y)))

protected theorem dist_self : dist x x = 0 := by
  have gap (q) : levelGap x x q = 0 := by
    grind [levelGap, = relVal_of_le, x.antitone_step, Antitone]
  simpa [gap] using x.dist_sq_eq_integral x

theorem dist_truncate_sq_eq_integral (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 = 2 * ∫ a : ℝ, (|a| - R)⁺ * tail x.step a := by
  simp only [dist_sq_eq_integral, ← integral_levelGap_truncate]
  exact congrArg _ (integral_prod _ (integrable_levelGap ..))

theorem dist_zero_sq_eq_integral : dist x 0 ^ 2 = 2 * ∫ a, |a| * tail x.step a := by
  simpa [truncate_zero] using x.dist_truncate_sq_eq_integral 0

theorem dist_truncate_sq_le {C : ℝ} (tails : ∀ a, tail x.step a ≤ Real.exp (C - |a|)) (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 ≤ 4 * Real.exp (C - R) := by
  have le : ∫ a : ℝ, (|a| - R)⁺ * tail x.step a ≤ ∫ a : ℝ, (|a| - R)⁺ * Real.exp (C - |a|) :=
    integral_mono_of_nonneg (.of_forall fun a => mul_nonneg (posPart_nonneg _) (tail_nonneg a))
      (Real.integrable_posPart_mul_exp C R.coe_nonneg)
      (.of_forall fun a => mul_le_mul_of_nonneg_left (tails a) (posPart_nonneg _))
  linarith [x.dist_truncate_sq_eq_integral R, Real.integral_posPart_mul_exp C R.coe_nonneg]

theorem inner_indicator_sub_eq_integral_levelGap (a : ℝ) :
    ⟪indicator (x.step a), y⟫ - ⟪indicator (step 0 a), y⟫ =
      ∫ b, (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) := by
  let f (S : L) (b : ℝ) := val (S ⊓ y.step b) - val (S ⊓ step 0 b)
  have gaps (b) :
      (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) = f (x.step a) b - f (step 0 a) b := by
    simp only [f, levelGap, relVal, step_zero, Pi.add_apply, Pi.sub_apply]
    grind [inf_top_eq, inf_bot_eq, val_bot, inf_comm]
  simp only [gaps, f, integral_sub, integrable_val_inf_sub, inner_indicator_eq_lovasz_val_inf,
    lovasz]

theorem integrable_inner_indicator_sub :
    Integrable fun a => ⟪indicator (x.step a), y⟫ - ⟪indicator (step 0 a), y⟫ := by
  simp only [inner_indicator_sub_eq_integral_levelGap]
  exact (((x.integrable_levelGap 0).add (integrable_levelGap 0 y)).sub
    (x.integrable_levelGap y)).integral_prod_left

protected theorem inner_def : ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2 := by
  rw [y.dist_comm 0]
  simp only [inner_eq_lovasz x, lovasz, inner_indicator_sub_eq_integral_levelGap]
  rw [← integral_prod] <;>
    simp only [← Measure.volume_eq_prod, dist_sq_eq_integral, integral_sub', integral_add',
      Integrable.add, Integrable.sub, integrable_levelGap]
  ring

protected theorem inner_comm : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [RealFiltration.inner_def, RealFiltration.dist_comm, add_comm]

protected theorem inner_smul_right (t : ℝ≥0) : ⟪x, t • y⟫ = t * ⟪x, y⟫ := by
  rw [x.inner_comm, y.inner_smul_left, x.inner_comm]

theorem shift_inner (c : ℝ) : ⟪x.shift c, y⟫ = ⟪x, y⟫ + c * y.mean := by
  simpa only [← inner_eq_lovasz, inner_indicator_top, inner_indicator_bot, sub_zero] using
    lovasz_shift (⟪indicator ·, y⟫) (x.integrable_inner_indicator_sub y) c

theorem inner_shift (c : ℝ) : ⟪x, y.shift c⟫ = ⟪x, y⟫ + c * x.mean := by
  simp only [x.inner_comm, shift_inner]

noncomputable def normSqAddSub : ℝ := ⟪x, x⟫ + ⟪y, y⟫ + ⟪z, z⟫ + 2 * (⟪x, y⟫ - ⟪z, x⟫ - ⟪z, y⟫)

noncomputable def tripleGap (q : ℝ × ℝ) : ℝ :=
  dist (x.step q.1) (z.step (q.1 + q.2)) + dist (z.step (q.1 + q.2)) (y.step q.2) -
    dist (x.step q.1) (y.step q.2)

theorem tripleGap_eq : tripleGap x y z = (2 : ℝ) • (levelGap x 0 + levelGap 0 y - levelGap x y +
    (levelGap z x ∘ fun q => (q.1 + q.2, q.1)) + (levelGap z y ∘ fun q => (q.1 + q.2, q.2)) -
    levelGap z 0 ∘ fun q => (q.1 + q.2, q.2)) := by
  ext ⟨a, b⟩
  simp only [tripleGap, dist_eq_val_add_sub, levelGap, relVal, step_zero, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  grind [inf_top_eq, inf_bot_eq, val_bot, inf_comm]

theorem integrable_and_integral_tripleGap :
    Integrable (tripleGap x y z) ∧ normSqAddSub x y z = ∫ q, tripleGap x y z q := by
  have expansion : normSqAddSub x y z = dist x 0 ^ 2 + dist 0 y ^ 2 - dist x y ^ 2 +
      dist z x ^ 2 + dist z y ^ 2 - dist z 0 ^ 2 := by
    simp only [normSqAddSub, RealFiltration.inner_def, RealFiltration.dist_self,
      RealFiltration.dist_comm 0]
    ring
  have shear {φ : ℝ × ℝ → ℝ × ℝ} (hφ : MeasurePreserving φ) (u) :
      Integrable (levelGap z u ∘ φ) ∧ ∫ q, (levelGap z u ∘ φ) q = ∫ q, levelGap z u q :=
    have gap := integrable_levelGap z u
    ⟨hφ.integrable_comp_of_integrable gap, hφ.hasLaw.integral_comp gap.1⟩
  have first := shear (φ := fun q => (q.1 + q.2, q.1))
    (Measure.measurePreserving_swap.comp (measurePreserving_prod_add ..))
  have second := shear (φ := fun q => (q.1 + q.2, q.2)) (measurePreserving_add_prod ..)
  let I (u v : RealFiltration L) := ∫ q, levelGap u v q
  have termwise : Integrable (tripleGap x y z) ∧
      ∫ q, tripleGap x y z q = 2 * (I x 0 + I 0 y - I x y + I z x + I z y - I z 0) := by
    simp (maxDischargeDepth := 6) only [tripleGap_eq, integral_add', integral_sub', Pi.smul_apply,
      smul_eq_mul, integral_const_mul, Integrable.smul, Integrable.add, Integrable.sub,
      integrable_levelGap, first, second, I, and_self]
  simp only [expansion, dist_sq_eq_integral, I, termwise, true_and]
  ring

theorem normSqAddSub_nonneg : 0 ≤ normSqAddSub x y z := by
  rw [(integrable_and_integral_tripleGap ..).2]
  exact integral_nonneg fun _ => sub_nonneg.2 (dist_triangle ..)

noncomputable instance : PseudoMetricSpace (RealFiltration L) where
  dist_self := RealFiltration.dist_self
  dist_comm := RealFiltration.dist_comm
  dist_triangle x y z := by
    have cauchySchwarz : (dist x z ^ 2 - dist x y ^ 2 - dist y z ^ 2) / 2 ≤ dist x y * dist y z :=
      Real.le_mul_of_forall_two_mul_le_sq_add_sq (x.dist_nonneg y) (y.dist_nonneg z) fun t => by
        have expansion := normSqAddSub_nonneg (t • x) z ((t + 1) • y)
        simp only [normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
          y.inner_comm x, NNReal.coe_add, NNReal.coe_one] at expansion
        simp only [RealFiltration.inner_def, RealFiltration.dist_self] at expansion
        linarith
    exact le_of_sq_le_sq (by linarith) (add_nonneg (x.dist_nonneg y) (y.dist_nonneg z))

instance : IsSortingLattice (RealFiltration L) 2 where
  sort x x' y y' := by
    have gaps (q) : levelGap (x ⊓ y) (x' ⊓ y') q + levelGap (x ⊔ y) (x' ⊔ y') q ≤
        levelGap x x' q + levelGap y y' q := by
      simp only [levelGap]
      split_ifs <;> exact relVal_inf_add_relVal_sup_le ..
    simp only [dist_sq_eq_integral, ← mul_add, ← integral_add, integrable_levelGap]
    grw [integral_mono _ _ gaps] <;> exact (integrable_levelGap ..).add (integrable_levelGap ..)

variable {x y} in

theorem dist_mapLipschitz_le {L' : Type*} [CompleteMetricLattice L'] {f : BoundedOrderHom L L'}
    (lipschitz : LipschitzWith 1 f) :
    dist (x.mapLipschitz f lipschitz) (y.mapLipschitz f lipschitz) ≤ dist x y := by
  have mono := OrderHomClass.mono f
  have le (S T) := calc relVal (f S) (f T)
    _ ≤ relVal (f S) (f (S ⊓ T)) := relVal_mono le_rfl (mono inf_le_right)
    _ ≤ relVal S T := by simpa [relVal_eq_dist, mono inf_le_left] using lipschitz.dist_le_mul _ S
  have gaps (q) :
      levelGap (x.mapLipschitz f lipschitz) (y.mapLipschitz f lipschitz) q ≤ levelGap x y q := by
    simp only [levelGap]
    split_ifs <;> exact le ..
  grw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_integral, dist_sq_eq_integral,
    integral_mono (integrable_levelGap ..) (integrable_levelGap ..) gaps]

@[fun_prop] theorem continuous_mean : Continuous fun x : RealFiltration L => x.mean := by
  simp only [← inner_indicator_top, RealFiltration.inner_def]
  fun_prop

noncomputable instance : MetricSpace (RealFiltration L) where
  eq_of_dist_eq_zero {x y} zero := by
    have continuous : Continuous fun z => (x ⊔ z).mean - (x ⊓ z).mean := by fun_prop
    have means : (x ⊔ y).mean ≤ (x ⊓ y).mean := by
      simpa using ((Metric.inseparable_iff.2 zero).map continuous).eq.ge
    exact inf_eq_sup.1 (eq_of_le_of_mean_le inf_le_sup means)

variable {x y} in

theorem tendsto_of_tendsto_step {w : ℕ → RealFiltration L}
    (lim : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (x.step a)))
    (between : ∀ᵐ a, ∀ i, (w i).step a ∈ uIcc (y.step a) (x.step a)) : Tendsto w atTop (𝓝 x) := by
  have bound (i) : ∀ᵐ q, ‖levelGap (w i) x q‖ ≤ levelGap y x q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae between] with (a, b) between
    rw [Real.norm_of_nonneg (levelGap_nonneg ..), levelGap, levelGap]
    split_ifs with lt
    · exact relVal_le_of_le_sup (by grw [(between i).2, x.antitone_step lt.le])
    · exact relVal_le_of_inf_le
        (by grw [← (between i).1, x.antitone_step (not_lt.1 lt), inf_comm])
  have gaps : ∀ᵐ q, Tendsto (fun i => levelGap (w i) x q) atTop (𝓝 (levelGap x x q)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae lim] with q lim
    simp only [levelGap, relVal_eq_dist]
    split_ifs
    · exact (lim.inf_nhds tendsto_const_nhds).dist lim
    · exact (tendsto_const_nhds.inf_nhds lim).dist tendsto_const_nhds
  have integrals := tendsto_integral_of_dominated_convergence _
    (fun _ => (integrable_levelGap ..).1) (integrable_levelGap ..) bound gaps
  rw [tendsto_iff_dist_tendsto_zero, ← dist_self x]
  exact (integrals.const_mul 2).sqrt

theorem tendsto_truncate : Tendsto (fun R : ℕ => x.truncate R) atTop (𝓝 x) := by
  have late (a : ℝ) : ∀ᶠ R : ℕ in atTop, x.step a = (x.truncate R).step a :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|).mono fun R lt => by
      grind [step_truncate, NNReal.coe_natCast]
  have between (a) (R : ℕ) : (x.truncate R).step a ∈ uIcc (step 0 a) (x.step a) := by
    grind [step_truncate, step_zero, left_mem_uIcc, right_mem_uIcc, (R : ℝ≥0).coe_nonneg]
  exact tendsto_of_tendsto_step (.of_forall fun a => tendsto_const_nhds.congr' (late a))
    (.of_forall between)

theorem exists_tendsto_of_monotone_or_antitone {w : ℕ → RealFiltration L}
    (mono : Monotone w ∨ Antitone w) (bounded : Bornology.IsBounded (range w)) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  have steps (a) : ∃ S, Tendsto (w · |>.step a) atTop (𝓝 S) ∧
      ∀ n, (w n).step a ∈ uIcc ((w 0).step a) S := by
    obtain mono | anti := mono
    · exact ⟨_, tendsto_atTop_iSup fun _ _ le => mono le a,
        fun n => mem_uIcc_of_le (mono n.zero_le a) (le_iSup (w · |>.step a) n)⟩
    · exact ⟨_, tendsto_atTop_iInf fun _ _ le => anti le a,
        fun n => mem_uIcc_of_ge (iInf_le (w · |>.step a) n) (anti n.zero_le a)⟩
  choose s lim between using steps
  have anti : Antitone s :=
    fun a b le => le_of_tendsto_of_tendsto' (lim b) (lim a) fun n => (w n).antitone_step le
  let t (a : ℝ) := ⨅ b ∈ Iio a, s b
  have anti_t : Antitone t := fun _ _ le => biInf_mono (Iio_subset_Iio le)
  have left (a) : ContinuousWithinAt t (Iio a) a :=
    anti_t.continuousWithinAt_Iio_of_iInf_le <| le_iInf₂ fun c (lt : c < a) =>
      have ⟨b, low, high⟩ := exists_between lt
      iInf₂_le_of_le b high (iInf₂_le c low)
  have agree : ∀ᵐ a, s a = t a := by
    filter_upwards [anti.countable_not_continuousAt_of_val.ae_notMem volume] with a continuous
    exact tendsto_nhds_unique (not_not.1 continuous).continuousWithinAt (anti.tendsto_nhdsLT_iInf a)
  obtain ⟨C, le⟩ := bounded.subset_closedBall 0
  have moments (n) : ∫⁻ a, ‖|a| * tail (w n).step a‖ₑ ≤ .ofReal (C ^ 2 / 2) := by
    grw [← ofReal_integral_norm_eq_lintegral_enorm (w n).integrable_mul,
      ← Metric.mem_closedBall.1 (le (mem_range_self n)), dist_zero_sq_eq_integral]
    simp [abs_of_nonneg (tail_nonneg _)]
  have steps : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (t a)) := agree.mono fun a eq => eq ▸ lim a
  have tails : ∀ᵐ a, Tendsto (fun n => |a| * tail (w n).step a) atTop (𝓝 (|a| * tail t a)) :=
    steps.mono fun a lim => (lim.dist tendsto_const_nhds).const_mul _
  have moment := integrable_of_tendsto tails (w · |>.integrable_mul.1) <|
    ne_top_of_le_ne_top (by simp) (liminf_le_of_frequently_le' (.of_forall moments))
  let z : RealFiltration L := ⟨t, anti_t, left, moment⟩
  exact ⟨z, tendsto_of_tendsto_step steps (agree.mono fun a (eq : _ = z.step a) => eq ▸ between a)⟩

instance : CompleteSpace (RealFiltration L) :=
  completeSpace_of_monotone_or_antitone fun mono cauchy =>
    exists_tendsto_of_monotone_or_antitone mono cauchy.isBounded_range

end RealFiltration
