module

public import Lib.CatZero.Associativity
public import Lib.ValuedLattice.RealFiltration.Metric

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace CatZeroCone

variable {L : Type*} [CompleteMetricLattice L]

namespace RealFiltration

variable {x y z x' y' : RealFiltration L}

theorem sup_inf_le_iInf_sup (x y : RealFiltration L) (a b : ℝ) :
    let W := ⨅ t, x.step t ⊔ y.step (a + b - t)
    (x.step a ⊔ W) ⊓ y.step b ≤ W := le_iInf fun t => by
  obtain le | le := le_total t a
  · exact inf_le_of_left_le (sup_le (le_sup_of_le_left (x.antitone_step le)) (iInf_le _ t))
  · exact inf_le_of_right_le (le_sup_of_le_right (y.antitone_step (by linarith)))

theorem iInf_sup_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    ⨅ t, x.step t ⊔ y.step (a + b - t) ∈ uIcc (x.step a) (y.step b) :=
  ⟨(inf_le_inf_right _ le_sup_left).trans (sup_inf_le_iInf_sup ..), iInf_le_of_le a (by simp)⟩

@[irreducible] noncomputable instance : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ y.step (c - a) :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.shift a).antitone_step le) _
    { step c := ⨅ a, x.step a ⊔ y.step (c - a)
      antitone_step := anti
      continuousWithinAt_step c := by
        refine anti.continuousWithinAt_Iio_of_iInf_le (le_iInf fun a => ?_)
        exact ge_of_tendsto (tendsto_const_nhds.sup_nhds ((y.shift a).continuousWithinAt_step c))
          (eventually_nhdsWithin_of_forall fun b lt => iInf₂_le_of_le b lt (iInf_le _ a))
      integrable_mul := by
        refine anti.integrable_mul_of_mem_uIcc ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) fun c => ?_
        simpa only [add_halves, step_smul two_ne_zero] using!
          iInf_sup_mem_uIcc x y (c / 2) (c / 2) }

unseal instConeAdd

theorem step_coneAdd_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ∈ uIcc (x.step a) (y.step b) :=
  iInf_sup_mem_uIcc x y a b

theorem step_inf_step_le_step_coneAdd (x y : RealFiltration L) (a b : ℝ) :
    x.step a ⊓ y.step b ≤ (x ∔ y).step (a + b) :=
  (step_coneAdd_mem_uIcc ..).1

theorem step_coneAdd_le_sup (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ≤ x.step a ⊔ y.step b :=
  (step_coneAdd_mem_uIcc ..).2

theorem le_coneAdd (h : ∀ a b, z.step (a + b) ≤ x.step a ⊔ y.step b) : z ≤ x ∔ y :=
  fun c => le_iInf fun a => by simpa using! h a (c - a)

theorem map_step_coneAdd_le {L' : Type*} [CompleteMetricLattice L'] {f : L → L'}
    (map_sup : ∀ S T, f (S ⊔ T) = f S ⊔ f T) {u v : RealFiltration L'}
    (hx : ∀ a, f (x.step a) ≤ u.step a) (hy : ∀ a, f (y.step a) ≤ v.step a) (c : ℝ) :
    f ((x ∔ y).step c) ≤ (u ∔ v).step c :=
  le_iInf fun a => calc f ((x ∔ y).step c)
    _ ≤ f (x.step a ⊔ y.step (c - a)) := Monotone.of_map_sup map_sup (iInf_le _ a)
    _ = f (x.step a) ⊔ f (y.step (c - a)) := map_sup ..
    _ ≤ u.step a ⊔ v.step (c - a) := sup_le_sup (hx a) (hy _)

theorem coneAdd_mono (hx : x ≤ x') (hy : y ≤ y') : x ∔ y ≤ x' ∔ y' :=
  map_step_coneAdd_le (f := id) (fun _ _ => rfl) hx hy

theorem normSqAddSub_coneAdd (x y : RealFiltration L) : normSqAddSub x y (x ∔ y) = 0 := by
  have gap (q) : tripleGap x y (x ∔ y) q = 0 :=
    sub_eq_zero.2 (dist_add_dist_eq (sup_inf_le_iInf_sup ..) (step_coneAdd_le_sup ..))
  simp [integrable_and_integral_tripleGap, gap]

theorem normSqAddSub_shift (x y z : RealFiltration L) (c : ℝ) :
    normSqAddSub (x.shift c) y z =
      normSqAddSub x y z + 2 * c * (x.mean + y.mean - z.mean) + c ^ 2 * val (⊤ : L) := by
  simp only [normSqAddSub, shift_inner, inner_shift, mean_shift]
  ring

theorem mean_coneAdd (x y : RealFiltration L) : (x ∔ y).mean = x.mean + y.mean := by
  have nonneg (t : ℝ) :
      0 ≤ val (⊤ : L) * (t * t) + 2 * (x.mean + y.mean - (x ∔ y).mean) * t + 0 := by
    linarith [normSqAddSub_nonneg (x.shift t) y (x ∔ y), normSqAddSub_shift x y (x ∔ y) t,
      normSqAddSub_coneAdd x y]
  simpa [discrim, sub_eq_zero, eq_comm (a := (x ∔ y).mean)] using discrim_le_zero nonneg

protected theorem inner_coneAdd_self_le (x y : RealFiltration L) :
    ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫ := by
  set s := x ∔ y
  set N := ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := 2 * N) fun t => ?_)
  have grown : normSqAddSub ((t + 1) • x) ((t + 1) • y) s =
      (t + 1) * normSqAddSub x y s + t * (N - ⟪s, s⟫) + t ^ 2 * N := by
    simp only [N, normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
      NNReal.coe_add, NNReal.coe_one]
    ring
  rw [normSqAddSub_coneAdd] at grown
  linarith [normSqAddSub_nonneg ((t + 1) • x) ((t + 1) • y) s]

noncomputable def restrict (x : RealFiltration L) (S : L) : RealFiltration (Iic S) :=
  x.mapLipschitz
    { toFun T := ⟨S ⊓ T, inf_le_left⟩
      monotone' _ _ le := inf_le_inf_left S le
      map_top' := Subtype.ext (inf_top_eq S)
      map_bot' := Subtype.ext (inf_bot_eq S) }
    ((lipschitzWith_inf S).subtype_mk _)

theorem mean_restrict (x : RealFiltration L) (S : L) : (x.restrict S).mean = ⟪indicator S, x⟫ :=
  (lovasz_mapLipschitz val x).trans (inner_indicator_eq_lovasz_val_inf x S).symm

theorem restrict_coneAdd_restrict_le (x y : RealFiltration L) (S : L) :
    x.restrict S ∔ y.restrict S ≤ (x ∔ y).restrict S := fun c =>
  le_inf (step _ c : Iic S).2 <| map_step_coneAdd_le (fun _ _ => rfl)
    (fun _ => inf_le_right) (fun _ => inf_le_right) c

theorem integrable_and_inner_coneAdd_sub (x y z : RealFiltration L) :
    let δ (w : RealFiltration L) := ⟪w, x ∔ y⟫ - (⟪w, x⟫ + ⟪w, y⟫)
    Integrable (fun a => δ (indicator (z.step a))) ∧ δ z = ∫ a, δ (indicator (z.step a)) := by
  intro δ
  let f (u : RealFiltration L) (a : ℝ) := ⟪indicator (z.step a), u⟫ - ⟪indicator (step 0 a), u⟫
  have integrable (u) : Integrable (f u) := integrable_inner_indicator_sub z u
  have integral (u) : ⟪z, u⟫ = ∫ a, f u a := inner_eq_lovasz z u
  have cancel (a) : δ (indicator (step 0 a)) = 0 := by
    rw [step_zero]
    split_ifs <;> simp [δ, inner_indicator_top, inner_indicator_bot, mean_coneAdd]
  have layers (a) : δ (indicator (z.step a)) = f (x ∔ y) a - (f x a + f y a) := by
    linear_combination cancel a
  have sum : Integrable fun a => f x a + f y a := (integrable x).add (integrable y)
  rw [funext layers, integral_sub (integrable _) sum, integral_add (integrable x) (integrable y)]
  exact ⟨(integrable _).sub sum, by simp only [δ, integral]⟩

protected theorem inner_add_inner_le (z x y : RealFiltration L) :
    ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫ := by
  have steps (S : L) : ⟪indicator S, x⟫ + ⟪indicator S, y⟫ ≤ ⟪indicator S, x ∔ y⟫ := by
    simpa only [mean_coneAdd, mean_restrict] using mean_mono (restrict_coneAdd_restrict_le x y S)
  have ⟨_, defect⟩ := integrable_and_inner_coneAdd_sub x y z
  exact sub_nonneg.1 ((integral_nonneg fun a => sub_nonneg.2 (steps _)).trans_eq defect.symm)

noncomputable instance : CatZeroCone (RealFiltration L) where
  inner_eq := RealFiltration.inner_def
  inner_smul_left t x y := x.inner_smul_left y t
  inner_add_inner_le := RealFiltration.inner_add_inner_le
  inner_coneAdd_self_le := RealFiltration.inner_coneAdd_self_le

theorem add_le_mean (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    x.mean + y.mean ≤ z.mean := by
  set d := x.mean + y.mean - z.mean
  have lower (t : ℝ≥0) : 2 * (t * d) ≤ t ^ 2 * val (⊤ : L) := by
    let x' := x.shift (-t)
    have gaps : tripleGap x y z ≤ tripleGap x' y z :=
      fun q => dist_add_dist_sub_le (x.antitone_step (by simp)) (h ..)
    have integrals : normSqAddSub x y z ≤ normSqAddSub x' y z := by
      have ⟨integrable, eq⟩ := integrable_and_integral_tripleGap x y z
      have ⟨integrable', eq'⟩ := integrable_and_integral_tripleGap x' y z
      linarith [integral_mono integrable integrable' gaps]
    have change : normSqAddSub x' y z = normSqAddSub x y z - 2 * (t * d) + t ^ 2 * val (⊤ : L) := by
      rw [normSqAddSub_shift]
      ring
    linarith
  exact sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul lower)

theorem coneAdd_le (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : x ∔ y ≤ z :=
  inf_eq_left.1 <| eq_of_le_of_mean_le inf_le_left <| (mean_coneAdd x y).trans_le <|
    add_le_mean fun a b => le_inf (step_inf_step_le_step_coneAdd ..) (h a b)

theorem eq_coneAdd_of_step_mem_uIcc
    (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b)) : z = x ∔ y :=
  (le_coneAdd (between · · |>.2)).antisymm (coneAdd_le (between · · |>.1))

theorem shift_coneAdd_shift (x y : RealFiltration L) (c d : ℝ) :
    x.shift c ∔ y.shift d = (x ∔ y).shift (c + d) :=
  .symm <| eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [step_shift, add_sub_add_comm] using step_coneAdd_mem_uIcc x y (a - c) (b - d)

theorem coneAdd_shift (x y : RealFiltration L) (c : ℝ) :
    x ∔ y.shift c = (x ∔ y).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y 0 c

theorem shift_coneAdd (x y : RealFiltration L) (c : ℝ) :
    x.shift c ∔ y = (x ∔ y).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y c 0

theorem coneAdd_const (x : RealFiltration L) (c : ℝ) : x ∔ const c = x.shift c := by
  rw [const, coneAdd_shift, CatZeroCone.coneAdd_zero]

theorem inner_const_right (x : RealFiltration L) (c : ℝ) : ⟪x, const c⟫ = c * x.mean := by
  simp [const, inner_shift]

end RealFiltration
