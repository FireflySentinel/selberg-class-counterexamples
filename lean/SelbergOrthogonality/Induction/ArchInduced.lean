module

public import SelbergDefinitions.Induction.ArchInduced
public import SelbergOrthogonality.Induction.ArchDiscrete
public import SelbergOrthogonality.Induction.ArchIwasawa
public import SelbergOrthogonality.Induction.ArchTempered
public import SelbergOrthogonality.Induction.ArchCasimir
public import SelbergDefinitions.Statement.Langlands
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set Finset Filter
open scoped ContDiff ComplexConjugate NNReal
open Selberg.Automorphic Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchInduced

section XiAndBlocks

theorem modCharR_two (b : GL (Fin 2) ℝ) :
    modCharR 2 b = (b : Selberg.Automorphic.Measure.Mat 2) 0 0 /
      (b : Selberg.Automorphic.Measure.Mat 2) 1 1 := by
  unfold modCharR
  rw [Fin.prod_univ_two]
  have h0 : ((2 : ℕ) : ℝ) - 1 - 2 * ((0 : Fin 2).val : ℝ) = 1 := by norm_num
  have h1 : ((2 : ℕ) : ℝ) - 1 - 2 * ((1 : Fin 2).val : ℝ) = -1 := by norm_num
  rw [h0, h1, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]

theorem Xi2_eq_XiR (g : RealG 2) : Xi2 g = XiR 2 g := by
  unfold Xi2 XiR
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← Real.sqrt_eq_rpow, modCharR2_two (tri_mem _), modCharR_two]

theorem modCharR_one_dim (b : GL (Fin 1) ℝ) : modCharR 1 b = 1 := by
  unfold modCharR
  rw [Fin.prod_univ_one]
  have h0 : ((1 : ℕ) : ℝ) - 1 - 2 * ((0 : Fin 1).val : ℝ) = 0 := by norm_num
  rw [h0, Real.rpow_zero]

theorem XiR_one_dim (g : GL (Fin 1) ℝ) : XiR 1 g = 1 := by
  unfold XiR
  have h : (fun k : Ksub 1 => Real.sqrt (modCharR 1 (tri ((k : GL (Fin 1) ℝ) * g)))) =
      fun _ => (1 : ℝ) := by
    funext k
    rw [modCharR_one_dim, Real.sqrt_one]
  rw [h]
  simp

theorem sum_blockDim_eq (A : List WeilBlock) :
    ∑ r : Fin A.length, blockDim A r = (A.map WeilBlock.dim).sum := by
  induction A with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, blockDim, List.get_eq_getElem,
      List.map_cons, List.sum_cons]
    exact congrArg (b.dim + ·) ih

theorem sum_blockDim {n : ℕ} {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n) :
    ∑ r : Fin A.length, blockDim A r = n :=
  (sum_blockDim_eq A).trans hdim

theorem blockDim_eq_one_or_two (A : List WeilBlock) (r : Fin A.length) :
    blockDim A r = 1 ∨ blockDim A r = 2 := by
  unfold blockDim
  cases A.get r with
  | one _ _ => exact Or.inl rfl
  | two _ _ => exact Or.inr rfl

theorem twoWeight_ge_two {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (i : TwoIdx A) :
    2 ≤ twoWeight A i := by
  unfold twoWeight blockWeight
  have hmem : A.get i.1 ∈ A := List.get_mem A i.1
  have hd : (A.get i.1).dim = 2 := i.2
  cases h : A.get i.1 with
  | one t e =>
    rw [h] at hd
    simp [WeilBlock.dim] at hd
  | two k t =>
    rw [h] at hmem
    exact hwt k t hmem

theorem castGL_entry {a b : ℕ} (h : a = b) (g : GL (Fin a) ℝ) (i j : Fin b) :
    ((castGL h g : GL (Fin b) ℝ) : Selberg.Automorphic.Measure.Mat b) i j =
      (g : Selberg.Automorphic.Measure.Mat a) (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h; rfl

theorem XiR_castGL {a b : ℕ} (h : a = b) (g : GL (Fin a) ℝ) :
    XiR b (castGL h g) = XiR a g := by
  subst h; rfl

theorem castGL_mem_Bsub {a b : ℕ} (h : a = b) {g : GL (Fin a) ℝ} (hg : g ∈ Bsub a) :
    castGL h g ∈ Bsub b := by
  subst h; exact hg

theorem leviTwo_one {A : List WeilBlock} (i : TwoIdx A) :
    leviTwo (1 : LeviG (blockDim A)) i = 1 :=
  map_one (castGL i.2)

theorem leviTwo_mul {A : List WeilBlock} (M₁ M₂ : LeviG (blockDim A)) (i : TwoIdx A) :
    leviTwo (M₁ * M₂) i = leviTwo M₁ i * leviTwo M₂ i :=
  map_mul (castGL i.2) (M₁ i.1) (M₂ i.1)

theorem leviOne_one {A : List WeilBlock} (r : OneIdx A) :
    leviOne (1 : LeviG (blockDim A)) r = 1 := by
  unfold leviOne
  change ((castGL r.2 (1 : GL (Fin (blockDim A r.1)) ℝ) : GL (Fin 1) ℝ) :
    Selberg.Automorphic.Measure.Mat 1) 0 0 = 1
  rw [map_one]
  simp

theorem leviOne_mul {A : List WeilBlock} (M₁ M₂ : LeviG (blockDim A)) (r : OneIdx A) :
    leviOne (M₁ * M₂) r = leviOne M₁ r * leviOne M₂ r := by
  unfold leviOne
  change ((castGL r.2 (M₁ r.1 * M₂ r.1) : GL (Fin 1) ℝ) :
    Selberg.Automorphic.Measure.Mat 1) 0 0 = _
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem leviOne_ne_zero {A : List WeilBlock} (M : LeviG (blockDim A)) (r : OneIdx A) :
    leviOne M r ≠ 0 := by
  have hd : ((castGL r.2 (M r.1) : GL (Fin 1) ℝ) : Selberg.Automorphic.Measure.Mat 1).det ≠ 0 :=
    (Matrix.isUnits_det_units (castGL r.2 (M r.1))).ne_zero
  simpa [leviOne, Matrix.det_fin_one] using hd

theorem sgnR_one : sgnR 1 = 1 := by
  simp [sgnR]

theorem sgnR_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : sgnR (a * b) = sgnR a * sgnR b := by
  rw [sgnR_eq_abs_div (mul_ne_zero ha hb), sgnR_eq_abs_div ha, sgnR_eq_abs_div hb, abs_mul,
    mul_div_mul_comm]

theorem sgnR_abs {a : ℝ} (ha : a ≠ 0) : |sgnR a| = 1 := by
  rw [sgnR_eq_abs_div ha, abs_div, abs_abs, div_self (abs_ne_zero.mpr ha)]

theorem sgnR_sq {a : ℝ} (ha : a ≠ 0) : sgnR a * sgnR a = 1 := by
  rw [sgnR_eq_abs_div ha, div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 ha)]

end XiAndBlocks

section PolydiskModel

theorem mem_closedBall_polyVar_iff {A : List WeilBlock} {w : PolyVar A} :
    w ∈ Metric.closedBall (0 : PolyVar A) 1 ↔ ∀ i : TwoIdx A, ‖w i‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]

theorem mem_ball_polyVar_iff {A : List WeilBlock} {w : PolyVar A} :
    w ∈ Metric.ball (0 : PolyVar A) 1 ↔ ∀ i : TwoIdx A, ‖w i‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]

theorem eqOn_closedBall_polyVar_of_ball {A : List WeilBlock} {f₁ f₂ : PolyVar A → ℂ}
    (hc₁ : ContinuousOn f₁ (Metric.closedBall 0 1))
    (hc₂ : ContinuousOn f₂ (Metric.closedBall 0 1))
    (h : EqOn f₁ f₂ (Metric.ball 0 1)) : EqOn f₁ f₂ (Metric.closedBall 0 1) := by
  intro w hw
  let u : ℕ → PolyVar A := fun m => ((1 - ((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) • w
  have hu_ball : ∀ m : ℕ, u m ∈ Metric.ball (0 : PolyVar A) 1 := by
    intro m
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real]
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hinv_lt : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hsub_pos : 0 < 1 - ((m : ℝ) + 2)⁻¹ := by linarith
    have hsub_lt : 1 - ((m : ℝ) + 2)⁻¹ < 1 := by
      have : 0 < ((m : ℝ) + 2)⁻¹ := inv_pos.mpr hpos
      linarith
    rw [Real.norm_of_nonneg hsub_pos.le]
    have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (mul_le_of_le_one_right hsub_pos.le hw1).trans_lt hsub_lt
  have hu_tend : Tendsto u atTop (𝓝[Metric.closedBall (0 : PolyVar A) 1] w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m => Metric.ball_subset_closedBall (hu_ball m))
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ => ((1 - ((m : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have h3 : Tendsto (fun m : ℕ => ((1 - ((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) • w) atTop
        (𝓝 (((1 : ℝ) : ℂ) • w)) :=
      h2.smul (tendsto_const_nhds (x := w))
    simpa [u] using h3
  have ht1 : Tendsto (fun m => f₁ (u m)) atTop (𝓝 (f₁ w)) := (hc₁ w hw).tendsto.comp hu_tend
  have ht2 : Tendsto (fun m => f₂ (u m)) atTop (𝓝 (f₂ w)) := (hc₂ w hw).tendsto.comp hu_tend
  have heq : (fun m => f₁ (u m)) = (fun m => f₂ (u m)) := funext fun m => h (hu_ball m)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

@[ext]
theorem SmoothLevi.ext {A : List WeilBlock} {F₁ F₂ : SmoothLevi A}
    (h : ∀ s, ∀ w ∈ Metric.ball (0 : PolyVar A) 1, F₁.toFun s w = F₂.toFun s w) : F₁ = F₂ := by
  have hcl : ∀ s, EqOn (F₁.toFun s) (F₂.toFun s) (Metric.closedBall 0 1) := fun s =>
    eqOn_closedBall_polyVar_of_ball (F₁.smooth s).continuousOn (F₂.smooth s).continuousOn (h s)
  cases F₁ with | mk f₁ hh₁ hs₁ hz₁ =>
  cases F₂ with | mk f₂ hh₂ hs₂ hz₂ =>
  congr
  funext s w
  by_cases hw : ‖w‖ ≤ 1
  · exact hcl s (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  · rw [hz₁ s w (not_le.mp hw), hz₂ s w (not_le.mp hw)]

instance (A : List WeilBlock) : Zero (SmoothLevi A) where
  zero :=
    { toFun := fun _ _ => 0
      holo := fun _ => differentiableOn_const 0
      smooth := fun _ => contDiffOn_const
      zero_out := fun _ _ _ => rfl }

instance (A : List WeilBlock) : Neg (SmoothLevi A) where
  neg F :=
    { toFun := fun s w => -F.toFun s w
      holo := fun s => (F.holo s).neg
      smooth := fun s => (F.smooth s).neg
      zero_out := fun s w hw => by simp [F.zero_out s w hw] }

instance (A : List WeilBlock) : Add (SmoothLevi A) where
  add F₁ F₂ :=
    { toFun := fun s w => F₁.toFun s w + F₂.toFun s w
      holo := fun s => (F₁.holo s).add (F₂.holo s)
      smooth := fun s => (F₁.smooth s).add (F₂.smooth s)
      zero_out := fun s w hw => by simp [F₁.zero_out s w hw, F₂.zero_out s w hw] }

@[simp]
theorem SmoothLevi.add_toFun {A : List WeilBlock} (F₁ F₂ : SmoothLevi A)
    (s : SignChoice A) (w : PolyVar A) :
    (F₁ + F₂).toFun s w = F₁.toFun s w + F₂.toFun s w := rfl

instance (A : List WeilBlock) : Sub (SmoothLevi A) where
  sub F₁ F₂ := F₁ + -F₂

@[simp]
theorem SmoothLevi.sub_toFun {A : List WeilBlock} (F₁ F₂ : SmoothLevi A)
    (s : SignChoice A) (w : PolyVar A) :
    (F₁ - F₂).toFun s w = F₁.toFun s w - F₂.toFun s w := by
  change F₁.toFun s w + -F₂.toFun s w = _
  ring

instance (A : List WeilBlock) : SMul ℂ (SmoothLevi A) where
  smul c F :=
    { toFun := fun s w => c * F.toFun s w
      holo := fun s => (differentiableOn_const c).mul (F.holo s)
      smooth := fun s => contDiffOn_const.mul (F.smooth s)
      zero_out := fun s w hw => by simp [F.zero_out s w hw] }

@[simp]
theorem SmoothLevi.smul_toFun {A : List WeilBlock} (c : ℂ) (F : SmoothLevi A)
    (s : SignChoice A) (w : PolyVar A) : (c • F).toFun s w = c * F.toFun s w := rfl

instance (A : List WeilBlock) : AddCommGroup (SmoothLevi A) where
  add_assoc _ _ _ := by ext s w _; simp [add_assoc]
  zero_add F := by
    ext s w _
    exact zero_add (F.toFun s w)
  add_zero F := by
    ext s w _
    exact add_zero (F.toFun s w)
  neg_add_cancel F := by
    ext s w _
    exact neg_add_cancel (F.toFun s w)
  add_comm _ _ := by ext s w _; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (A : List WeilBlock) : Module ℂ (SmoothLevi A) where
  one_smul _ := by ext s w _; simp
  mul_smul _ _ _ := by ext s w _; simp [mul_assoc]
  smul_zero c := by
    ext s w _
    exact mul_zero c
  smul_add _ _ _ := by ext s w _; simp [mul_add]
  add_smul _ _ _ := by ext s w _; simp [add_mul]
  zero_smul F := by
    ext s w _
    exact zero_mul (F.toFun s w)

def polySup {A : List WeilBlock} (f : PolyVar A → ℂ) : ℝ :=
  sSup ((fun w => ‖f w‖) '' Metric.closedBall (0 : PolyVar A) 1)

theorem polySup_bddAbove {A : List WeilBlock} {f : PolyVar A → ℂ}
    (hc : ContinuousOn f (Metric.closedBall 0 1)) :
    BddAbove ((fun w => ‖f w‖) '' Metric.closedBall (0 : PolyVar A) 1) :=
  ((isCompact_closedBall (0 : PolyVar A) 1).image_of_continuousOn hc.norm).bddAbove

theorem polySup_nonneg {A : List WeilBlock} {f : PolyVar A → ℂ}
    (hc : ContinuousOn f (Metric.closedBall 0 1)) : 0 ≤ polySup f :=
  le_csSup_of_le (polySup_bddAbove hc)
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩ (norm_nonneg _)

theorem norm_le_polySup {A : List WeilBlock} {f : PolyVar A → ℂ}
    (hc : ContinuousOn f (Metric.closedBall 0 1))
    {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    ‖f w‖ ≤ polySup f :=
  le_csSup (polySup_bddAbove hc) ⟨w, hw, rfl⟩

theorem polySup_le {A : List WeilBlock} {f : PolyVar A → ℂ} {M : ℝ}
    (hf : ∀ w ∈ Metric.closedBall (0 : PolyVar A) 1, ‖f w‖ ≤ M) : polySup f ≤ M := by
  refine csSup_le ?_ ?_
  · exact ⟨‖f 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hf w hw

def supNormLevi {A : List WeilBlock} (F : SmoothLevi A) : ℝ :=
  Finset.univ.sup' ⟨fun _ => true, Finset.mem_univ _⟩ (fun s => polySup (F.toFun s))

theorem norm_toFun_le_supNormLevi {A : List WeilBlock} (F : SmoothLevi A)
    (s : SignChoice A) {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    ‖F.toFun s w‖ ≤ supNormLevi F :=
  (norm_le_polySup (F.smooth s).continuousOn hw).trans
    (Finset.le_sup' (fun s => polySup (F.toFun s)) (Finset.mem_univ s))

theorem supNormLevi_nonneg {A : List WeilBlock} (F : SmoothLevi A) : 0 ≤ supNormLevi F :=
  (polySup_nonneg (F.smooth (fun _ => true)).continuousOn).trans
    (Finset.le_sup' (fun s => polySup (F.toFun s)) (Finset.mem_univ _))

theorem supNormLevi_le {A : List WeilBlock} (F : SmoothLevi A) {M : ℝ}
    (h : ∀ s, ∀ w ∈ Metric.closedBall (0 : PolyVar A) 1, ‖F.toFun s w‖ ≤ M) :
    supNormLevi F ≤ M :=
  Finset.sup'_le _ _ fun s _ => polySup_le (h s)

theorem norm_conj_polyVar {A : List WeilBlock} (w : PolyVar A) :
    ‖(fun i : TwoIdx A => starRingEnd ℂ (w i) : PolyVar A)‖ = ‖w‖ := by
  simp only [Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  exact RCLike.nnnorm_conj (w i)

theorem differentiableOn_finset_prod_C {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset ι} {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem finset_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

def BlockVec : WeilBlock → Type
  | .one _ _ => ℂ
  | .two k _ => SmoothVec k

def blockOneVal {A : List WeilBlock} (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (r : OneIdx A) : ℂ :=
  match h : A.get r.1, v r.1 with
  | .one _ _, x => x
  | .two _ _, _ => False.elim (by
      have hd : (A.get r.1).dim = 1 := r.2
      rw [h] at hd
      simp [WeilBlock.dim] at hd)

def blockTwoVal {A : List WeilBlock} (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (i : TwoIdx A) : SmoothVec (twoWeight A i) :=
  match h : A.get i.1, v i.1 with
  | .two k _, x => cast (by unfold twoWeight blockWeight; rw [h]; rfl) x
  | .one _ _, _ => False.elim (by
      have hd : (A.get i.1).dim = 2 := i.2
      rw [h] at hd
      simp [WeilBlock.dim] at hd)

def smoothVecSign {k : ℕ} (F : SmoothVec k) (b : Bool) (w : ℂ) : ℂ :=
  if b then F.fPlus w else F.fMinus w

def pureTensor (A : List WeilBlock) (v : ∀ r : Fin A.length, BlockVec (A.get r)) :
    SmoothLevi A where
  toFun s w :=
    if ‖w‖ ≤ 1 then
      (∏ r : OneIdx A, blockOneVal v r) *
        (∏ i : TwoIdx A, smoothVecSign (blockTwoVal v i) (s i) (w i))
    else 0
  holo s := by
    have h1 : DifferentiableOn ℂ (fun w : PolyVar A =>
        (∏ r : OneIdx A, blockOneVal v r) *
          (∏ i : TwoIdx A, smoothVecSign (blockTwoVal v i) (s i) (w i))) (Metric.ball 0 1) := by
      refine (differentiableOn_const _).mul ?_
      refine differentiableOn_finset_prod_C fun i _ => ?_
      intro w hw
      have hwi : w i ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact mem_ball_polyVar_iff.mp hw i
      have hproj : DifferentiableAt ℂ (fun u : PolyVar A => u i) w :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : TwoIdx A => ℂ) i).differentiableAt
      cases hsi : s i
      · exact (((blockTwoVal v i).holoMinus.differentiableAt
          (Metric.isOpen_ball.mem_nhds hwi)).comp w hproj).differentiableWithinAt
      · exact (((blockTwoVal v i).holoPlus.differentiableAt
          (Metric.isOpen_ball.mem_nhds hwi)).comp w hproj).differentiableWithinAt
    refine h1.congr fun w hw => ite_eq_left ?_
    have hcb := Metric.ball_subset_closedBall hw
    simpa [Metric.mem_closedBall, dist_zero_right] using hcb
  smooth s := by
    have h1 : ContDiffOn ℝ ∞ (fun w : PolyVar A =>
        (∏ r : OneIdx A, blockOneVal v r) *
          (∏ i : TwoIdx A, smoothVecSign (blockTwoVal v i) (s i) (w i))) (Metric.closedBall 0 1) := by
      refine contDiffOn_const.mul ?_
      refine contDiffOn_prod fun i _ => ?_
      have hproj : ContDiffOn ℝ ∞ (fun u : PolyVar A => u i) (Metric.closedBall 0 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff.contDiffOn
      have hmaps : MapsTo (fun u : PolyVar A => u i) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
        fun u hu => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact mem_closedBall_polyVar_iff.mp hu i
      cases hsi : s i
      · exact (blockTwoVal v i).smoothMinus.comp hproj hmaps
      · exact (blockTwoVal v i).smoothPlus.comp hproj hmaps
    refine h1.congr fun w hw => ite_eq_left ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  zero_out s w hw := ite_eq_right (not_le.mpr hw)

theorem oneChar_one (A : List WeilBlock) : oneChar A 1 = 1 := by
  unfold oneChar
  refine Finset.prod_eq_one fun r _ => ?_
  rw [leviOne_one, sgnR_one, Complex.ofReal_one, one_pow]

theorem oneChar_mul (A : List WeilBlock) (M₁ M₂ : LeviG (blockDim A)) :
    oneChar A (M₁ * M₂) = oneChar A M₁ * oneChar A M₂ := by
  unfold oneChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [leviOne_mul, sgnR_mul (leviOne_ne_zero M₁ r) (leviOne_ne_zero M₂ r),
    Complex.ofReal_mul, mul_pow]

theorem conj_oneChar (A : List WeilBlock) (M : LeviG (blockDim A)) :
    starRingEnd ℂ (oneChar A M) = oneChar A M := by
  unfold oneChar
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

theorem oneChar_mul_conj (A : List WeilBlock) (M : LeviG (blockDim A)) :
    oneChar A M * starRingEnd ℂ (oneChar A M) = 1 := by
  rw [conj_oneChar]
  unfold oneChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [← mul_pow, ← Complex.ofReal_mul, sgnR_sq (leviOne_ne_zero M r), Complex.ofReal_one, one_pow]

theorem norm_oneChar (A : List WeilBlock) (M : LeviG (blockDim A)) : ‖oneChar A M‖ = 1 := by
  unfold oneChar
  rw [norm_prod]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sgnR_abs (leviOne_ne_zero M r), one_pow]

theorem matDet_posify2_pos (g : RealG 2) : 0 < matDet (posify2 g) := by
  unfold posify2
  split_ifs with h
  · exact h
  · rw [matDet_mul, matDet_epsGL, mul_neg_one]
    have hlt : matDet g < 0 := lt_of_le_of_ne (not_lt.mp h) (matDet_ne_zero g)
    linarith

theorem abs_matDet_posify2 (g : RealG 2) : |matDet (posify2 g)| = |matDet g| := by
  unfold posify2
  split_ifs with h
  · rfl
  · rw [matDet_mul, matDet_epsGL, mul_neg_one, abs_neg]

theorem diskDenB_ne_zero (b : Bool) {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : diskDenB b g w ≠ 0 := by
  cases b
  · exact diskDenM_ne_zero hg hw
  · exact diskDenP_ne_zero hg hw

theorem diskMobB_mem_closedBall (b : Bool) {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : diskMobB b g w ∈ Metric.closedBall (0 : ℂ) 1 := by
  cases b
  · exact diskMobM_mem_closedBall hg hw
  · exact diskMobP_mem_closedBall hg hw

theorem diskMobB_mem_ball (b : Bool) {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : diskMobB b g w ∈ Metric.ball (0 : ℂ) 1 := by
  cases b
  · exact diskMobM_mem_ball hg hw
  · exact diskMobP_mem_ball hg hw

theorem diskDenB_conj (b : Bool) (g : RealG 2) (w : ℂ) :
    diskDenB (!b) g (starRingEnd ℂ w) = starRingEnd ℂ (diskDenB b g w) := by
  cases b
  · simp [diskDenB, diskDenM_eq_conj]
  · simp [diskDenB, diskDenM_eq_conj]

theorem diskMobB_conj (b : Bool) (g : RealG 2) (w : ℂ) :
    diskMobB (!b) g (starRingEnd ℂ w) = starRingEnd ℂ (diskMobB b g w) := by
  cases b
  · simp [diskMobB, diskMobM_eq_conj]
  · simp [diskMobB, diskMobM_eq_conj]

def sigmaM (A : List WeilBlock) (M : LeviG (blockDim A)) (F : SmoothLevi A) : SmoothLevi A where
  toFun s w :=
    if ‖w‖ ≤ 1 then
      oneChar A M *
      (∏ i : TwoIdx A,
        ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
        epsSign2 (twoWeight A i) (leviTwo M i) *
        ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹) *
      F.toFun (fun i => flip2 (leviTwo M i) (s i))
        (fun i => diskMobB (s i) (posify2 (leviTwo M i)) (w i))
    else 0
  holo s := by
    have hmob : DifferentiableOn ℂ (fun w : PolyVar A => fun i : TwoIdx A =>
        diskMobB (s i) (posify2 (leviTwo M i)) (w i)) (Metric.ball 0 1) := by
      intro w hw
      rw [differentiableWithinAt_pi]
      intro i
      have hwi : w i ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (mem_ball_polyVar_iff.mp hw i).le
      have hpos := matDet_posify2_pos (leviTwo M i)
      have hdd := diskDenB_ne_zero (s i) hpos hwi
      have hproj : DifferentiableAt ℂ (fun u : PolyVar A => u i) w :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : TwoIdx A => ℂ) i).differentiableAt
      cases hsi : s i
      · simp only [diskMobB, Bool.false_eq_true, ↓reduceIte]
        rw [hsi] at hdd
        simp only [diskDenB, Bool.false_eq_true, ↓reduceIte] at hdd
        have hf : DifferentiableAt ℂ (fun z : ℂ => diskMobM (posify2 (leviTwo M i)) z) (w i) := by
          unfold diskMobM diskDenM
          exact ((differentiableAt_id.const_mul _).add (differentiableAt_const _)).div
            ((differentiableAt_id.const_mul _).add (differentiableAt_const _)) hdd
        exact (hf.comp w hproj).differentiableWithinAt
      · simp only [diskMobB, ↓reduceIte]
        rw [hsi] at hdd
        simp only [diskDenB, ↓reduceIte] at hdd
        have hf : DifferentiableAt ℂ (fun z : ℂ => diskMobP (posify2 (leviTwo M i)) z) (w i) := by
          unfold diskMobP diskDenP
          exact ((differentiableAt_id.const_mul _).add (differentiableAt_const _)).div
            ((differentiableAt_id.const_mul _).add (differentiableAt_const _)) hdd
        exact (hf.comp w hproj).differentiableWithinAt
    have hmaps : MapsTo (fun w : PolyVar A => fun i : TwoIdx A =>
        diskMobB (s i) (posify2 (leviTwo M i)) (w i)) (Metric.ball 0 1) (Metric.ball 0 1) := by
      intro w hw
      rw [mem_ball_polyVar_iff]
      intro i
      have hwi : w i ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i
      have := diskMobB_mem_ball (s i) (matDet_posify2_pos (leviTwo M i)) hwi
      simpa [Metric.mem_ball, dist_zero_right] using this
    have hprod : DifferentiableOn ℂ (fun w : PolyVar A =>
        ∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          epsSign2 (twoWeight A i) (leviTwo M i) *
          ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹)
        (Metric.ball 0 1) := by
      refine differentiableOn_finset_prod_C fun i _ => ?_
      intro w hw
      have hwi : w i ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (mem_ball_polyVar_iff.mp hw i).le
      have hpos := matDet_posify2_pos (leviTwo M i)
      have hdd := diskDenB_ne_zero (s i) hpos hwi
      have hproj : DifferentiableAt ℂ (fun u : PolyVar A => u i) w :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : TwoIdx A => ℂ) i).differentiableAt
      have hden : DifferentiableAt ℂ (fun u : PolyVar A => diskDenB (s i) (posify2 (leviTwo M i)) (u i)) w := by
        cases s i
        · exact (hproj.const_mul _).add (differentiableAt_const _)
        · exact (hproj.const_mul _).add (differentiableAt_const _)
      exact ((differentiableAt_const _).mul
        ((hden.pow _).inv (pow_ne_zero _ hdd))).differentiableWithinAt
    have h1 := ((differentiableOn_const (oneChar A M)).mul hprod).mul
      ((F.holo (fun i => flip2 (leviTwo M i) (s i))).comp hmob hmaps)
    refine h1.congr fun w hw => ite_eq_left ?_
    have := Metric.ball_subset_closedBall hw
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  smooth s := by
    have hmob : ContDiffOn ℝ ∞ (fun w : PolyVar A => fun i : TwoIdx A =>
        diskMobB (s i) (posify2 (leviTwo M i)) (w i)) (Metric.closedBall 0 1) := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hproj : ContDiffOn ℝ ∞ (fun u : PolyVar A => u i) (Metric.closedBall 0 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff.contDiffOn
      have hpos := matDet_posify2_pos (leviTwo M i)
      cases hsi : s i
      · have hden : ContDiffOn ℝ ∞ (fun u : PolyVar A => diskDenM (posify2 (leviTwo M i)) (u i))
            (Metric.closedBall 0 1) :=
          (contDiffOn_const.mul hproj).add contDiffOn_const
        have hinv : ContDiffOn ℝ ∞ (fun u : PolyVar A => (diskDenM (posify2 (leviTwo M i)) (u i))⁻¹)
            (Metric.closedBall 0 1) :=
          hden.inv fun u hu => diskDenM_ne_zero hpos (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hu i)
        have hq : ContDiffOn ℝ ∞ (fun u : PolyVar A => diskMobM (posify2 (leviTwo M i)) (u i))
            (Metric.closedBall 0 1) := by
          unfold diskMobM
          simp_rw [div_eq_mul_inv]
          exact ((contDiffOn_const.mul hproj).add contDiffOn_const).mul hinv
        exact hq.congr fun u _ => by simp [diskMobB]
      · have hden : ContDiffOn ℝ ∞ (fun u : PolyVar A => diskDenP (posify2 (leviTwo M i)) (u i))
            (Metric.closedBall 0 1) :=
          (contDiffOn_const.mul hproj).add contDiffOn_const
        have hinv : ContDiffOn ℝ ∞ (fun u : PolyVar A => (diskDenP (posify2 (leviTwo M i)) (u i))⁻¹)
            (Metric.closedBall 0 1) :=
          hden.inv fun u hu => diskDenP_ne_zero hpos (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hu i)
        have hq : ContDiffOn ℝ ∞ (fun u : PolyVar A => diskMobP (posify2 (leviTwo M i)) (u i))
            (Metric.closedBall 0 1) := by
          unfold diskMobP
          simp_rw [div_eq_mul_inv]
          exact ((contDiffOn_const.mul hproj).add contDiffOn_const).mul hinv
        exact hq.congr fun u _ => by simp [diskMobB]
    have hmaps : MapsTo (fun w : PolyVar A => fun i : TwoIdx A =>
        diskMobB (s i) (posify2 (leviTwo M i)) (w i)) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
      intro w hw
      rw [mem_closedBall_polyVar_iff]
      intro i
      have hwi : w i ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hw i
      have := diskMobB_mem_closedBall (s i) (matDet_posify2_pos (leviTwo M i)) hwi
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hprod : ContDiffOn ℝ ∞ (fun w : PolyVar A =>
        ∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          epsSign2 (twoWeight A i) (leviTwo M i) *
          ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹)
        (Metric.closedBall 0 1) := by
      refine contDiffOn_prod fun i _ => ?_
      have hproj : ContDiffOn ℝ ∞ (fun u : PolyVar A => u i) (Metric.closedBall 0 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff.contDiffOn
      have hpos := matDet_posify2_pos (leviTwo M i)
      have hden : ContDiffOn ℝ ∞ (fun u : PolyVar A => diskDenB (s i) (posify2 (leviTwo M i)) (u i))
          (Metric.closedBall 0 1) := by
        cases s i
        · exact (contDiffOn_const.mul hproj).add contDiffOn_const
        · exact (contDiffOn_const.mul hproj).add contDiffOn_const
      exact contDiffOn_const.mul ((hden.pow _).inv fun u hu => pow_ne_zero _
        (diskDenB_ne_zero (s i) hpos (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hu i)))
    have h1 := ((contDiffOn_const (c := oneChar A M)).mul hprod).mul
      ((F.smooth (fun i => flip2 (leviTwo M i) (s i))).comp hmob hmaps)
    refine h1.congr fun w hw => ite_eq_left ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  zero_out s w hw := ite_eq_right (not_le.mpr hw)

theorem sigmaM_add (A : List WeilBlock) (M : LeviG (blockDim A)) (F₁ F₂ : SmoothLevi A) :
    sigmaM A M (F₁ + F₂) = sigmaM A M F₁ + sigmaM A M F₂ := by
  ext s w hw
  have hwn : ‖w‖ ≤ 1 := by
    have := Metric.ball_subset_closedBall hw
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  simp only [sigmaM, SmoothLevi.add_toFun, ite_eq_left hwn]
  ring

theorem sigmaM_smul (A : List WeilBlock) (M : LeviG (blockDim A)) (c : ℂ) (F : SmoothLevi A) :
    sigmaM A M (c • F) = c • sigmaM A M F := by
  ext s w hw
  have hwn : ‖w‖ ≤ 1 := by
    have := Metric.ball_subset_closedBall hw
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  simp only [sigmaM, SmoothLevi.smul_toFun, ite_eq_left hwn]
  ring

theorem sigmaM_zero (A : List WeilBlock) (M : LeviG (blockDim A)) :
    sigmaM A M 0 = 0 := by
  simpa using sigmaM_smul A M 0 0

def JM (A : List WeilBlock) (F : SmoothLevi A) : SmoothLevi A where
  toFun s w := starRingEnd ℂ (F.toFun (fun i => !(s i)) (fun i => starRingEnd ℂ (w i)))
  holo s := by
    intro w hw
    have hcw : (fun i => starRingEnd ℂ (w i)) ∈ Metric.ball (0 : PolyVar A) 1 := by
      rw [mem_ball_polyVar_iff]
      intro i
      simpa using mem_ball_polyVar_iff.mp hw i
    have hd : DifferentiableAt ℂ (F.toFun (fun i => !(s i))) (fun i => starRingEnd ℂ (w i)) :=
      (F.holo _).differentiableAt (Metric.isOpen_ball.mem_nhds hcw)
    set L : PolyVar A →L[ℂ] ℂ := fderiv ℂ (F.toFun (fun i => !(s i))) (fun i => starRingEnd ℂ (w i))
    let conjL : PolyVar A →L[ℂ] ℂ :=
      { toFun := fun v => starRingEnd ℂ (L (fun i => starRingEnd ℂ (v i)))
        map_add' := fun v₁ v₂ => by
          have : (fun i => starRingEnd ℂ ((v₁ + v₂) i)) =
              (fun i => starRingEnd ℂ (v₁ i)) + (fun i => starRingEnd ℂ (v₂ i)) := by
            funext i; simp
          rw [this, map_add, map_add]
        map_smul' := fun c v => by
          have : (fun i => starRingEnd ℂ ((c • v) i)) =
              starRingEnd ℂ c • (fun i => starRingEnd ℂ (v i)) := by
            funext i; simp
          rw [this, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply]
          rfl
        cont := Complex.continuous_conj.comp
          (L.continuous.comp (continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i))) }
    have hfd : HasFDerivAt (fun u : PolyVar A =>
        starRingEnd ℂ (F.toFun (fun i => !(s i)) (fun i => starRingEnd ℂ (u i)))) conjL w := by
      rw [hasFDerivAt_iff_isLittleO]
      have h0 := hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt
      have hcont : Tendsto (fun u : PolyVar A => fun i => starRingEnd ℂ (u i)) (𝓝 w)
          (𝓝 (fun i => starRingEnd ℂ (w i))) :=
        (continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)).continuousAt.tendsto
      have hcomp := (h0.comp_tendsto hcont).norm_left.norm_right
      rw [← Asymptotics.isLittleO_norm_left, ← Asymptotics.isLittleO_norm_right]
      refine hcomp.congr' (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
      · simp only [Function.comp_apply, conjL, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]
        have hsub : (fun i => starRingEnd ℂ (u i)) - (fun i => starRingEnd ℂ (w i)) =
            fun i => starRingEnd ℂ ((u - w) i) := by funext i; simp
        rw [hsub, ← map_sub, ← map_sub, RCLike.norm_conj]
      · simp only [Function.comp_apply]
        have hsub : (fun i => starRingEnd ℂ (u i)) - (fun i => starRingEnd ℂ (w i)) =
            fun i => starRingEnd ℂ ((u - w) i) := by funext i; simp
        rw [hsub, norm_conj_polyVar]
    exact hfd.differentiableAt.differentiableWithinAt
  smooth s := by
    have hconj : ContDiff ℝ ∞ (fun w : PolyVar A => fun i : TwoIdx A => starRingEnd ℂ (w i)) :=
      contDiff_pi.mpr fun i => Complex.conjCLE.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff
    have hmaps : MapsTo (fun w : PolyVar A => fun i : TwoIdx A => starRingEnd ℂ (w i))
        (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
      intro w hw
      rw [mem_closedBall_polyVar_iff]
      intro i
      simpa using mem_closedBall_polyVar_iff.mp hw i
    exact Complex.conjCLE.contDiff.comp_contDiffOn ((F.smooth _).comp hconj.contDiffOn hmaps)
  zero_out s w hw := by
    have hcw : 1 < ‖(fun i => starRingEnd ℂ (w i) : PolyVar A)‖ := by
      rwa [norm_conj_polyVar]
    simp [F.zero_out _ _ hcw]

theorem JM_add (A : List WeilBlock) (F₁ F₂ : SmoothLevi A) :
    JM A (F₁ + F₂) = JM A F₁ + JM A F₂ := by
  ext s w _; simp [JM]

theorem JM_smul (A : List WeilBlock) (c : ℂ) (F : SmoothLevi A) :
    JM A (c • F) = starRingEnd ℂ c • JM A F := by
  ext s w _; simp [JM]

theorem JM_invol (A : List WeilBlock) (F : SmoothLevi A) : JM A (JM A F) = F := by
  ext s w _
  simp [JM]

theorem JM_sigmaM (A : List WeilBlock) (M : LeviG (blockDim A)) (F : SmoothLevi A) :
    JM A (sigmaM A M F) = sigmaM A M (JM A F) := by
  ext s w hw
  have hwn : ‖w‖ ≤ 1 := by
    have := Metric.ball_subset_closedBall hw
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hcw : ‖(fun i => starRingEnd ℂ (w i) : PolyVar A)‖ ≤ 1 := by
    rwa [norm_conj_polyVar]
  simp only [JM, sigmaM, ite_eq_left hwn, ite_eq_left hcw, map_mul, conj_oneChar, map_prod]
  have hs_eq : (fun i : TwoIdx A => flip2 (leviTwo M i) !(s i)) =
      fun i : TwoIdx A => !(flip2 (leviTwo M i) (s i)) :=
    funext fun i => by unfold flip2; split_ifs <;> simp
  have hw_eq : (fun i : TwoIdx A => diskMobB (!(s i)) (posify2 (leviTwo M i)) (starRingEnd ℂ (w i))) =
      fun i : TwoIdx A => starRingEnd ℂ (diskMobB (s i) (posify2 (leviTwo M i)) (w i)) :=
    funext fun i => diskMobB_conj (s i) (posify2 (leviTwo M i)) (w i)
  rw [hs_eq, hw_eq]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.conj_ofReal, map_inv₀, map_pow, diskDenB_conj, starRingEnd_self_apply]
  have heps : starRingEnd ℂ (epsSign2 (twoWeight A i) (leviTwo M i)) =
      epsSign2 (twoWeight A i) (leviTwo M i) := by
    unfold epsSign2
    split_ifs <;> simp
  rw [heps]

end PolydiskModel

section LeviInnerAndTempered

def piComplexBasis (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module.Basis (Fin 2 × ι) ℝ (ι → ℂ) :=
  Module.Basis.ofRepr
    { toFun := fun f => Finsupp.equivFunOnFinite.symm fun p => Complex.basisOneI.repr (f p.2) p.1
      invFun := fun c i => Complex.basisOneI.repr.symm (Finsupp.equivFunOnFinite.symm fun a => c (a, i))
      map_add' := fun f g => by
        ext ⟨a, i⟩
        fin_cases a <;> simp
      map_smul' := fun r f => by
        ext ⟨a, i⟩
        fin_cases a <;> simp
      left_inv := fun f => by
        funext i
        have h : (Finsupp.equivFunOnFinite.symm fun a : Fin 2 =>
            (Finsupp.equivFunOnFinite.symm fun p : Fin 2 × ι =>
              Complex.basisOneI.repr (f p.2) p.1) (a, i)) = Complex.basisOneI.repr (f i) := by
          ext a; simp
        dsimp only
        rw [h, LinearEquiv.symm_apply_apply]
      right_inv := fun c => by
        ext ⟨a, i⟩
        change Complex.basisOneI.repr
          (Complex.basisOneI.repr.symm (Finsupp.equivFunOnFinite.symm fun b => c (b, i))) a = c (a, i)
        rw [LinearEquiv.apply_symm_apply]
        simp }

def diagMulCLM {ι : Type*} [Fintype ι] (c : ι → ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.toSpanSingleton ℂ (c i)).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i)

theorem diagMulCLM_apply {ι : Type*} [Fintype ι] (c : ι → ℂ) (v : ι → ℂ) (i : ι) :
    diagMulCLM c v i = c i * v i := by
  simp [diagMulCLM, mul_comm]

theorem piComplexBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Fin 2 × ι) (j : ι) :
    piComplexBasis ι p j = if j = p.2 then Complex.basisOneI p.1 else 0 := by
  change Complex.basisOneI.repr.symm
    (Finsupp.equivFunOnFinite.symm fun a => Finsupp.single p (1 : ℝ) (a, j)) = _
  by_cases hj : j = p.2
  · subst hj
    rw [ite_eq_left rfl]
    have h1 : (Finsupp.equivFunOnFinite.symm fun a : Fin 2 =>
        Finsupp.single (p.1, p.2) (1 : ℝ) (a, p.2)) = Finsupp.single p.1 (1 : ℝ) := by
      ext a
      simp [Finsupp.single_apply, Prod.ext_iff]
    rw [h1]
    exact Complex.basisOneI.repr_symm_single_one p.1
  · rw [ite_eq_right hj]
    have h1 : (Finsupp.equivFunOnFinite.symm fun a : Fin 2 =>
        Finsupp.single p (1 : ℝ) (a, j)) = 0 := by
      ext a
      have hne : p ≠ (a, j) := fun h => hj (congrArg Prod.snd h).symm
      simp [Finsupp.single_apply, hne]
    rw [h1, map_zero]

theorem det_diagMulCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) :
    LinearMap.det ((diagMulCLM c : (ι → ℂ) →L[ℝ] (ι → ℂ)) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ)) =
      ∏ i : ι, ‖c i‖ ^ 2 := by
  let b := piComplexBasis ι
  let blk : ι → Matrix (Fin 2) (Fin 2) ℝ := fun i =>
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.toSpanSingleton ℂ (c i)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hmat : LinearMap.toMatrix b b
      ((diagMulCLM c : (ι → ℂ) →L[ℝ] (ι → ℂ)) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ)) =
      Matrix.blockDiagonal blk := by
    ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply]
    have hrepr : ∀ (f : ι → ℂ) (p : Fin 2 × ι),
        b.repr f p = Complex.basisOneI.repr (f p.2) p.1 := fun f p => by
      simp [b, piComplexBasis]
    rw [hrepr, ContinuousLinearMap.coe_coe, diagMulCLM_apply, piComplexBasis_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left rfl]
      fin_cases a₁ <;> fin_cases a₂ <;> simp [blk, LinearMap.toMatrix_apply]
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_toMatrix]
  exact det_toSpanSingleton_restrictScalars (c i)

theorem integral_pi_holomorphic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Set ℂ) (hs : ∀ i, MeasurableSet (s i))
    (f f' : ι → ℂ → ℂ)
    (hf' : ∀ i, ∀ z ∈ s i, HasDerivAt (f i) (f' i z) z)
    (hinj : ∀ i, InjOn (f i) (s i))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ι → ℂ) → E) :
    ∫ w in Set.univ.pi (fun i => f i '' s i), g w =
      ∫ z in Set.univ.pi s, (∏ i : ι, ‖f' i (z i)‖ ^ 2) • g (fun i => f i (z i)) := by
  let F : (ι → ℂ) → (ι → ℂ) := fun z i => f i (z i)
  have him : F '' Set.univ.pi s = Set.univ.pi (fun i => f i '' s i) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩ i _
      exact ⟨z i, hz i (Set.mem_univ i), rfl⟩
    · intro hw
      have hch : ∀ i : ι, ∃ z : ℂ, z ∈ s i ∧ f i z = w i := fun i => hw i (Set.mem_univ i)
      refine ⟨fun i => (hch i).choose, fun i _ => (hch i).choose_spec.1,
        funext fun i => (hch i).choose_spec.2⟩
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hF_inj : InjOn F (Set.univ.pi s) := by
    intro z₁ hz₁ z₂ hz₂ he
    funext i
    exact hinj i (hz₁ i (Set.mem_univ i)) (hz₂ i (Set.mem_univ i)) (congrFun he i)
  have hfd : ∀ z ∈ Set.univ.pi s,
      HasFDerivWithinAt F (diagMulCLM (fun i => f' i (z i))) (Set.univ.pi s) z := by
    intro z hz
    unfold diagMulCLM
    rw [hasFDerivWithinAt_pi]
    intro i
    have h1 : HasFDerivAt (f i) ((ContinuousLinearMap.toSpanSingleton ℂ (f' i (z i))).restrictScalars ℝ)
        (z i) := (hf' i (z i) (hz i (Set.mem_univ i))).hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun u : ι → ℂ => u i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt
    exact (h1.comp z h2).hasFDerivWithinAt
  rw [← him, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS hfd hF_inj g]
  refine setIntegral_congr_fun hS fun z _ => ?_
  change |LinearMap.det ((diagMulCLM (fun i => f' i (z i)) : (ι → ℂ) →L[ℝ] (ι → ℂ)) :
    (ι → ℂ) →ₗ[ℝ] (ι → ℂ))| • g (F z) = _
  rw [det_diagMulCLM, abs_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)]

theorem integrableOn_pi_holomorphic_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Set ℂ) (hs : ∀ i, MeasurableSet (s i))
    (f f' : ι → ℂ → ℂ)
    (hf' : ∀ i, ∀ z ∈ s i, HasDerivAt (f i) (f' i z) z)
    (hinj : ∀ i, InjOn (f i) (s i))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ι → ℂ) → E) :
    IntegrableOn g (Set.univ.pi (fun i => f i '' s i)) volume ↔
      IntegrableOn (fun z => (∏ i : ι, ‖f' i (z i)‖ ^ 2) • g (fun i => f i (z i)))
        (Set.univ.pi s) volume := by
  let F : (ι → ℂ) → (ι → ℂ) := fun z i => f i (z i)
  have him : F '' Set.univ.pi s = Set.univ.pi (fun i => f i '' s i) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩ i _
      exact ⟨z i, hz i (Set.mem_univ i), rfl⟩
    · intro hw
      have hch : ∀ i : ι, ∃ z : ℂ, z ∈ s i ∧ f i z = w i := fun i => hw i (Set.mem_univ i)
      refine ⟨fun i => (hch i).choose, fun i _ => (hch i).choose_spec.1,
        funext fun i => (hch i).choose_spec.2⟩
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hF_inj : InjOn F (Set.univ.pi s) := by
    intro z₁ hz₁ z₂ hz₂ he
    funext i
    exact hinj i (hz₁ i (Set.mem_univ i)) (hz₂ i (Set.mem_univ i)) (congrFun he i)
  have hfd : ∀ z ∈ Set.univ.pi s,
      HasFDerivWithinAt F (diagMulCLM (fun i => f' i (z i))) (Set.univ.pi s) z := by
    intro z hz
    unfold diagMulCLM
    rw [hasFDerivWithinAt_pi]
    intro i
    have h1 : HasFDerivAt (f i) ((ContinuousLinearMap.toSpanSingleton ℂ (f' i (z i))).restrictScalars ℝ)
        (z i) := (hf' i (z i) (hz i (Set.mem_univ i))).hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun u : ι → ℂ => u i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt
    exact (h1.comp z h2).hasFDerivWithinAt
  rw [← him, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hfd hF_inj g]
  refine integrableOn_congr_fun (fun z _ => ?_) hS
  change |LinearMap.det ((diagMulCLM (fun i => f' i (z i)) : (ι → ℂ) →L[ℝ] (ι → ℂ)) :
    (ι → ℂ) →ₗ[ℝ] (ι → ℂ))| • g (F z) = _
  rw [det_diagMulCLM, abs_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)]

def conjPiCLM (ι : Type*) [Fintype ι] : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i)

theorem abs_det_conjPiCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    |LinearMap.det ((conjPiCLM ι : (ι → ℂ) →L[ℝ] (ι → ℂ)) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ))| = 1 := by
  let b := piComplexBasis ι
  let blk : ι → Matrix (Fin 2) (Fin 2) ℝ := fun _ =>
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hmat : LinearMap.toMatrix b b
      ((conjPiCLM ι : (ι → ℂ) →L[ℝ] (ι → ℂ)) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ)) =
      Matrix.blockDiagonal blk := by
    ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply]
    have hrepr : ∀ (f : ι → ℂ) (p : Fin 2 × ι),
        b.repr f p = Complex.basisOneI.repr (f p.2) p.1 := fun f p => by
      simp [b, piComplexBasis]
    rw [hrepr]
    change Complex.basisOneI.repr (starRingEnd ℂ (b (a₂, i₂) i₁)) a₁ = _
    rw [piComplexBasis_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left rfl]
      fin_cases a₁ <;> fin_cases a₂ <;> simp [blk]
    · rw [ite_eq_right hi, ite_eq_right hi, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_blockDiagonal, Finset.abs_prod]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [LinearMap.det_toMatrix]
  change |((Complex.conjCLE : ℂ →L[ℝ] ℂ)).det| = 1
  rw [det_conjCLE_eq, abs_neg, abs_one]

def slitPoly (A : List WeilBlock) : Set (PolyVar A) :=
  Set.univ.pi fun _ => slitPlane

theorem isOpen_slitPoly (A : List WeilBlock) : IsOpen (slitPoly A) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_slitPlane

theorem measurableSet_slitPoly (A : List WeilBlock) : MeasurableSet (slitPoly A) :=
  (isOpen_slitPoly A).measurableSet

def halfPlane (b : Bool) : Set ℂ := if b then upperHalf else lowerHalf

theorem isOpen_halfPlane (b : Bool) : IsOpen (halfPlane b) := by
  cases b
  · exact isOpen_lowerHalf
  · exact isOpen_upperHalf

def quadrant {A : List WeilBlock} (s : SignChoice A) : Set (PolyVar A) :=
  Set.univ.pi fun i => halfPlane (s i)

theorem isOpen_quadrant {A : List WeilBlock} (s : SignChoice A) : IsOpen (quadrant s) :=
  isOpen_set_pi Set.finite_univ fun i _ => isOpen_halfPlane (s i)

theorem measurableSet_quadrant {A : List WeilBlock} (s : SignChoice A) :
    MeasurableSet (quadrant s) :=
  (isOpen_quadrant s).measurableSet

theorem slitPoly_eq_biUnion_quadrant (A : List WeilBlock) :
    slitPoly A = ⋃ s ∈ (Finset.univ : Finset (SignChoice A)), quadrant s := by
  ext z
  simp only [slitPoly, quadrant, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iUnion,
    Finset.mem_univ, exists_true_left]
  constructor
  · intro hz
    refine ⟨fun i => decide (0 < (z i).im), fun i => ?_⟩
    by_cases h : 0 < (z i).im
    · simp [halfPlane, upperHalf, h]
    · have hlt : (z i).im < 0 := lt_of_le_of_ne (not_lt.mp h) (hz i)
      simp [halfPlane, lowerHalf, h, hlt]
  · rintro ⟨s, hs⟩ i
    have hi := hs i
    cases hsi : s i
    · rw [hsi] at hi; exact (show (z i).im < 0 from hi).ne
    · rw [hsi] at hi; exact (show 0 < (z i).im from hi).ne'

theorem pairwiseDisjoint_quadrant (A : List WeilBlock) :
    Set.PairwiseDisjoint (Finset.univ : Finset (SignChoice A)) (quadrant (A := A)) := by
  intro s₁ _ s₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  funext i
  have h1 : z i ∈ halfPlane (s₁ i) := hz₁ i (Set.mem_univ i)
  have h2 : z i ∈ halfPlane (s₂ i) := hz₂ i (Set.mem_univ i)
  cases hs1 : s₁ i <;> cases hs2 : s₂ i
  · rfl
  · rw [hs1] at h1; rw [hs2] at h2
    exact False.elim (lt_asymm (show 0 < (z i).im from h2) (show (z i).im < 0 from h1))
  · rw [hs1] at h1; rw [hs2] at h2
    exact False.elim (lt_asymm (show 0 < (z i).im from h1) (show (z i).im < 0 from h2))
  · rfl

def cayleyB (b : Bool) (z : ℂ) : ℂ := if b then cayleyP z else cayleyM z

def cayleyBInv (b : Bool) (w : ℂ) : ℂ := if b then cayleyPInv w else cayleyMInv w

def cayleyBInvDeriv (b : Bool) (w : ℂ) : ℂ :=
  if b then 2 * Complex.I / (1 - w) ^ 2 else -(2 * Complex.I) / (1 - w) ^ 2

def cayleyFac (b : Bool) (k : ℕ) (z : ℂ) : ℂ :=
  if b then ((z + Complex.I) ^ k)⁻¹ else ((z - Complex.I) ^ k)⁻¹

theorem hasDerivAt_cayleyBInv (b : Bool) {w : ℂ} (hw : 1 - w ≠ 0) :
    HasDerivAt (cayleyBInv b) (cayleyBInvDeriv b w) w := by
  cases b
  · simp only [cayleyBInvDeriv, Bool.false_eq_true, ↓reduceIte]
    have h1 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
    have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub 1
    have hq := (h1.div h2 hw).const_mul (-Complex.I)
    have heq : -Complex.I * ((1 * (1 - w) - (1 + w) * -1) / (1 - w) ^ 2) =
        -(2 * Complex.I) / (1 - w) ^ 2 := by ring
    rwa [heq] at hq
  · exact hasDerivAt_cayleyPInv hw

theorem cayleyBInv_injOn (b : Bool) : InjOn (cayleyBInv b) (Metric.ball (0 : ℂ) 1) := by
  cases b
  · intro w₁ hw₁ w₂ hw₂ he
    have := congrArg cayleyM he
    simp only [cayleyBInv, Bool.false_eq_true, ↓reduceIte] at this
    rwa [cayleyM_cayleyMInv (one_sub_ne_zero_of_ball hw₁),
      cayleyM_cayleyMInv (one_sub_ne_zero_of_ball hw₂)] at this
  · exact cayleyPInv_injOn

theorem cayleyBInv_image_ball (b : Bool) :
    cayleyBInv b '' Metric.ball (0 : ℂ) 1 = halfPlane b := by
  cases b
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact cayleyMInv_mem_lowerHalf hw
    · intro hz
      exact ⟨cayleyM z, cayleyM_mem_ball hz, cayleyMInv_cayleyM (sub_I_ne_zero_of_lowerHalf hz)⟩
  · exact cayleyPInv_image_ball

theorem cayleyB_cayleyBInv (b : Bool) {w : ℂ} (hw : 1 - w ≠ 0) :
    cayleyB b (cayleyBInv b w) = w := by
  cases b
  · exact cayleyM_cayleyMInv hw
  · exact cayleyP_cayleyPInv hw

theorem cayleyB_weight_factor (b : Bool) (k : ℕ) (hk : 2 ≤ k)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖cayleyBInvDeriv b w‖ ^ 2 *
      (|(cayleyBInv b w).im| ^ (k - 2) * ‖cayleyFac b k (cayleyBInv b w)‖ ^ 2) =
      4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖w‖ ^ 2) ^ (k - 2) := by
  cases b
  · have hcw : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have h := cayleyP_weight_factor k hk hcw
    have h1 : ‖-(2 * Complex.I) / (1 - w) ^ 2‖ =
        ‖2 * Complex.I / (1 - starRingEnd ℂ w) ^ 2‖ := by
      rw [norm_div, norm_div, norm_neg, norm_pow, norm_pow]
      have hc : 1 - starRingEnd ℂ w = starRingEnd ℂ (1 - w) := by simp
      rw [hc, RCLike.norm_conj]
    have h2 : |(cayleyMInv w).im| = |(cayleyPInv (starRingEnd ℂ w)).im| := by
      rw [cayleyMInv_eq_conj, Complex.conj_im, abs_neg]
    have h3 : ‖((cayleyMInv w - Complex.I) ^ k)⁻¹‖ =
        ‖((cayleyPInv (starRingEnd ℂ w) + Complex.I) ^ k)⁻¹‖ := by
      rw [cayleyMInv_eq_conj]
      have hc : starRingEnd ℂ (cayleyPInv (starRingEnd ℂ w)) - Complex.I =
          starRingEnd ℂ (cayleyPInv (starRingEnd ℂ w) + Complex.I) := by
        simp [sub_eq_add_neg]
      rw [hc, ← map_pow, ← map_inv₀, RCLike.norm_conj]
    simp only [cayleyBInvDeriv, cayleyBInv, cayleyFac, Bool.false_eq_true, ↓reduceIte]
    rw [h1, h2, h3]
    simpa only [RCLike.norm_conj] using h
  · exact cayleyP_weight_factor k hk hw

def toBergmanLevi (A : List WeilBlock) (F : SmoothLevi A) (z : PolyVar A) : ℂ :=
  if ∀ i : TwoIdx A, (z i).im ≠ 0 then
    let s : SignChoice A := fun i => decide (0 < (z i).im)
    (∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (z i)) *
      F.toFun s (fun i => cayleyB (s i) (z i))
  else 0

theorem toBergmanLevi_quadrant (A : List WeilBlock) (F : SmoothLevi A) (s : SignChoice A)
    {z : PolyVar A} (hz : z ∈ quadrant s) :
    toBergmanLevi A F z =
      (∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (z i)) *
        F.toFun s (fun i => cayleyB (s i) (z i)) := by
  have hslit : ∀ i : TwoIdx A, (z i).im ≠ 0 := by
    intro i
    have hi : z i ∈ halfPlane (s i) := hz i (Set.mem_univ i)
    cases hsi : s i
    · rw [hsi] at hi; exact (show (z i).im < 0 from hi).ne
    · rw [hsi] at hi; exact (show 0 < (z i).im from hi).ne'
  have hs_eq : ∀ i : TwoIdx A, decide (0 < (z i).im) = s i := by
    intro i
    have hi : z i ∈ halfPlane (s i) := hz i (Set.mem_univ i)
    cases hsi : s i
    · rw [hsi] at hi
      exact decide_eq_false (not_lt.mpr (show (z i).im < 0 from hi).le)
    · rw [hsi] at hi
      exact decide_eq_true (show 0 < (z i).im from hi)
  unfold toBergmanLevi
  rw [ite_eq_left hslit]
  dsimp only
  simp only [hs_eq]

theorem toBergmanLevi_injective (A : List WeilBlock) : Function.Injective (toBergmanLevi A) := by
  intro F₁ F₂ he
  ext s w hw
  have h1w : ∀ i : TwoIdx A, 1 - w i ≠ 0 := fun i =>
    one_sub_ne_zero_of_ball (by rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i)
  let z : PolyVar A := fun i => cayleyBInv (s i) (w i)
  have hz : z ∈ quadrant s := by
    intro i _
    change z i ∈ halfPlane (s i)
    have hwi : w i ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i
    rw [← cayleyBInv_image_ball (s i)]
    exact ⟨w i, hwi, rfl⟩
  have hval := congrFun he z
  rw [toBergmanLevi_quadrant A F₁ s hz, toBergmanLevi_quadrant A F₂ s hz] at hval
  have hcw : (fun i : TwoIdx A => cayleyB (s i) (z i)) = w :=
    funext fun i => cayleyB_cayleyBInv (s i) (h1w i)
  rw [hcw] at hval
  have hfac_ne : (∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (z i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hi : z i ∈ halfPlane (s i) := hz i (Set.mem_univ i)
    cases hsi : s i
    · rw [hsi] at hi
      exact inv_ne_zero (pow_ne_zero _ (sub_I_ne_zero_of_lowerHalf hi))
    · rw [hsi] at hi
      exact inv_ne_zero (pow_ne_zero _ (add_I_ne_zero_of_upperHalf hi))
  exact mul_left_cancel₀ hfac_ne hval

theorem toBergmanLevi_add (A : List WeilBlock) (F₁ F₂ : SmoothLevi A) (z : PolyVar A) :
    toBergmanLevi A (F₁ + F₂) z = toBergmanLevi A F₁ z + toBergmanLevi A F₂ z := by
  unfold toBergmanLevi
  split_ifs with h
  · dsimp only
    simp only [SmoothLevi.add_toFun]
    ring
  · simp

theorem toBergmanLevi_smul (A : List WeilBlock) (c : ℂ) (F : SmoothLevi A) (z : PolyVar A) :
    toBergmanLevi A (c • F) z = c * toBergmanLevi A F z := by
  unfold toBergmanLevi
  split_ifs with h
  · dsimp only
    simp only [SmoothLevi.smul_toFun]
    ring
  · simp

def piActLevi (A : List WeilBlock) (M : LeviG (blockDim A)) (Φ : PolyVar A → ℂ)
    (z : PolyVar A) : ℂ :=
  if ∀ i : TwoIdx A, (z i).im ≠ 0 then
    oneChar A M *
    (∏ i : TwoIdx A,
      ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
      ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
    Φ (fun i => mobiusAct (leviTwo M i) (z i))
  else 0

theorem piActLevi_one (A : List WeilBlock) (Φ : PolyVar A → ℂ) {z : PolyVar A}
    (hz : z ∈ slitPoly A) : piActLevi A 1 Φ z = Φ z := by
  have hslit : ∀ i : TwoIdx A, (z i).im ≠ 0 := fun i => hz i (Set.mem_univ i)
  unfold piActLevi
  rw [ite_eq_left hslit, oneChar_one, one_mul]
  have hp : (∏ i : TwoIdx A,
      ((|matDet (leviTwo (1 : LeviG (blockDim A)) i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
      ((mobiusDenom (leviTwo (1 : LeviG (blockDim A)) i) (z i)) ^ (twoWeight A i))⁻¹) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [leviTwo_one, matDet_one, abs_one, Real.one_rpow, Complex.ofReal_one,
      mobiusDenom_one, one_pow, inv_one, mul_one]
  have hm : (fun i : TwoIdx A => mobiusAct (leviTwo (1 : LeviG (blockDim A)) i) (z i)) = z :=
    funext fun i => by rw [leviTwo_one, mobiusAct_one]
  rw [hp, hm, one_mul]

theorem piActLevi_mul (A : List WeilBlock) (M₁ M₂ : LeviG (blockDim A)) (Φ : PolyVar A → ℂ)
    {z : PolyVar A} (hz : z ∈ slitPoly A) :
    piActLevi A (M₁ * M₂) Φ z = piActLevi A M₁ (piActLevi A M₂ Φ) z := by
  have hslit : ∀ i : TwoIdx A, (z i).im ≠ 0 := fun i => hz i (Set.mem_univ i)
  have hslit1 : ∀ i : TwoIdx A, (mobiusAct (leviTwo M₁ i) (z i)).im ≠ 0 :=
    fun i => mobiusAct_mem_slitPlane (leviTwo M₁ i) (hslit i)
  unfold piActLevi
  rw [ite_eq_left hslit, ite_eq_left hslit, ite_eq_left hslit1, oneChar_mul]
  have hact : (fun i : TwoIdx A => mobiusAct (leviTwo (M₁ * M₂) i) (z i)) =
      fun i : TwoIdx A => mobiusAct (leviTwo M₂ i) (mobiusAct (leviTwo M₁ i) (z i)) :=
    funext fun i => by rw [leviTwo_mul, mobiusAct_mul _ _ (hslit i)]
  rw [hact]
  have hprod : (∏ i : TwoIdx A,
      ((|matDet (leviTwo (M₁ * M₂) i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
      ((mobiusDenom (leviTwo (M₁ * M₂) i) (z i)) ^ (twoWeight A i))⁻¹) =
      (∏ i : TwoIdx A,
        ((|matDet (leviTwo M₁ i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
        ((mobiusDenom (leviTwo M₁ i) (z i)) ^ (twoWeight A i))⁻¹) *
      (∏ i : TwoIdx A,
        ((|matDet (leviTwo M₂ i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
        ((mobiusDenom (leviTwo M₂ i) (mobiusAct (leviTwo M₁ i) (z i))) ^ (twoWeight A i))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [leviTwo_mul, matDet_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Complex.ofReal_mul, ← mobiusDenom_mul _ _ (hslit i), mul_pow, mul_inv]
    ring
  rw [hprod]
  ring

theorem single_coord_toBergman_sigmaM (k : ℕ) (g : RealG 2) (b : Bool) {z : ℂ}
    (hz : z ∈ halfPlane b) :
    mobiusAct g z ∈ halfPlane (flip2 g b) ∧
    cayleyB (flip2 g b) (mobiusAct g z) = diskMobB b (posify2 g) (cayleyB b z) ∧
    cayleyFac b k z * (epsSign2 k g * ((diskDenB b (posify2 g) (cayleyB b z)) ^ k)⁻¹) =
      ((mobiusDenom g z) ^ k)⁻¹ * cayleyFac (flip2 g b) k (mobiusAct g z) := by
  have hzslit : z ∈ slitPlane := by
    cases b
    · exact (show z.im < 0 from hz).ne
    · exact (show 0 < z.im from hz).ne'
  have hden := mobiusDenom_ne_zero g hzslit
  by_cases hg : 0 < matDet g
  · have hpos : posify2 g = g := ite_eq_left hg
    have hfl : flip2 g b = b := ite_eq_left hg
    have heps : epsSign2 k g = 1 := ite_eq_left hg
    rw [hpos, hfl, heps, one_mul]
    cases b
    · have hzl : z ∈ lowerHalf := hz
      have hgl : mobiusAct g z ∈ lowerHalf := by
        change (mobiusAct g z).im < 0
        rw [mobiusAct_im g z]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg hzl)
          (Complex.normSq_pos.mpr hden)
      refine ⟨hgl, cayleyM_mobiusAct hzl, ?_⟩
      have hmul := mobiusDenom_mul_lower g hzl
      have hpow : (mobiusDenom g z) ^ k * (mobiusAct g z - Complex.I) ^ k =
          (z - Complex.I) ^ k * (diskDenM g (cayleyM z)) ^ k := by
        rw [← mul_pow, ← mul_pow, hmul]
      simp only [cayleyFac, diskDenB, cayleyB, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_inv, ← mul_inv, mul_comm ((z - Complex.I) ^ k), hpow, mul_comm ((z - Complex.I) ^ k)]
    · have hzu : z ∈ upperHalf := hz
      have hgu : mobiusAct g z ∈ upperHalf := by
        change 0 < (mobiusAct g z).im
        rw [mobiusAct_im g z]
        exact div_pos (mul_pos hg hzu) (Complex.normSq_pos.mpr hden)
      refine ⟨hgu, cayleyP_mobiusAct hzu, ?_⟩
      have hmul := mobiusDenom_mul_add_I g (add_I_ne_zero_of_upperHalf hzu) hden
      have hpow : (mobiusDenom g z) ^ k * (mobiusAct g z + Complex.I) ^ k =
          (z + Complex.I) ^ k * (diskDenP g (cayleyP z)) ^ k := by
        rw [← mul_pow, ← mul_pow, hmul]
      simp only [cayleyFac, diskDenB, cayleyB, ↓reduceIte]
      rw [← mul_inv, ← mul_inv, mul_comm ((z + Complex.I) ^ k), hpow, mul_comm ((z + Complex.I) ^ k)]
  · have hlt : matDet g < 0 := lt_of_le_of_ne (not_lt.mp hg) (matDet_ne_zero g)
    have hpos : posify2 g = g * epsGL := ite_eq_right hg
    have hfl : flip2 g b = !b := ite_eq_right hg
    have heps : epsSign2 k g = (-1 : ℂ) ^ k := ite_eq_right hg
    have hpos_det : 0 < matDet (g * epsGL) := by rw [matDet_mul, matDet_epsGL]; linarith
    have hact_eps : mobiusAct (g * epsGL) z = -mobiusAct g z := by
      rw [← mobiusAct_mul g epsGL hzslit, mobiusAct_epsGL]
    have hden_eps : mobiusDenom (g * epsGL) z = mobiusDenom g z := by
      rw [← mobiusDenom_mul g epsGL hzslit, mobiusDenom_epsGL, one_mul]
    rw [hpos, hfl, heps]
    cases b
    · have hzl : z ∈ lowerHalf := hz
      have hgu : mobiusAct g z ∈ upperHalf := by
        change 0 < (mobiusAct g z).im
        rw [mobiusAct_im g z]
        exact div_pos (mul_pos_of_neg_of_neg hlt hzl) (Complex.normSq_pos.mpr hden)
      have hcp : cayleyP (mobiusAct g z) = cayleyM (mobiusAct (g * epsGL) z) := by
        rw [hact_eps]
        unfold cayleyP cayleyM
        have h1 : -mobiusAct g z + Complex.I = -(mobiusAct g z - Complex.I) := by ring
        have h2 : -mobiusAct g z - Complex.I = -(mobiusAct g z + Complex.I) := by ring
        rw [h1, h2, neg_div_neg_eq]
      refine ⟨hgu, by simpa [cayleyB, diskMobB] using hcp.trans (cayleyM_mobiusAct hzl), ?_⟩
      have hmul := mobiusDenom_mul_lower (g * epsGL) hzl
      rw [hden_eps, hact_eps] at hmul
      have hpow : (mobiusDenom g z) ^ k * ((-1 : ℂ) ^ k * (mobiusAct g z + Complex.I) ^ k) =
          (z - Complex.I) ^ k * (diskDenM (g * epsGL) (cayleyM z)) ^ k := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        convert congrArg (· ^ k) hmul using 2
        ring
      have hneg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by rw [← inv_pow, inv_neg, inv_one]
      have hinv : ((mobiusDenom g z) ^ k)⁻¹ * ((mobiusAct g z + Complex.I) ^ k)⁻¹ =
          ((z - Complex.I) ^ k)⁻¹ * ((-1 : ℂ) ^ k * ((diskDenM (g * epsGL) (cayleyM z)) ^ k)⁻¹) := by
        have h1 : (((mobiusDenom g z) ^ k) * ((-1 : ℂ) ^ k * (mobiusAct g z + Complex.I) ^ k))⁻¹ =
            (((z - Complex.I) ^ k) * (diskDenM (g * epsGL) (cayleyM z)) ^ k)⁻¹ := congrArg Inv.inv hpow
        rw [mul_inv, mul_inv, mul_inv, hneg1] at h1
        have hsq1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc ((mobiusDenom g z) ^ k)⁻¹ * ((mobiusAct g z + Complex.I) ^ k)⁻¹
            = (-1 : ℂ) ^ k * (((mobiusDenom g z) ^ k)⁻¹ * ((-1 : ℂ) ^ k * ((mobiusAct g z + Complex.I) ^ k)⁻¹)) := by
                calc _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
                      (((mobiusDenom g z) ^ k)⁻¹ * ((mobiusAct g z + Complex.I) ^ k)⁻¹) := by
                        rw [hsq1, one_mul]
                  _ = _ := by ring
          _ = (-1 : ℂ) ^ k * (((z - Complex.I) ^ k)⁻¹ * ((diskDenM (g * epsGL) (cayleyM z)) ^ k)⁻¹) := by
                rw [h1]
          _ = _ := by ring
      simpa [cayleyFac, diskDenB, cayleyB] using hinv.symm
    · have hzu : z ∈ upperHalf := hz
      have hgl : mobiusAct g z ∈ lowerHalf := by
        change (mobiusAct g z).im < 0
        rw [mobiusAct_im g z]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt hzu) (Complex.normSq_pos.mpr hden)
      have hcm : cayleyM (mobiusAct g z) = cayleyP (mobiusAct (g * epsGL) z) := by
        rw [hact_eps]
        unfold cayleyM cayleyP
        have h1 : -mobiusAct g z - Complex.I = -(mobiusAct g z + Complex.I) := by ring
        have h2 : -mobiusAct g z + Complex.I = -(mobiusAct g z - Complex.I) := by ring
        rw [h1, h2, neg_div_neg_eq]
      refine ⟨hgl, by simpa [cayleyB, diskMobB] using hcm.trans (cayleyP_mobiusAct hzu), ?_⟩
      have hmul := mobiusDenom_mul_add_I (g * epsGL) (add_I_ne_zero_of_upperHalf hzu)
        (by rw [hden_eps]; exact hden)
      rw [hden_eps, hact_eps] at hmul
      have hpow : (mobiusDenom g z) ^ k * ((-1 : ℂ) ^ k * (mobiusAct g z - Complex.I) ^ k) =
          (z + Complex.I) ^ k * (diskDenP (g * epsGL) (cayleyP z)) ^ k := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        convert congrArg (· ^ k) hmul using 2
        ring
      have hneg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by rw [← inv_pow, inv_neg, inv_one]
      have hinv : ((mobiusDenom g z) ^ k)⁻¹ * ((mobiusAct g z - Complex.I) ^ k)⁻¹ =
          ((z + Complex.I) ^ k)⁻¹ * ((-1 : ℂ) ^ k * ((diskDenP (g * epsGL) (cayleyP z)) ^ k)⁻¹) := by
        have h1 : (((mobiusDenom g z) ^ k) * ((-1 : ℂ) ^ k * (mobiusAct g z - Complex.I) ^ k))⁻¹ =
            (((z + Complex.I) ^ k) * (diskDenP (g * epsGL) (cayleyP z)) ^ k)⁻¹ := congrArg Inv.inv hpow
        rw [mul_inv, mul_inv, mul_inv, hneg1] at h1
        have hsq1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc ((mobiusDenom g z) ^ k)⁻¹ * ((mobiusAct g z - Complex.I) ^ k)⁻¹
            = (-1 : ℂ) ^ k * (((mobiusDenom g z) ^ k)⁻¹ * ((-1 : ℂ) ^ k * ((mobiusAct g z - Complex.I) ^ k)⁻¹)) := by
                calc _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
                      (((mobiusDenom g z) ^ k)⁻¹ * ((mobiusAct g z - Complex.I) ^ k)⁻¹) := by
                        rw [hsq1, one_mul]
                  _ = _ := by ring
          _ = (-1 : ℂ) ^ k * (((z + Complex.I) ^ k)⁻¹ * ((diskDenP (g * epsGL) (cayleyP z)) ^ k)⁻¹) := by
                rw [h1]
          _ = _ := by ring
      simpa [cayleyFac, diskDenB, cayleyB] using hinv.symm

theorem toBergmanLevi_sigmaM (A : List WeilBlock) (M : LeviG (blockDim A)) (F : SmoothLevi A) :
    toBergmanLevi A (sigmaM A M F) = piActLevi A M (toBergmanLevi A F) := by
  funext z
  by_cases hz : z ∈ slitPoly A
  · have hslit : ∀ i : TwoIdx A, (z i).im ≠ 0 := fun i => hz i (Set.mem_univ i)
    have hmem : z ∈ ⋃ s ∈ (Finset.univ : Finset (SignChoice A)), quadrant s := by
      rwa [← slitPoly_eq_biUnion_quadrant]
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hmem
    obtain ⟨s, hzs⟩ := hmem
    have hact_q : (fun i : TwoIdx A => mobiusAct (leviTwo M i) (z i)) ∈
        quadrant (fun i => flip2 (leviTwo M i) (s i)) := fun i _ =>
      (single_coord_toBergman_sigmaM (twoWeight A i) (leviTwo M i) (s i) (hzs i (Set.mem_univ i))).1
    have hcw : ‖(fun i : TwoIdx A => cayleyB (s i) (z i) : PolyVar A)‖ ≤ 1 := by
      have : (fun i : TwoIdx A => cayleyB (s i) (z i) : PolyVar A) ∈
          Metric.closedBall (0 : PolyVar A) 1 := by
        rw [mem_closedBall_polyVar_iff]
        intro i
        have hi : z i ∈ halfPlane (s i) := hzs i (Set.mem_univ i)
        cases hsi : s i
        · rw [hsi] at hi
          have := Metric.ball_subset_closedBall (cayleyM_mem_ball hi)
          simpa [cayleyB, Metric.mem_closedBall, dist_zero_right] using this
        · rw [hsi] at hi
          have := Metric.ball_subset_closedBall (cayleyP_mem_ball hi)
          simpa [cayleyB, Metric.mem_closedBall, dist_zero_right] using this
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    rw [toBergmanLevi_quadrant A (sigmaM A M F) s hzs]
    unfold piActLevi
    rw [ite_eq_left hslit, toBergmanLevi_quadrant A F _ hact_q]
    simp only [sigmaM, ite_eq_left hcw]
    have harg : (fun i : TwoIdx A =>
        diskMobB (s i) (posify2 (leviTwo M i)) (cayleyB (s i) (z i))) =
        fun i : TwoIdx A =>
          cayleyB (flip2 (leviTwo M i) (s i)) (mobiusAct (leviTwo M i) (z i)) :=
      funext fun i => (single_coord_toBergman_sigmaM (twoWeight A i) (leviTwo M i) (s i)
        (hzs i (Set.mem_univ i))).2.1.symm
    rw [harg]
    have hfac : (∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (z i)) *
        (∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          epsSign2 (twoWeight A i) (leviTwo M i) *
          ((diskDenB (s i) (posify2 (leviTwo M i)) (cayleyB (s i) (z i))) ^ (twoWeight A i))⁻¹) =
        (∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
        (∏ i : TwoIdx A, cayleyFac (flip2 (leviTwo M i) (s i)) (twoWeight A i)
          (mobiusAct (leviTwo M i) (z i))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsc := (single_coord_toBergman_sigmaM (twoWeight A i) (leviTwo M i) (s i)
        (hzs i (Set.mem_univ i))).2.2
      calc cayleyFac (s i) (twoWeight A i) (z i) *
            (((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
              epsSign2 (twoWeight A i) (leviTwo M i) *
              ((diskDenB (s i) (posify2 (leviTwo M i)) (cayleyB (s i) (z i))) ^ (twoWeight A i))⁻¹)
          = ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
              (cayleyFac (s i) (twoWeight A i) (z i) *
                (epsSign2 (twoWeight A i) (leviTwo M i) *
                  ((diskDenB (s i) (posify2 (leviTwo M i)) (cayleyB (s i) (z i))) ^ (twoWeight A i))⁻¹)) := by
            ring
        _ = ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
              (((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹ *
                cayleyFac (flip2 (leviTwo M i) (s i)) (twoWeight A i) (mobiusAct (leviTwo M i) (z i))) := by
            rw [hsc]
        _ = _ := by ring
    calc (∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (z i)) *
          (oneChar A M *
            (∏ i : TwoIdx A,
              ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
              epsSign2 (twoWeight A i) (leviTwo M i) *
              ((diskDenB (s i) (posify2 (leviTwo M i)) (cayleyB (s i) (z i))) ^ (twoWeight A i))⁻¹) *
            F.toFun (fun i => flip2 (leviTwo M i) (s i))
              (fun i => cayleyB (flip2 (leviTwo M i) (s i)) (mobiusAct (leviTwo M i) (z i))))
        = oneChar A M *
            ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (z i)) *
              (∏ i : TwoIdx A,
                ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
                epsSign2 (twoWeight A i) (leviTwo M i) *
                ((diskDenB (s i) (posify2 (leviTwo M i)) (cayleyB (s i) (z i))) ^ (twoWeight A i))⁻¹)) *
            F.toFun (fun i => flip2 (leviTwo M i) (s i))
              (fun i => cayleyB (flip2 (leviTwo M i) (s i)) (mobiusAct (leviTwo M i) (z i))) := by
          ring
      _ = _ := by rw [hfac]; ring
  · have hnot : ¬ ∀ i : TwoIdx A, (z i).im ≠ 0 := fun h => hz (fun i _ => h i)
    unfold toBergmanLevi piActLevi
    rw [ite_eq_right hnot, ite_eq_right hnot]

theorem sigmaM_one (A : List WeilBlock) (F : SmoothLevi A) : sigmaM A 1 F = F := by
  apply toBergmanLevi_injective A
  funext z
  rw [toBergmanLevi_sigmaM]
  by_cases hz : z ∈ slitPoly A
  · exact piActLevi_one A (toBergmanLevi A F) hz
  · have hnot : ¬ ∀ i : TwoIdx A, (z i).im ≠ 0 := fun h => hz (fun i _ => h i)
    unfold toBergmanLevi piActLevi
    rw [ite_eq_right hnot, ite_eq_right hnot]

theorem sigmaM_mul (A : List WeilBlock) (M₁ M₂ : LeviG (blockDim A)) (F : SmoothLevi A) :
    sigmaM A (M₁ * M₂) F = sigmaM A M₁ (sigmaM A M₂ F) := by
  apply toBergmanLevi_injective A
  funext z
  rw [toBergmanLevi_sigmaM, toBergmanLevi_sigmaM, toBergmanLevi_sigmaM]
  by_cases hz : z ∈ slitPoly A
  · exact piActLevi_mul A M₁ M₂ (toBergmanLevi A F) hz
  · have hnot : ¬ ∀ i : TwoIdx A, (z i).im ≠ 0 := fun h => hz (fun i _ => h i)
    unfold piActLevi
    rw [ite_eq_right hnot, ite_eq_right hnot]

def innerMWeight (A : List WeilBlock) (z : PolyVar A) : ℝ :=
  ∏ i : TwoIdx A, |(z i).im| ^ (twoWeight A i - 2)

def innerM (A : List WeilBlock) (F₁ F₂ : SmoothLevi A) : ℂ :=
  ∫ z in slitPoly A,
    ((innerMWeight A z : ℝ) : ℂ) *
      (toBergmanLevi A F₁ z * starRingEnd ℂ (toBergmanLevi A F₂ z))

def polyWeight (A : List WeilBlock) (w : PolyVar A) : ℝ :=
  ∏ i : TwoIdx A, 4 * ((2 : ℝ) ^ (2 * twoWeight A i))⁻¹ * (1 - ‖w i‖ ^ 2) ^ (twoWeight A i - 2)

theorem integrableOn_quadrant_innerM {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (F₁ F₂ : SmoothLevi A) (s : SignChoice A) :
    IntegrableOn (fun z : PolyVar A =>
      ((innerMWeight A z : ℝ) : ℂ) *
        (toBergmanLevi A F₁ z * starRingEnd ℂ (toBergmanLevi A F₂ z)))
      (quadrant s) volume := by
  have him : quadrant s = Set.univ.pi (fun i : TwoIdx A => cayleyBInv (s i) '' Metric.ball (0 : ℂ) 1) := by
    simp only [quadrant, cayleyBInv_image_ball]
  rw [him, integrableOn_pi_holomorphic_iff (fun _ => Metric.ball (0 : ℂ) 1)
    (fun _ => Metric.isOpen_ball.measurableSet) (fun i => cayleyBInv (s i))
    (fun i => cayleyBInvDeriv (s i))
    (fun i w hw => hasDerivAt_cayleyBInv (s i) (one_sub_ne_zero_of_ball hw))
    (fun i => cayleyBInv_injOn (s i))]
  have hS : Set.univ.pi (fun _ : TwoIdx A => Metric.ball (0 : ℂ) 1) = Metric.ball (0 : PolyVar A) 1 := by
    ext w
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff zero_lt_one]
  rw [hS]
  have hcongr : EqOn (fun w : PolyVar A =>
      (∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) •
        (((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
          (toBergmanLevi A F₁ (fun i => cayleyBInv (s i) (w i)) *
            starRingEnd ℂ (toBergmanLevi A F₂ (fun i => cayleyBInv (s i) (w i))))))
      (fun w : PolyVar A =>
        ((polyWeight A w : ℝ) : ℂ) * (F₁.toFun s w * starRingEnd ℂ (F₂.toFun s w)))
      (Metric.ball (0 : PolyVar A) 1) := by
    intro w hw
    dsimp only
    have hq : (fun i : TwoIdx A => cayleyBInv (s i) (w i)) ∈ quadrant s := by
      intro i _
      change cayleyBInv (s i) (w i) ∈ halfPlane (s i)
      rw [← cayleyBInv_image_ball (s i)]
      exact ⟨w i, by rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i, rfl⟩
    have hcw : (fun i : TwoIdx A => cayleyB (s i) (cayleyBInv (s i) (w i))) = w :=
      funext fun i => cayleyB_cayleyBInv (s i) (one_sub_ne_zero_of_ball (by
        rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i))
    rw [toBergmanLevi_quadrant A F₁ s hq, toBergmanLevi_quadrant A F₂ s hq, hcw,
      Complex.real_smul, map_mul, map_prod]
    have hfac : (((∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) : ℝ) : ℂ) *
        ((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
        ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))) *
          (∏ i : TwoIdx A, starRingEnd ℂ (cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))))) =
        ((polyWeight A w : ℝ) : ℂ) := by
      unfold innerMWeight polyWeight
      rw [← Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_prod, Complex.ofReal_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_assoc, cayleyB_weight_factor (s i) (twoWeight A i) (twoWeight_ge_two hwt i)
          (by rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i)]
    calc (((∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) : ℝ) : ℂ) *
          (((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
            ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))) *
              F₁.toFun s w *
              ((∏ i : TwoIdx A, starRingEnd ℂ (cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i)))) *
                starRingEnd ℂ (F₂.toFun s w))))
        = ((((∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) : ℝ) : ℂ) *
            ((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
            ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))) *
              (∏ i : TwoIdx A, starRingEnd ℂ (cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i)))))) *
            (F₁.toFun s w * starRingEnd ℂ (F₂.toFun s w)) := by ring
      _ = _ := by rw [hfac]
  rw [integrableOn_congr_fun hcongr Metric.isOpen_ball.measurableSet]
  have hcont : ContinuousOn (fun w : PolyVar A =>
      ((polyWeight A w : ℝ) : ℂ) * (F₁.toFun s w * starRingEnd ℂ (F₂.toFun s w)))
      (Metric.closedBall 0 1) := by
    have hpw : Continuous (polyWeight A) := by
      unfold polyWeight
      exact continuous_finsetProd _ fun i _ =>
        continuous_const.mul ((continuous_const.sub (((continuous_apply i).norm).pow 2)).pow _)
    exact (Complex.continuous_ofReal.comp hpw).continuousOn.mul
      ((F₁.smooth s).continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn (F₂.smooth s).continuousOn))
  exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall

theorem integrableOn_innerM {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F₁ F₂ : SmoothLevi A) :
    IntegrableOn (fun z : PolyVar A =>
      ((innerMWeight A z : ℝ) : ℂ) *
        (toBergmanLevi A F₁ z * starRingEnd ℂ (toBergmanLevi A F₂ z)))
      (slitPoly A) volume := by
  rw [slitPoly_eq_biUnion_quadrant]
  exact integrableOn_finset_iUnion.mpr fun s _ => integrableOn_quadrant_innerM hwt F₁ F₂ s

theorem setIntegral_finset_biUnion_eq_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} (t : Finset ι) {s : ι → Set α} {f : α → E}
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : (t : Set ι).PairwiseDisjoint s)
    (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (s a) (⋃ i ∈ t, s i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hmeas : MeasurableSet (⋃ i ∈ t, s i) :=
      Finset.measurableSet_biUnion t fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have hint1 : IntegrableOn f (s a) μ := hf a (Finset.mem_insert_self a t)
    have hint2 : IntegrableOn f (⋃ i ∈ t, s i) μ :=
      integrableOn_finset_iUnion.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [setIntegral_union hdisj hmeas hint1 hint2]
    congr 1
    exact ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      (hd.subset (by simp)) (fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem innerM_eq_polydisk_sum {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F₁ F₂ : SmoothLevi A) :
    innerM A F₁ F₂ =
      ∑ s : SignChoice A, ∫ w in Metric.ball (0 : PolyVar A) 1,
        ((polyWeight A w : ℝ) : ℂ) * (F₁.toFun s w * starRingEnd ℂ (F₂.toFun s w)) := by
  unfold innerM
  rw [slitPoly_eq_biUnion_quadrant,
    setIntegral_finset_biUnion_eq_sum Finset.univ (fun s _ => measurableSet_quadrant s)
      (pairwiseDisjoint_quadrant A)
      (fun s _ => integrableOn_quadrant_innerM hwt F₁ F₂ s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have him : quadrant s = Set.univ.pi (fun i : TwoIdx A => cayleyBInv (s i) '' Metric.ball (0 : ℂ) 1) := by
    simp only [quadrant, cayleyBInv_image_ball]
  rw [him, integral_pi_holomorphic (fun _ => Metric.ball (0 : ℂ) 1)
    (fun _ => Metric.isOpen_ball.measurableSet) (fun i => cayleyBInv (s i))
    (fun i => cayleyBInvDeriv (s i))
    (fun i w hw => hasDerivAt_cayleyBInv (s i) (one_sub_ne_zero_of_ball hw))
    (fun i => cayleyBInv_injOn (s i))]
  have hS : Set.univ.pi (fun _ : TwoIdx A => Metric.ball (0 : ℂ) 1) = Metric.ball (0 : PolyVar A) 1 := by
    ext w
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff zero_lt_one]
  rw [hS]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w hw => ?_
  have hq : (fun i : TwoIdx A => cayleyBInv (s i) (w i)) ∈ quadrant s := by
    intro i _
    change cayleyBInv (s i) (w i) ∈ halfPlane (s i)
    rw [← cayleyBInv_image_ball (s i)]
    exact ⟨w i, by rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i, rfl⟩
  have hcw : (fun i : TwoIdx A => cayleyB (s i) (cayleyBInv (s i) (w i))) = w :=
    funext fun i => cayleyB_cayleyBInv (s i) (one_sub_ne_zero_of_ball (by
      rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i))
  rw [toBergmanLevi_quadrant A F₁ s hq, toBergmanLevi_quadrant A F₂ s hq, hcw,
    Complex.real_smul, map_mul, map_prod]
  have hfac : (((∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) : ℝ) : ℂ) *
      ((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
      ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))) *
        (∏ i : TwoIdx A, starRingEnd ℂ (cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))))) =
      ((polyWeight A w : ℝ) : ℂ) := by
    unfold innerMWeight polyWeight
    rw [← Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_prod, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_assoc, cayleyB_weight_factor (s i) (twoWeight A i) (twoWeight_ge_two hwt i)
        (by rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i)]
  calc (((∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) : ℝ) : ℂ) *
        (((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
          ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))) *
            F₁.toFun s w *
            ((∏ i : TwoIdx A, starRingEnd ℂ (cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i)))) *
              starRingEnd ℂ (F₂.toFun s w))))
      = ((((∏ i : TwoIdx A, ‖cayleyBInvDeriv (s i) (w i)‖ ^ 2) : ℝ) : ℂ) *
          ((innerMWeight A (fun i => cayleyBInv (s i) (w i)) : ℝ) : ℂ) *
          ((∏ i : TwoIdx A, cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i))) *
            (∏ i : TwoIdx A, starRingEnd ℂ (cayleyFac (s i) (twoWeight A i) (cayleyBInv (s i) (w i)))))) *
          (F₁.toFun s w * starRingEnd ℂ (F₂.toFun s w)) := by ring
    _ = _ := by rw [hfac]

theorem innerM_add_left {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F₁ F₂ F₃ : SmoothLevi A) :
    innerM A (F₁ + F₂) F₃ = innerM A F₁ F₃ + innerM A F₂ F₃ := by
  unfold innerM
  rw [← integral_add (integrableOn_innerM hwt F₁ F₃) (integrableOn_innerM hwt F₂ F₃)]
  refine setIntegral_congr_fun (measurableSet_slitPoly A) fun z _ => ?_
  rw [toBergmanLevi_add]
  ring

theorem innerM_add_right {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F₁ F₂ F₃ : SmoothLevi A) :
    innerM A F₁ (F₂ + F₃) = innerM A F₁ F₂ + innerM A F₁ F₃ := by
  unfold innerM
  rw [← integral_add (integrableOn_innerM hwt F₁ F₂) (integrableOn_innerM hwt F₁ F₃)]
  refine setIntegral_congr_fun (measurableSet_slitPoly A) fun z _ => ?_
  rw [toBergmanLevi_add, map_add]
  ring

theorem innerM_smul_left {A : List WeilBlock} (c : ℂ) (F₁ F₂ : SmoothLevi A) :
    innerM A (c • F₁) F₂ = c * innerM A F₁ F₂ := by
  unfold innerM
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_slitPoly A) fun z _ => ?_
  rw [toBergmanLevi_smul]
  ring

theorem innerM_smul_right {A : List WeilBlock} (c : ℂ) (F₁ F₂ : SmoothLevi A) :
    innerM A F₁ (c • F₂) = starRingEnd ℂ c * innerM A F₁ F₂ := by
  unfold innerM
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_slitPoly A) fun z _ => ?_
  rw [toBergmanLevi_smul, map_mul]
  ring

theorem innerM_zero_left {A : List WeilBlock} (F : SmoothLevi A) : innerM A 0 F = 0 := by
  simpa using innerM_smul_left (A := A) 0 0 F

theorem innerM_conj_symm {A : List WeilBlock} (F₁ F₂ : SmoothLevi A) :
    starRingEnd ℂ (innerM A F₁ F₂) = innerM A F₂ F₁ := by
  unfold innerM
  rw [← integral_conj]
  refine setIntegral_congr_fun (measurableSet_slitPoly A) fun z _ => ?_
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

theorem polyWeight_pos {A : List WeilBlock} {w : PolyVar A}
    (hw : w ∈ Metric.ball (0 : PolyVar A) 1) : 0 < polyWeight A w := by
  unfold polyWeight
  refine Finset.prod_pos fun i _ => ?_
  have hi : ‖w i‖ < 1 := mem_ball_polyVar_iff.mp hw i
  have h1 : 0 < 1 - ‖w i‖ ^ 2 := by nlinarith [norm_nonneg (w i)]
  positivity

theorem innerM_self_eq_ofReal {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F : SmoothLevi A) :
    innerM A F F =
      ((∑ s : SignChoice A, ∫ w in Metric.ball (0 : PolyVar A) 1,
        polyWeight A w * ‖F.toFun s w‖ ^ 2 : ℝ) : ℂ) := by
  rw [innerM_eq_polydisk_sum hwt F F, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hint : IntegrableOn (fun w : PolyVar A => polyWeight A w * ‖F.toFun s w‖ ^ 2)
      (Metric.ball (0 : PolyVar A) 1) volume := by
    have hpw : Continuous (polyWeight A) := by
      unfold polyWeight
      exact continuous_finsetProd _ fun i _ =>
        continuous_const.mul ((continuous_const.sub (((continuous_apply i).norm).pow 2)).pow _)
    have hcont : ContinuousOn (fun w : PolyVar A => polyWeight A w * ‖F.toFun s w‖ ^ 2)
        (Metric.closedBall 0 1) :=
      hpw.continuousOn.mul (((F.smooth s).continuousOn.norm).pow 2)
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have h := Complex.ofRealCLM.integral_comp_comm hint
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj'] using h

theorem innerM_self_re {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F : SmoothLevi A) :
    (innerM A F F).re =
      ∑ s : SignChoice A, ∫ w in Metric.ball (0 : PolyVar A) 1,
        polyWeight A w * ‖F.toFun s w‖ ^ 2 := by
  rw [innerM_self_eq_ofReal hwt F, Complex.ofReal_re]

theorem innerM_self_nonneg {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F : SmoothLevi A) :
    0 ≤ (innerM A F F).re := by
  rw [innerM_self_re hwt F]
  refine Finset.sum_nonneg fun s _ => setIntegral_nonneg Metric.isOpen_ball.measurableSet fun w hw => ?_
  exact mul_nonneg (polyWeight_pos hw).le (sq_nonneg _)

theorem innerM_self_eq_zero_iff {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F : SmoothLevi A) :
    innerM A F F = 0 ↔ F = 0 := by
  constructor
  · intro h0
    have hre : ∑ s : SignChoice A, ∫ w in Metric.ball (0 : PolyVar A) 1,
        polyWeight A w * ‖F.toFun s w‖ ^ 2 = 0 := by
      rw [← innerM_self_re hwt F, h0, Complex.zero_re]
    have hterm_nn : ∀ s : SignChoice A,
        0 ≤ ∫ w in Metric.ball (0 : PolyVar A) 1, polyWeight A w * ‖F.toFun s w‖ ^ 2 :=
      fun s => setIntegral_nonneg Metric.isOpen_ball.measurableSet fun w hw =>
        mul_nonneg (polyWeight_pos hw).le (sq_nonneg _)
    have heach : ∀ s : SignChoice A,
        ∫ w in Metric.ball (0 : PolyVar A) 1, polyWeight A w * ‖F.toFun s w‖ ^ 2 = 0 := by
      intro s
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hterm_nn t)).mp hre s (Finset.mem_univ s)
    ext s w hw
    have hpw : Continuous (polyWeight A) := by
      unfold polyWeight
      exact continuous_finsetProd _ fun i _ =>
        continuous_const.mul ((continuous_const.sub (((continuous_apply i).norm).pow 2)).pow _)
    have hcont : ContinuousOn (fun u : PolyVar A => polyWeight A u * ‖F.toFun s u‖ ^ 2)
        (Metric.ball 0 1) :=
      hpw.continuousOn.mul ((((F.smooth s).continuousOn.mono Metric.ball_subset_closedBall).norm).pow 2)
    have hint : IntegrableOn (fun u : PolyVar A => polyWeight A u * ‖F.toFun s u‖ ^ 2)
        (Metric.ball 0 1) volume := by
      have hc : ContinuousOn (fun u : PolyVar A => polyWeight A u * ‖F.toFun s u‖ ^ 2)
          (Metric.closedBall 0 1) :=
        hpw.continuousOn.mul (((F.smooth s).continuousOn.norm).pow 2)
      exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have hae : (fun u : PolyVar A => polyWeight A u * ‖F.toFun s u‖ ^ 2) =ᵐ[volume.restrict (Metric.ball 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
          (Eventually.of_forall fun u hu => mul_nonneg (polyWeight_pos hu).le (sq_nonneg _))) hint).mp (heach s)
    have hweq : polyWeight A w * ‖F.toFun s w‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < polyWeight A w * ‖F.toFun s w‖ ^ 2 :=
        lt_of_le_of_ne (mul_nonneg (polyWeight_pos hw).le (sq_nonneg _)) (Ne.symm hne)
      let U := Metric.ball (0 : PolyVar A) 1 ∩ {u : PolyVar A | 0 < polyWeight A u * ‖F.toFun s u‖ ^ 2}
      have hUo : IsOpen U := hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
      have hUp : 0 < volume U := hUo.measure_pos volume ⟨w, hw, hpos⟩
      have hU0 : volume U = 0 := by
        have hsub : U ⊆ Metric.ball (0 : PolyVar A) 1 ∩ {u : PolyVar A | polyWeight A u * ‖F.toFun s u‖ ^ 2 ≠ 0} :=
          fun u ⟨hu1, hu2⟩ => ⟨hu1, hu2.ne'⟩
        have hzero : volume (Metric.ball (0 : PolyVar A) 1 ∩ {u : PolyVar A | polyWeight A u * ‖F.toFun s u‖ ^ 2 ≠ 0}) = 0 := by
          have := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hae
          simpa [ae_iff, Set.compl_def, Set.inter_def] using this
        exact measure_mono_null hsub hzero
      exact hUp.ne' hU0
    have hn0 : ‖F.toFun s w‖ ^ 2 = 0 := (mul_eq_zero.mp hweq).resolve_left (polyWeight_pos hw).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
  · rintro rfl
    exact innerM_zero_left 0

theorem innerM_sigmaM {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (M : LeviG (blockDim A)) (F₁ F₂ : SmoothLevi A) :
    innerM A (sigmaM A M F₁) (sigmaM A M F₂) = innerM A F₁ F₂ := by
  unfold innerM
  have him : slitPoly A = Set.univ.pi (fun i : TwoIdx A => mobiusAct (leviTwo M i) '' slitPlane) := by
    simp only [slitPoly, mobiusAct_image_slitPlane]
  conv_rhs =>
    rw [him, integral_pi_holomorphic (fun _ => slitPlane) (fun _ => measurableSet_slitPlane)
      (fun i => mobiusAct (leviTwo M i))
      (fun i z => (matDet (leviTwo M i) : ℂ) / (mobiusDenom (leviTwo M i) z) ^ 2)
      (fun i z hz => hasDerivAt_mobiusAct (leviTwo M i) hz)
      (fun i => mobiusAct_injOn (leviTwo M i))]
  refine setIntegral_congr_fun (measurableSet_slitPoly A) fun z hz => ?_
  have hslit : ∀ i : TwoIdx A, (z i).im ≠ 0 := fun i => hz i (Set.mem_univ i)
  rw [toBergmanLevi_sigmaM, toBergmanLevi_sigmaM, Complex.real_smul]
  unfold piActLevi
  rw [ite_eq_left hslit, ite_eq_left hslit]
  have hcoord : ∀ i : TwoIdx A,
      ((|(z i).im| ^ (twoWeight A i - 2) : ℝ) : ℂ) *
        ((((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
            ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
          starRingEnd ℂ (((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
            ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹)) =
        ((‖(matDet (leviTwo M i) : ℂ) / (mobiusDenom (leviTwo M i) (z i)) ^ 2‖ ^ 2 : ℝ) : ℂ) *
          ((|(mobiusAct (leviTwo M i) (z i)).im| ^ (twoWeight A i - 2) : ℝ) : ℂ) := by
    intro i
    have h := piFun_weight_identity (twoWeight A i) (twoWeight_ge_two hwt i) (leviTwo M i)
      (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (hslit i)
    simpa only [piFun_apply_slit _ _ _ (hslit i), mul_one, map_one] using h
  have hprod : ((innerMWeight A z : ℝ) : ℂ) *
      ((∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
        starRingEnd ℂ (∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹)) =
      (((∏ i : TwoIdx A, ‖(matDet (leviTwo M i) : ℂ) / (mobiusDenom (leviTwo M i) (z i)) ^ 2‖ ^ 2) : ℝ) : ℂ) *
        ((innerMWeight A (fun i => mobiusAct (leviTwo M i) (z i)) : ℝ) : ℂ) := by
    unfold innerMWeight
    rw [map_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_prod,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hcoord i
  calc ((innerMWeight A z : ℝ) : ℂ) *
        (oneChar A M *
          (∏ i : TwoIdx A,
            ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
            ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
          toBergmanLevi A F₁ (fun i => mobiusAct (leviTwo M i) (z i)) *
          starRingEnd ℂ (oneChar A M *
            (∏ i : TwoIdx A,
              ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
              ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
            toBergmanLevi A F₂ (fun i => mobiusAct (leviTwo M i) (z i))))
      = (oneChar A M * starRingEnd ℂ (oneChar A M)) *
          (((innerMWeight A z : ℝ) : ℂ) *
            ((∏ i : TwoIdx A,
                ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
                ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹) *
              starRingEnd ℂ (∏ i : TwoIdx A,
                ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
                ((mobiusDenom (leviTwo M i) (z i)) ^ (twoWeight A i))⁻¹))) *
          (toBergmanLevi A F₁ (fun i => mobiusAct (leviTwo M i) (z i)) *
            starRingEnd ℂ (toBergmanLevi A F₂ (fun i => mobiusAct (leviTwo M i) (z i)))) := by
        simp only [map_mul]
        ring
    _ = _ := by rw [oneChar_mul_conj, one_mul, hprod]; ring

theorem innerM_JM {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F₁ F₂ : SmoothLevi A) :
    innerM A (JM A F₁) (JM A F₂) = innerM A F₂ F₁ := by
  rw [innerM_eq_polydisk_sum hwt (JM A F₁) (JM A F₂), innerM_eq_polydisk_sum hwt F₂ F₁]
  let e : SignChoice A ≃ SignChoice A :=
    { toFun := fun s i => !(s i)
      invFun := fun s i => !(s i)
      left_inv := fun s => funext fun i => Bool.not_not (s i)
      right_inv := fun s => funext fun i => Bool.not_not (s i) }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  have him : (conjPiCLM (TwoIdx A) : PolyVar A → PolyVar A) '' Metric.ball (0 : PolyVar A) 1 =
      Metric.ball (0 : PolyVar A) 1 := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_ball_polyVar_iff]
      intro i
      simpa [conjPiCLM] using mem_ball_polyVar_iff.mp hu i
    · intro hw
      refine ⟨conjPiCLM (TwoIdx A) w, ?_, funext fun i => by simp [conjPiCLM]⟩
      rw [mem_ball_polyVar_iff]
      intro i
      simpa [conjPiCLM] using mem_ball_polyVar_iff.mp hw i
  have hinj : InjOn (conjPiCLM (TwoIdx A) : PolyVar A → PolyVar A) (Metric.ball (0 : PolyVar A) 1) := by
    intro u₁ _ u₂ _ h
    funext i
    exact (starRingEnd ℂ).injective (congrFun h i)
  have hfd : ∀ u ∈ Metric.ball (0 : PolyVar A) 1,
      HasFDerivWithinAt (conjPiCLM (TwoIdx A) : PolyVar A → PolyVar A) (conjPiCLM (TwoIdx A))
        (Metric.ball (0 : PolyVar A) 1) u :=
    fun u _ => (conjPiCLM (TwoIdx A)).hasFDerivAt.hasFDerivWithinAt
  have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    Metric.isOpen_ball.measurableSet hfd hinj
    (fun w : PolyVar A => ((polyWeight A w : ℝ) : ℂ) * (F₂.toFun s w * starRingEnd ℂ (F₁.toFun s w)))
  rw [him] at hch
  rw [hch]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ => ?_
  rw [abs_det_conjPiCLM, one_smul]
  have hpw : polyWeight A (conjPiCLM (TwoIdx A) w) = polyWeight A w := by
    unfold polyWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [conjPiCLM]
  have hcw : conjPiCLM (TwoIdx A) w = fun i : TwoIdx A => starRingEnd ℂ (w i) := rfl
  rw [hpw, hcw]
  simp only [e, Equiv.coe_fn_mk, JM, starRingEnd_self_apply]
  have hnot : (fun i : TwoIdx A => !!(s i)) = s := funext fun i => Bool.not_not (s i)
  rw [hnot]
  ring

def constLevi (A : List WeilBlock) : ℝ :=
  ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (3 - (twoWeight A i : ℤ))

theorem constLevi_nonneg (A : List WeilBlock) : 0 ≤ constLevi A :=
  Finset.prod_nonneg fun _ _ => mul_nonneg Real.pi_pos.le (by positivity)

theorem single_coord_disk_bound (k : ℕ) (hk : 2 ≤ k) (b : Bool)
    {g : RealG 2} (hg : 0 < matDet g) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    let ζ : ℂ := if b then starRingEnd ℂ (betaG g) / starRingEnd ℂ (alphaG g)
      else betaG g / alphaG g
    4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖w‖ ^ 2) ^ (k - 2) *
      (|matDet g| ^ ((k : ℝ) / 2) * ‖((diskDenB b g w) ^ k)⁻¹‖) ≤
      (4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (1 - ‖ζ‖ ^ 2)) * (‖1 + ζ * w‖ ^ 2)⁻¹ := by
  intro ζ
  have hα_pos : 0 < ‖alphaG g‖ := by
    have hsq : 0 < ‖alphaG g‖ ^ 2 := by
      linarith [norm_alphaG_sq_sub_betaG_sq g, sq_nonneg ‖betaG g‖]
    nlinarith [norm_nonneg (alphaG g)]
  have hα_ne : alphaG g ≠ 0 := norm_pos_iff.mp hα_pos
  have hζ_norm : ‖ζ‖ = ‖betaG g‖ / ‖alphaG g‖ := by
    cases b <;> simp [ζ]
  have hζ_lt : ‖ζ‖ < 1 := by
    rw [hζ_norm, div_lt_one hα_pos]
    have hsq : ‖betaG g‖ ^ 2 < ‖alphaG g‖ ^ 2 := by linarith [norm_alphaG_sq_sub_betaG_sq g]
    nlinarith [norm_nonneg (betaG g)]
  have h1ζ : 1 - ‖ζ‖ ^ 2 = matDet g / ‖alphaG g‖ ^ 2 := by
    rw [hζ_norm, div_pow, ← norm_alphaG_sq_sub_betaG_sq g]
    field_simp [hα_pos.ne']
  have h1ζ_pos : 0 < 1 - ‖ζ‖ ^ 2 := by rw [h1ζ]; exact div_pos hg (pow_pos hα_pos 2)
  have h1ζ_le1 : 1 - ‖ζ‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖ζ‖]
  have hden_norm_eq : ‖diskDenB b g w‖ = ‖alphaG g‖ * ‖1 + ζ * w‖ := by
    cases b
    · simp only [diskDenB, Bool.false_eq_true, ↓reduceIte, diskDenM, ζ]
      have hsplit : betaG g * w + alphaG g = alphaG g * (1 + betaG g / alphaG g * w) := by
        field_simp [hα_ne]; ring
      rw [hsplit, norm_mul]
    · simp only [diskDenB, ↓reduceIte, diskDenP, ζ]
      have hne : starRingEnd ℂ (alphaG g) ≠ 0 := (map_ne_zero _).mpr hα_ne
      have hsplit : starRingEnd ℂ (betaG g) * w + starRingEnd ℂ (alphaG g) =
          starRingEnd ℂ (alphaG g) * (1 + starRingEnd ℂ (betaG g) / starRingEnd ℂ (alphaG g) * w) := by
        field_simp [hne]; ring
      rw [hsplit, norm_mul, RCLike.norm_conj]
  have h1ζw_pos : 0 < ‖1 + ζ * w‖ := by
    have h := diskDenB_ne_zero b hg (Metric.ball_subset_closedBall hw)
    have hpos : 0 < ‖diskDenB b g w‖ := norm_pos_iff.mpr h
    rw [hden_norm_eq] at hpos
    exact pos_of_mul_pos_right hpos hα_pos.le
  have hratio_le2 : (1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖ ≤ 2 := by
    have htri : 1 - ‖w‖ ≤ ‖1 + ζ * w‖ := by
      have h1 : 1 - ‖ζ * w‖ ≤ ‖1 + ζ * w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(ζ * w))
        simpa [sub_neg_eq_add] using this
      have h2 : ‖ζ * w‖ ≤ ‖w‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg w) hζ_lt.le
      linarith
    have hwlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have h1w2 : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
    rw [div_le_iff₀ h1ζw_pos]
    linarith
  have hrpow_le : (1 - ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ 1 - ‖ζ‖ ^ 2 := by
    conv_rhs => rw [← Real.rpow_one (1 - ‖ζ‖ ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_ge h1ζ_pos h1ζ_le1 (by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith)
  have hdet_alpha : |matDet g| ^ ((k : ℝ) / 2) * (‖alphaG g‖ ^ k)⁻¹ = (1 - ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [abs_of_pos hg, h1ζ, Real.div_rpow hg.le (sq_nonneg _), ← Real.rpow_natCast ‖alphaG g‖ 2,
      ← Real.rpow_mul hα_pos.le, show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast, div_eq_mul_inv (matDet g ^ ((k : ℝ) / 2))]
  have hden_inv : ‖((diskDenB b g w) ^ k)⁻¹‖ = (‖alphaG g‖ ^ k)⁻¹ * (‖1 + ζ * w‖ ^ k)⁻¹ := by
    rw [norm_inv, norm_pow, hden_norm_eq, mul_pow, mul_inv]
  have hsplit_k : (1 - ‖w‖ ^ 2) ^ (k - 2) * (‖1 + ζ * w‖ ^ k)⁻¹ =
      ((1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖) ^ (k - 2) * (‖1 + ζ * w‖ ^ 2)⁻¹ := by
    rw [div_pow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add, show k - 2 + 2 = k by omega]
  have hnn_ratio : 0 ≤ (1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖ := by
    have hwlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact div_nonneg (by nlinarith [norm_nonneg w]) h1ζw_pos.le
  have hpow_ratio : ((1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖) ^ (k - 2) ≤ (2 : ℝ) ^ (k - 2) :=
    pow_le_pow_left₀ hnn_ratio hratio_le2 (k - 2)
  have heq : 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖w‖ ^ 2) ^ (k - 2) *
      (|matDet g| ^ ((k : ℝ) / 2) * ‖((diskDenB b g w) ^ k)⁻¹‖) =
      4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) *
        ((1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖) ^ (k - 2) * (‖1 + ζ * w‖ ^ 2)⁻¹ := by
    rw [hden_inv]
    calc 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖w‖ ^ 2) ^ (k - 2) *
          (|matDet g| ^ ((k : ℝ) / 2) * ((‖alphaG g‖ ^ k)⁻¹ * (‖1 + ζ * w‖ ^ k)⁻¹))
        = 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (|matDet g| ^ ((k : ℝ) / 2) * (‖alphaG g‖ ^ k)⁻¹) *
            ((1 - ‖w‖ ^ 2) ^ (k - 2) * (‖1 + ζ * w‖ ^ k)⁻¹) := by ring
      _ = _ := by rw [hdet_alpha, hsplit_k]; ring
  rw [heq]
  have hc0 : 0 ≤ 4 * ((2 : ℝ) ^ (2 * k))⁻¹ := by positivity
  have h1 : 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) *
      ((1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖) ^ (k - 2) ≤
      4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (1 - ‖ζ‖ ^ 2) := by
    calc 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) *
          ((1 - ‖w‖ ^ 2) / ‖1 + ζ * w‖) ^ (k - 2)
        ≤ 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖ζ‖ ^ 2) * (2 : ℝ) ^ (k - 2) := by gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem single_coord_integral_bound (k : ℕ) (hk : 2 ≤ k) (b : Bool)
    (g : RealG 2) :
    let gp := posify2 g
    let ζ : ℂ := if b then starRingEnd ℂ (betaG gp) / starRingEnd ℂ (alphaG gp)
      else betaG gp / alphaG gp
    (4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (1 - ‖ζ‖ ^ 2)) *
      (∫ w in Metric.ball (0 : ℂ) 1, (‖1 + ζ * w‖ ^ 2)⁻¹) ≤
      Real.pi * (2 : ℝ) ^ (2 - (k : ℤ)) * XiR 2 g := by
  intro gp ζ
  have hg : 0 < matDet gp := matDet_posify2_pos g
  have hα_pos : 0 < ‖alphaG gp‖ := by
    have hsq : 0 < ‖alphaG gp‖ ^ 2 := by
      linarith [norm_alphaG_sq_sub_betaG_sq gp, sq_nonneg ‖betaG gp‖]
    nlinarith [norm_nonneg (alphaG gp)]
  have hζ_norm : ‖ζ‖ = ‖betaG gp‖ / ‖alphaG gp‖ := by
    cases b <;> simp [ζ]
  have hζ_lt : ‖ζ‖ < 1 := by
    rw [hζ_norm, div_lt_one hα_pos]
    have hsq : ‖betaG gp‖ ^ 2 < ‖alphaG gp‖ ^ 2 := by linarith [norm_alphaG_sq_sub_betaG_sq gp]
    nlinarith [norm_nonneg (betaG gp)]
  have h1ζ : 1 - ‖ζ‖ ^ 2 = matDet gp / ‖alphaG gp‖ ^ 2 := by
    rw [hζ_norm, div_pow, ← norm_alphaG_sq_sub_betaG_sq gp]
    field_simp [hα_pos.ne']
  have h1ζ_pos : 0 < 1 - ‖ζ‖ ^ 2 := by rw [h1ζ]; exact div_pos hg (pow_pos hα_pos 2)
  have hsqrt_bound : Real.sqrt (1 - ‖ζ‖ ^ 2) ≤ 2 * (Real.sqrt |matDet gp| / Real.sqrt (frobNormSq gp)) := by
    have hα_frob : ‖alphaG gp‖ ^ 2 = (frobNormSq gp + 2 * matDet gp) / 4 := by
      have h1 := norm_alphaG_sq_sub_betaG_sq gp
      have h2 := norm_alphaG_sq_add_betaG_sq gp
      rw [frobNormSq_eq]
      linarith
    have hle : 1 - ‖ζ‖ ^ 2 ≤ 4 * |matDet gp| / frobNormSq gp := by
      rw [h1ζ, hα_frob, abs_of_pos hg]
      have hf : 0 < frobNormSq gp := frobNormSq_pos gp
      have hd : 0 < frobNormSq gp + 2 * matDet gp := by linarith
      rw [div_div_eq_mul_div, div_le_div_iff₀ hd hf]
      nlinarith
    calc Real.sqrt (1 - ‖ζ‖ ^ 2)
        ≤ Real.sqrt (4 * |matDet gp| / frobNormSq gp) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (4 * |matDet gp|) / Real.sqrt (frobNormSq gp) := Real.sqrt_div (by positivity) _
      _ = 2 * (Real.sqrt |matDet gp| / Real.sqrt (frobNormSq gp)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num, mul_div_assoc]
  have hconst_eq : 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (2 * Real.pi) * 2 =
      Real.pi * (2 : ℝ) ^ (2 - (k : ℤ)) := by
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    have heq : (2 : ℝ) ^ (2 : ℤ) * ((2 : ℝ) ^ ((2 * k : ℕ) : ℤ))⁻¹ * (2 : ℝ) ^ ((k - 2 : ℕ) : ℤ) *
        (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1 : ℤ) = (2 : ℝ) ^ (2 - (k : ℤ)) := by
      rw [← _root_.zpow_neg, ← zpow_add₀ h2, ← zpow_add₀ h2, ← zpow_add₀ h2, ← zpow_add₀ h2]
      congr 1; omega
    have heq' : 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * 2 * 2 = (2 : ℝ) ^ (2 - (k : ℤ)) := by
      simpa only [zpow_natCast, zpow_one, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] using heq
    calc 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (2 * Real.pi) * 2
        = Real.pi * (4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * 2 * 2) := by ring
      _ = Real.pi * (2 : ℝ) ^ (2 - (k : ℤ)) := by rw [heq']
  have hXi : Xi2 gp = XiR 2 g := by
    rw [Xi2_eq_XiR]
    unfold gp posify2
    split_ifs
    · rfl
    · exact XiR_mul_right_K g epsGL_mem_Ksub
  calc (4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (1 - ‖ζ‖ ^ 2)) *
        (∫ w in Metric.ball (0 : ℂ) 1, (‖1 + ζ * w‖ ^ 2)⁻¹)
      ≤ (4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (1 - ‖ζ‖ ^ 2)) *
        (2 * Real.pi / Real.sqrt (1 - ‖ζ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (disk_inv_sq_bound ζ hζ_lt) (by positivity)
    _ = 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (2 * Real.pi) *
          ((1 - ‖ζ‖ ^ 2) / Real.sqrt (1 - ‖ζ‖ ^ 2)) := by ring
    _ = 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (2 * Real.pi) *
          Real.sqrt (1 - ‖ζ‖ ^ 2) := by rw [Real.div_sqrt]
    _ ≤ 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (2 * Real.pi) *
          (2 * (Real.sqrt |matDet gp| / Real.sqrt (frobNormSq gp))) :=
        mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)
    _ = (4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (k - 2) * (2 * Real.pi) * 2) *
          (Real.sqrt |matDet gp| / Real.sqrt (frobNormSq gp)) := by ring
    _ = Real.pi * (2 : ℝ) ^ (2 - (k : ℤ)) * (Real.sqrt |matDet gp| / Real.sqrt (frobNormSq gp)) := by
        rw [hconst_eq]
    _ ≤ Real.pi * (2 : ℝ) ^ (2 - (k : ℤ)) * Xi2 gp :=
        mul_le_mul_of_nonneg_left (Xi2_ge_det_div_frob gp) (by positivity)
    _ = Real.pi * (2 : ℝ) ^ (2 - (k : ℤ)) * XiR 2 g := by rw [hXi]

theorem prod_XiR_eq_twoIdx (A : List WeilBlock) (M : LeviG (blockDim A)) :
    ∏ r : Fin A.length, XiR (blockDim A r) (M r) =
      ∏ i : TwoIdx A, XiR 2 (leviTwo M i) := by
  have h1 : ∀ r : Fin A.length, r ∉ Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2) →
      XiR (blockDim A r) (M r) = 1 := by
    intro r hr
    have hne : blockDim A r ≠ 2 := by simpa using hr
    have hdim1 : blockDim A r = 1 := (blockDim_eq_one_or_two A r).resolve_right hne
    rw [← XiR_castGL hdim1 (M r), XiR_one_dim]
  rw [← Finset.prod_subset (Finset.filter_subset _ _) (fun r _ hr => h1 r hr),
    Finset.prod_subtype (p := fun r : Fin A.length => blockDim A r = 2)
      (Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2))
      (fun r => by simp)]
  exact Finset.prod_congr rfl fun i _ => (XiR_castGL i.2 (M i.1)).symm

theorem matrixCoeff_levi_bound {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (M : LeviG (blockDim A)) (F₁ F₂ : SmoothLevi A) :
    ‖innerM A (sigmaM A M F₁) F₂‖ ≤
      (constLevi A * supNormLevi F₁ * supNormLevi F₂) *
        ∏ r : Fin A.length, XiR (blockDim A r) (M r) := by
  rw [innerM_eq_polydisk_sum hwt (sigmaM A M F₁) F₂, prod_XiR_eq_twoIdx]
  have hterm : ∀ s : SignChoice A,
      ‖∫ w in Metric.ball (0 : PolyVar A) 1,
          ((polyWeight A w : ℝ) : ℂ) *
            ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w))‖ ≤
        (supNormLevi F₁ * supNormLevi F₂) *
          ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i) := by
    intro s
    let gp : TwoIdx A → RealG 2 := fun i => posify2 (leviTwo M i)
    let ζ : TwoIdx A → ℂ := fun i =>
      if s i then starRingEnd ℂ (betaG (gp i)) / starRingEnd ℂ (alphaG (gp i))
      else betaG (gp i) / alphaG (gp i)
    let cFac : TwoIdx A → ℝ := fun i =>
      4 * ((2 : ℝ) ^ (2 * twoWeight A i))⁻¹ * (2 : ℝ) ^ (twoWeight A i - 2) * (1 - ‖ζ i‖ ^ 2)
    have hζ_lt : ∀ i : TwoIdx A, ‖ζ i‖ < 1 := by
      intro i
      have hg : 0 < matDet (gp i) := matDet_posify2_pos (leviTwo M i)
      have hα_pos : 0 < ‖alphaG (gp i)‖ := by
        have hsq : 0 < ‖alphaG (gp i)‖ ^ 2 := by
          linarith [norm_alphaG_sq_sub_betaG_sq (gp i), sq_nonneg ‖betaG (gp i)‖]
        nlinarith [norm_nonneg (alphaG (gp i))]
      have hζn : ‖ζ i‖ = ‖betaG (gp i)‖ / ‖alphaG (gp i)‖ := by
        cases hsi : s i <;> simp [ζ, hsi]
      rw [hζn, div_lt_one hα_pos]
      have hsq : ‖betaG (gp i)‖ ^ 2 < ‖alphaG (gp i)‖ ^ 2 := by
        linarith [norm_alphaG_sq_sub_betaG_sq (gp i)]
      nlinarith [norm_nonneg (betaG (gp i))]
    have hcFac_nn : ∀ i : TwoIdx A, 0 ≤ cFac i := fun i => by
      have h1 : 0 ≤ 1 - ‖ζ i‖ ^ 2 := by nlinarith [hζ_lt i, norm_nonneg (ζ i)]
      positivity
    have hS : Set.univ.pi (fun _ : TwoIdx A => Metric.ball (0 : ℂ) 1) = Metric.ball (0 : PolyVar A) 1 := by
      ext w
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_ball, dist_zero_right,
        pi_norm_lt_iff zero_lt_one]
    have hpt : ∀ w ∈ Metric.ball (0 : PolyVar A) 1,
        ‖((polyWeight A w : ℝ) : ℂ) *
            ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w))‖ ≤
          (supNormLevi F₁ * supNormLevi F₂) *
            ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹ := by
      intro w hw
      have hwn : ‖w‖ ≤ 1 := by
        have := Metric.ball_subset_closedBall hw
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hmob_cb : (fun i : TwoIdx A => diskMobB (s i) (gp i) (w i)) ∈
          Metric.closedBall (0 : PolyVar A) 1 := by
        rw [mem_closedBall_polyVar_iff]
        intro i
        have hwi : w i ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (mem_ball_polyVar_iff.mp hw i).le
        have := diskMobB_mem_closedBall (s i) (matDet_posify2_pos (leviTwo M i)) hwi
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hF1 : ‖F₁.toFun (fun i => flip2 (leviTwo M i) (s i))
          (fun i => diskMobB (s i) (gp i) (w i))‖ ≤ supNormLevi F₁ :=
        norm_toFun_le_supNormLevi F₁ _ hmob_cb
      have hF2 : ‖F₂.toFun s w‖ ≤ supNormLevi F₂ :=
        norm_toFun_le_supNormLevi F₂ s (Metric.ball_subset_closedBall hw)
      have heps_norm : ∀ i : TwoIdx A, ‖epsSign2 (twoWeight A i) (leviTwo M i)‖ = 1 := by
        intro i; unfold epsSign2; split_ifs <;> simp
      have hpw_nn : 0 ≤ polyWeight A w := (polyWeight_pos hw).le
      simp only [sigmaM, ite_eq_left hwn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpw_nn, RCLike.norm_conj, norm_oneChar, one_mul, norm_prod]
      have hprod_le : polyWeight A w *
          (∏ i : TwoIdx A,
            ‖|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2)‖ *
              ‖epsSign2 (twoWeight A i) (leviTwo M i)‖ *
              ‖((diskDenB (s i) (gp i) (w i)) ^ (twoWeight A i))⁻¹‖) ≤
          ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹ := by
        unfold polyWeight
        rw [← Finset.prod_mul_distrib]
        refine finset_prod_le_prod_nonneg (fun i _ => ?_) (fun i _ => ?_)
        · have hwi : ‖w i‖ < 1 := mem_ball_polyVar_iff.mp hw i
          have h1 : 0 ≤ 1 - ‖w i‖ ^ 2 := by nlinarith [norm_nonneg (w i)]
          positivity
        · rw [heps_norm i, mul_one,
            Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← abs_matDet_posify2 (leviTwo M i)]
          exact single_coord_disk_bound (twoWeight A i) (twoWeight_ge_two hwt i) (s i)
            (matDet_posify2_pos (leviTwo M i)) (w i)
            (by rw [Metric.mem_ball, dist_zero_right]; exact mem_ball_polyVar_iff.mp hw i)
      have hprod_nn : 0 ≤ ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹ :=
        Finset.prod_nonneg fun i _ => mul_nonneg (hcFac_nn i) (by positivity)
      have hF1_nn : 0 ≤ supNormLevi F₁ := supNormLevi_nonneg F₁
      calc polyWeight A w *
            ((∏ i : TwoIdx A,
                ‖|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2)‖ *
                  ‖epsSign2 (twoWeight A i) (leviTwo M i)‖ *
                  ‖((diskDenB (s i) (gp i) (w i)) ^ (twoWeight A i))⁻¹‖) *
              ‖F₁.toFun (fun i => flip2 (leviTwo M i) (s i))
                (fun i => diskMobB (s i) (gp i) (w i))‖ *
              ‖F₂.toFun s w‖)
          = (polyWeight A w *
              (∏ i : TwoIdx A,
                ‖|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2)‖ *
                  ‖epsSign2 (twoWeight A i) (leviTwo M i)‖ *
                  ‖((diskDenB (s i) (gp i) (w i)) ^ (twoWeight A i))⁻¹‖)) *
            (‖F₁.toFun (fun i => flip2 (leviTwo M i) (s i))
                (fun i => diskMobB (s i) (gp i) (w i))‖ *
              ‖F₂.toFun s w‖) := by ring
        _ ≤ (∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹) *
              (supNormLevi F₁ * supNormLevi F₂) := by
            gcongr
        _ = (supNormLevi F₁ * supNormLevi F₂) *
              ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹ := mul_comm _ _
    have hint_lhs : IntegrableOn (fun w : PolyVar A =>
        ((polyWeight A w : ℝ) : ℂ) *
          ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w)))
        (Metric.ball (0 : PolyVar A) 1) volume := by
      have hpw : Continuous (polyWeight A) := by
        unfold polyWeight
        exact continuous_finsetProd _ fun i _ =>
          continuous_const.mul ((continuous_const.sub (((continuous_apply i).norm).pow 2)).pow _)
      have hcont : ContinuousOn (fun w : PolyVar A =>
          ((polyWeight A w : ℝ) : ℂ) *
            ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w)))
          (Metric.closedBall 0 1) :=
        (Complex.continuous_ofReal.comp hpw).continuousOn.mul
          (((sigmaM A M F₁).smooth s).continuousOn.mul
            (Complex.continuous_conj.comp_continuousOn (F₂.smooth s).continuousOn))
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have hint_rhs : IntegrableOn (fun w : PolyVar A =>
        (supNormLevi F₁ * supNormLevi F₂) *
          ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹)
        (Metric.ball (0 : PolyVar A) 1) volume := by
      have hcont : ContinuousOn (fun w : PolyVar A =>
          (supNormLevi F₁ * supNormLevi F₂) *
            ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹)
          (Metric.closedBall 0 1) := by
        refine continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
        refine continuousOn_const.mul (((continuousOn_const.add
          (continuousOn_const.mul (continuous_apply i).continuousOn)).norm.pow 2).inv₀
            fun w hw => pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
        intro h0
        have hwi : ‖w i‖ ≤ 1 := mem_closedBall_polyVar_iff.mp hw i
        have h1 : ‖ζ i * w i‖ < 1 := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) hwi).trans_lt (hζ_lt i)
        have h2 : ‖ζ i * w i‖ = 1 := by
          have := eq_neg_of_add_eq_zero_right h0
          rw [this, norm_neg, norm_one]
        linarith
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have hprod_int : (∫ w in Metric.ball (0 : PolyVar A) 1,
        ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹) =
        ∏ i : TwoIdx A, cFac i * ∫ u in Metric.ball (0 : ℂ) 1, (‖1 + ζ i * u‖ ^ 2)⁻¹ := by
      rw [← hS, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
      rw [integral_fintype_prod_eq_prod (μ := fun _ : TwoIdx A => (volume : Measure ℂ).restrict (Metric.ball 0 1))
        (fun i u => cFac i * (‖1 + ζ i * u‖ ^ 2)⁻¹)]
      refine Finset.prod_congr rfl fun i _ => integral_const_mul _ _
    calc ‖∫ w in Metric.ball (0 : PolyVar A) 1,
            ((polyWeight A w : ℝ) : ℂ) *
              ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w))‖
        ≤ ∫ w in Metric.ball (0 : PolyVar A) 1,
            ‖((polyWeight A w : ℝ) : ℂ) *
              ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in Metric.ball (0 : PolyVar A) 1,
            (supNormLevi F₁ * supNormLevi F₂) *
              ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹ :=
          setIntegral_mono_on hint_lhs.norm hint_rhs Metric.isOpen_ball.measurableSet hpt
      _ = (supNormLevi F₁ * supNormLevi F₂) *
            ∫ w in Metric.ball (0 : PolyVar A) 1,
              ∏ i : TwoIdx A, cFac i * (‖1 + ζ i * w i‖ ^ 2)⁻¹ := integral_const_mul _ _
      _ = (supNormLevi F₁ * supNormLevi F₂) *
            ∏ i : TwoIdx A, cFac i * ∫ u in Metric.ball (0 : ℂ) 1, (‖1 + ζ i * u‖ ^ 2)⁻¹ := by
          rw [hprod_int]
      _ ≤ (supNormLevi F₁ * supNormLevi F₂) *
            ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (supNormLevi_nonneg F₁) (supNormLevi_nonneg F₂))
          refine finset_prod_le_prod_nonneg (fun i _ => ?_) (fun i _ => ?_)
          · exact mul_nonneg (hcFac_nn i) (setIntegral_nonneg Metric.isOpen_ball.measurableSet
              fun _ _ => by positivity)
          · exact single_coord_integral_bound (twoWeight A i) (twoWeight_ge_two hwt i) (s i) (leviTwo M i)
  have hcard : ((Finset.univ : Finset (SignChoice A)).card : ℝ) *
      ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i) =
      constLevi A * ∏ i : TwoIdx A, XiR 2 (leviTwo M i) := by
    have hc : ((Finset.univ : Finset (SignChoice A)).card : ℝ) = ∏ _i : TwoIdx A, (2 : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        Finset.prod_const, Finset.card_univ]
    rw [hc, ← Finset.prod_mul_distrib, constLevi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) =
        (2 : ℝ) ^ (3 - (twoWeight A i : ℤ)) := by
      have h : (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) =
          (2 : ℝ) ^ (3 - (twoWeight A i : ℤ)) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; omega
      simpa using h
    calc (2 : ℝ) * (Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i))
        = Real.pi * ((2 : ℝ) * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ))) * XiR 2 (leviTwo M i) := by ring
      _ = Real.pi * (2 : ℝ) ^ (3 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i) := by rw [h2pow]
  calc ‖∑ s : SignChoice A, ∫ w in Metric.ball (0 : PolyVar A) 1,
          ((polyWeight A w : ℝ) : ℂ) *
            ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w))‖
      ≤ ∑ s : SignChoice A, ‖∫ w in Metric.ball (0 : PolyVar A) 1,
          ((polyWeight A w : ℝ) : ℂ) *
            ((sigmaM A M F₁).toFun s w * starRingEnd ℂ (F₂.toFun s w))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _s : SignChoice A, (supNormLevi F₁ * supNormLevi F₂) *
          ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i) :=
        Finset.sum_le_sum fun s _ => hterm s
    _ = ((Finset.univ : Finset (SignChoice A)).card : ℝ) *
          ((supNormLevi F₁ * supNormLevi F₂) *
            ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (supNormLevi F₁ * supNormLevi F₂) *
          (((Finset.univ : Finset (SignChoice A)).card : ℝ) *
            ∏ i : TwoIdx A, Real.pi * (2 : ℝ) ^ (2 - (twoWeight A i : ℤ)) * XiR 2 (leviTwo M i)) := by
        ring
    _ = (supNormLevi F₁ * supNormLevi F₂) *
          (constLevi A * ∏ i : TwoIdx A, XiR 2 (leviTwo M i)) := by rw [hcard]
    _ = (constLevi A * supNormLevi F₁ * supNormLevi F₂) *
          ∏ i : TwoIdx A, XiR 2 (leviTwo M i) := by ring

structure LeviHilbert (A : List WeilBlock)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) where
  val : SmoothLevi A

namespace LeviHilbert

variable {A : List WeilBlock} {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

instance : Zero (LeviHilbert A hwt) := ⟨⟨0⟩⟩
instance : Add (LeviHilbert A hwt) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg (LeviHilbert A hwt) := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub (LeviHilbert A hwt) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℂ (LeviHilbert A hwt) := ⟨fun c u => ⟨c • u.val⟩⟩

instance : AddCommGroup (LeviHilbert A hwt) where
  add_assoc u v w := by cases u; cases v; cases w; exact congrArg LeviHilbert.mk (add_assoc _ _ _)
  zero_add u := by cases u; exact congrArg LeviHilbert.mk (zero_add _)
  add_zero u := by cases u; exact congrArg LeviHilbert.mk (add_zero _)
  neg_add_cancel u := by cases u; exact congrArg LeviHilbert.mk (neg_add_cancel _)
  add_comm u v := by cases u; cases v; exact congrArg LeviHilbert.mk (add_comm _ _)
  sub_eq_add_neg u v := by cases u; cases v; exact congrArg LeviHilbert.mk (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (LeviHilbert A hwt) where
  one_smul u := by cases u; exact congrArg LeviHilbert.mk (one_smul ℂ _)
  mul_smul c₁ c₂ u := by cases u; exact congrArg LeviHilbert.mk (mul_smul c₁ c₂ _)
  smul_zero c := congrArg LeviHilbert.mk (smul_zero c)
  smul_add c u v := by cases u; cases v; exact congrArg LeviHilbert.mk (smul_add c _ _)
  add_smul c₁ c₂ u := by cases u; exact congrArg LeviHilbert.mk (add_smul c₁ c₂ _)
  zero_smul u := by cases u; exact congrArg LeviHilbert.mk (zero_smul ℂ _)

@[instance_reducible]
def innerCore (A : List WeilBlock) (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    InnerProductSpace.Core ℂ (LeviHilbert A hwt) where
  inner u v := innerM A v.val u.val
  conj_inner_symm u v := innerM_conj_symm u.val v.val
  re_inner_nonneg u := innerM_self_nonneg hwt u.val
  definite u hu := by
    cases u with | mk f =>
    exact congrArg LeviHilbert.mk ((innerM_self_eq_zero_iff hwt f).mp hu)
  add_left u v w := innerM_add_right hwt w.val u.val v.val
  smul_left u v c := innerM_smul_right c v.val u.val

instance : NormedAddCommGroup (LeviHilbert A hwt) :=
  (innerCore A hwt).toNormedAddCommGroup

instance : InnerProductSpace ℂ (LeviHilbert A hwt) :=
  InnerProductSpace.ofCore (innerCore A hwt).toCore

end LeviHilbert

end LeviInnerAndTempered

section InducedSpace

variable {n : ℕ}

abbrev MatG (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem extInd_toMat (A : List WeilBlock) (f : GL (Fin n) ℝ → SmoothLevi A) (s : SignChoice A)
    (g : GL (Fin n) ℝ) (w : PolyVar A) :
    extInd A f s (toMat (g : MatG n), w) = (f g).toFun s w := by
  have h : IsUnit (Matrix.of (toMat (g : MatG n))) := g.isUnit
  have hu : h.unit = g := Units.ext (rfl : ((h.unit : GL (Fin n) ℝ) : MatG n) = g)
  simp only [extInd, h, ↓reduceDIte, hu]

def IsParabolicEquiv {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n)
    (f : GL (Fin n) ℝ → SmoothLevi A) : Prop :=
  ∀ (p : Psub (blockDim A) (sum_blockDim hdim)) (g : GL (Fin n) ℝ),
    f ((p : GL (Fin n) ℝ) * g) =
      (Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) •
        sigmaM A (leviProj (sum_blockDim hdim) p) (f g)

structure IndSmooth (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) where
  toFun : GL (Fin n) ℝ → SmoothLevi A
  smooth : IsSmoothInd A toFun
  equiv : IsParabolicEquiv hdim toFun

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    CoeFun (IndSmooth n A hdim) (fun _ => GL (Fin n) ℝ → SmoothLevi A) :=
  ⟨IndSmooth.toFun⟩

@[ext]
theorem IndSmooth.ext {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {f₁ f₂ : IndSmooth n A hdim} (h : ∀ g, f₁ g = f₂ g) : f₁ = f₂ := by
  cases f₁; cases f₂
  congr
  funext g
  exact h g

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    Zero (IndSmooth n A hdim) where
  zero :=
    { toFun := fun _ => 0
      smooth := fun s => (contDiffOn_const (c := (0 : ℂ))).congr fun p _ => by
        unfold extInd
        split
        · rfl
        · rfl
      equiv := fun p _ => by simp [sigmaM_zero] }

@[simp]
theorem IndSmooth.zero_apply {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (g : GL (Fin n) ℝ) : (0 : IndSmooth n A hdim) g = 0 := rfl

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    Neg (IndSmooth n A hdim) where
  neg f :=
    { toFun := fun g => -(f g)
      smooth := fun s => (f.smooth s).neg.congr fun p _ => by
        unfold extInd
        split_ifs
        · rfl
        · simp only [neg_zero]
      equiv := fun p g => by
        dsimp only
        have h := f.equiv p g
        have hneg : sigmaM A (leviProj (sum_blockDim hdim) p) (-(f g)) =
            -(sigmaM A (leviProj (sum_blockDim hdim) p) (f g)) := by
          simpa using sigmaM_smul A (leviProj (sum_blockDim hdim) p) (-1) (f g)
        rw [h, hneg, smul_neg] }

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    Add (IndSmooth n A hdim) where
  add f₁ f₂ :=
    { toFun := fun g => f₁ g + f₂ g
      smooth := fun s => ((f₁.smooth s).add (f₂.smooth s)).congr fun p _ => by
        unfold extInd; split_ifs <;> simp
      equiv := fun p g => by
        dsimp only
        rw [f₁.equiv p g, f₂.equiv p g, sigmaM_add, smul_add] }

@[simp]
theorem IndSmooth.add_apply {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f₁ f₂ : IndSmooth n A hdim) (g : GL (Fin n) ℝ) : (f₁ + f₂) g = f₁ g + f₂ g := rfl

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    Sub (IndSmooth n A hdim) where
  sub f₁ f₂ := f₁ + -f₂

@[simp]
theorem IndSmooth.sub_apply {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f₁ f₂ : IndSmooth n A hdim) (g : GL (Fin n) ℝ) : (f₁ - f₂) g = f₁ g - f₂ g :=
  sub_eq_add_neg (f₁ g) (f₂ g) |>.symm

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    SMul ℂ (IndSmooth n A hdim) where
  smul c f :=
    { toFun := fun g => c • f g
      smooth := fun s => ((contDiffOn_const (c := c)).mul (f.smooth s)).congr fun p _ => by
        unfold extInd; split_ifs <;> simp
      equiv := fun p g => by
        dsimp only
        rw [f.equiv p g, sigmaM_smul, smul_comm] }

@[simp]
theorem IndSmooth.smul_apply {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (c : ℂ) (f : IndSmooth n A hdim) (g : GL (Fin n) ℝ) : (c • f) g = c • f g := rfl

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    AddCommGroup (IndSmooth n A hdim) where
  add_assoc _ _ _ := by apply IndSmooth.ext; intro g; exact add_assoc _ _ _
  zero_add _ := by apply IndSmooth.ext; intro g; exact zero_add _
  add_zero _ := by apply IndSmooth.ext; intro g; exact add_zero _
  neg_add_cancel _ := by apply IndSmooth.ext; intro g; exact neg_add_cancel _
  add_comm _ _ := by apply IndSmooth.ext; intro g; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n} :
    Module ℂ (IndSmooth n A hdim) where
  one_smul _ := by apply IndSmooth.ext; intro g; exact one_smul ℂ _
  mul_smul _ _ _ := by apply IndSmooth.ext; intro g; exact mul_smul _ _ _
  smul_zero _ := by apply IndSmooth.ext; intro g; exact smul_zero _
  smul_add _ _ _ := by apply IndSmooth.ext; intro g; exact smul_add _ _ _
  add_smul _ _ _ := by apply IndSmooth.ext; intro g; exact add_smul _ _ _
  zero_smul _ := by apply IndSmooth.ext; intro g; exact zero_smul ℂ _

def R_inf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (h : GL (Fin n) ℝ) (f : IndSmooth n A hdim) : IndSmooth n A hdim where
  toFun g := f (g * h)
  smooth s := by
    let φ : MatFun n × PolyVar A → MatFun n × PolyVar A :=
      fun p => (toMat (Matrix.of p.1 * (h : MatG n)), p.2)
    have hφ : ContDiff ℝ ∞ φ :=
      ((contDiff_mulRight (h : MatG n)).comp contDiff_fst).prodMk contDiff_snd
    have hmaps : MapsTo φ
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
      rintro ⟨M, w⟩ ⟨hM, hw⟩
      refine ⟨?_, hw⟩
      show IsUnit (Matrix.of (toMat (Matrix.of M * (h : MatG n))))
      exact (show IsUnit (Matrix.of M) from hM).mul h.isUnit
    refine ((f.smooth s).comp hφ.contDiffOn hmaps).congr fun p hp => ?_
    rcases p with ⟨M, w⟩
    have hM : IsUnit (Matrix.of M) := hp.1
    have hMh : IsUnit (Matrix.of (toMat (Matrix.of M * (h : MatG n)))) := hmaps hp |>.1
    simp only [Function.comp_apply, φ, extInd, hM, hMh, ↓reduceDIte]
    have hu : hMh.unit = hM.unit * h := Units.ext rfl
    rw [hu]
  equiv p g := by
    dsimp only
    rw [mul_assoc]
    exact f.equiv p (g * h)

@[simp]
theorem R_inf_apply {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (h : GL (Fin n) ℝ) (f : IndSmooth n A hdim) (g : GL (Fin n) ℝ) :
    R_inf h f g = f (g * h) := rfl

theorem R_inf_one {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) : R_inf 1 f = f := by
  apply IndSmooth.ext; intro g; simp [R_inf_apply]

theorem R_inf_mul {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (h₁ h₂ : GL (Fin n) ℝ) (f : IndSmooth n A hdim) :
    R_inf (h₁ * h₂) f = R_inf h₁ (R_inf h₂ f) := by
  apply IndSmooth.ext; intro g; simp [R_inf_apply, mul_assoc]

theorem uniqueDiffOn_unitSet_prod_closedBall (n : ℕ) (A : List WeilBlock) :
    UniqueDiffOn ℝ (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
  have h1 : UniqueDiffOn ℝ (Selberg.Automorphic.Arch.unitSet n) :=
    Selberg.Automorphic.Arch.isOpen_unitSet.uniqueDiffOn
  have h2 : UniqueDiffOn ℝ (Metric.closedBall (0 : PolyVar A) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : PolyVar A) 1)
      ⟨0, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
        (Metric.mem_ball_self zero_lt_one)⟩
  exact h1.prod h2

theorem hasDerivAt_ind_curve {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) (X : MatG n) (g : GL (Fin n) ℝ) (s : SignChoice A)
    {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    HasDerivAt (fun t : ℝ => (f (g * expGL (t • X))).toFun s w)
      (fderivWithin ℝ (extInd A f s)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1)
        (toMat (g : MatG n), w) (toMat ((g : MatG n) * X), 0)) 0 := by
  set U := Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1
  have hmem : (toMat (g : MatG n), w) ∈ U := ⟨toMat_mem g, hw⟩
  have hfd : HasFDerivWithinAt (extInd A f s) (fderivWithin ℝ (extInd A f s) U (toMat (g : MatG n), w))
      U (toMat (g : MatG n), w) :=
    ((f.smooth s).differentiableOn (by simp) _ hmem).hasFDerivWithinAt
  let γ : ℝ → MatFun n × PolyVar A :=
    fun t => (toMat ((g : MatG n) * NormedSpace.exp (t • X)), w)
  have hγ_deriv : HasDerivAt γ (toMat ((g : MatG n) * X), 0) 0 :=
    (hasDerivAt_curve g X).prodMk (hasDerivAt_const 0 w)
  have hγ_mem : ∀ t : ℝ, γ t ∈ U := fun t => ⟨toMat_mem (g * expGL (t • X)), hw⟩
  have hγ0 : γ 0 = (toMat (g : MatG n), w) := by
    simp [γ, NormedSpace.exp_zero]
  rw [← hγ0] at hfd
  have hcomp : HasDerivWithinAt (extInd A f s ∘ γ)
      (fderivWithin ℝ (extInd A f s) U (γ 0) (toMat ((g : MatG n) * X), 0)) Set.univ 0 :=
    hfd.comp_hasDerivWithinAt 0 hγ_deriv.hasDerivWithinAt (fun t _ => hγ_mem t)
  rw [hasDerivWithinAt_univ, hγ0] at hcomp
  have hfun : extInd A f s ∘ γ = fun t : ℝ => (f (g * expGL (t • X))).toFun s w := by
    funext t
    exact extInd_toMat A f s (g * expGL (t • X)) w
  rwa [hfun] at hcomp

theorem deriv_ind_eq_fderivWithin {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) (X : MatG n) (g : GL (Fin n) ℝ) (s : SignChoice A)
    {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    deriv (fun t : ℝ => (f (g * expGL (t • X))).toFun s w) 0 =
      fderivWithin ℝ (extInd A f s)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1)
        (toMat (g : MatG n), w) (toMat ((g : MatG n) * X), 0) :=
  (hasDerivAt_ind_curve f X g s hw).deriv

theorem differentiableAt_complex_of_real_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → ℂ} {L : E →L[ℝ] ℂ} {w₀ : E}
    (hfd : HasFDerivAt G L w₀) (hI : ∀ v : E, L (Complex.I • v) = Complex.I * L v) :
    DifferentiableAt ℂ G w₀ := by
  let LC : E →L[ℂ] ℂ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c v => by
        have hc : c = (c.re : ℝ) • (1 : ℂ) + (c.im : ℝ) • Complex.I := by
          apply Complex.ext <;> simp
        have hcv : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
          conv_lhs => rw [hc]
          rw [add_smul, smul_assoc, smul_assoc, one_smul]
        rw [hcv, L.map_add, L.map_smul, L.map_smul, hI v]
        simp only [RingHom.id_apply, smul_eq_mul, Complex.real_smul]
        conv_rhs => rw [hc]
        simp only [Complex.real_smul, mul_one]
        ring
      cont := L.continuous }
  have hC : HasFDerivAt G LC w₀ := by
    rw [hasFDerivAt_iff_isLittleO] at hfd ⊢
    exact hfd
  exact hC.differentiableAt

theorem differentiableOn_fderiv_fst_holo {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set H} {V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {F : H × E → ℂ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    (hholo : ∀ x ∈ U, DifferentiableOn ℂ (fun w => F (x, w)) V)
    {x₀ : H} (hx₀ : x₀ ∈ U) (h₀ : H) :
    DifferentiableOn ℂ (fun w => fderiv ℝ F (x₀, w) (h₀, 0)) V := by
  intro w₀ hw₀
  have hop : IsOpen (U ×ˢ V) := hU.prod hV
  have hmem : (x₀, w₀) ∈ U ×ˢ V := ⟨hx₀, hw₀⟩
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ V) := hF.fderiv_of_isOpen hop (by simp)
  have hDF_at : DifferentiableAt ℝ (fderiv ℝ F) (x₀, w₀) :=
    (hDF.contDiffAt (hop.mem_nhds hmem)).differentiableAt (by simp)
  have hsym : IsSymmSndFDerivAt ℝ F (x₀, w₀) :=
    (hF.contDiffAt (hop.mem_nhds hmem)).isSymmSndFDerivAt (by simp)
  let inr : E →L[ℝ] H × E := ContinuousLinearMap.inr ℝ H E
  let inl : H →L[ℝ] H × E := ContinuousLinearMap.inl ℝ H E
  let evH : ((H × E) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (h₀, (0 : E))
  have hG_fd : HasFDerivAt (fun w : E => fderiv ℝ F (x₀, w) (h₀, 0))
      (evH.comp ((fderiv ℝ (fderiv ℝ F) (x₀, w₀)).comp inr)) w₀ := by
    have h1 : HasFDerivAt (fun w : E => (x₀, w)) inr w₀ :=
      (hasFDerivAt_const x₀ w₀).prodMk (hasFDerivAt_id w₀)
    have h2 : HasFDerivAt (fun w : E => fderiv ℝ F (x₀, w))
        ((fderiv ℝ (fderiv ℝ F) (x₀, w₀)).comp inr) w₀ := hDF_at.hasFDerivAt.comp w₀ h1
    exact evH.hasFDerivAt.comp w₀ h2
  refine (differentiableAt_complex_of_real_linear hG_fd fun v => ?_).differentiableWithinAt
  have hcr : ∀ x ∈ U, fderiv ℝ F (x, w₀) (0, Complex.I • v) =
      Complex.I * fderiv ℝ F (x, w₀) (0, v) := by
    intro x hx
    have hdiffC : DifferentiableAt ℂ (fun w => F (x, w)) w₀ :=
      (hholo x hx).differentiableAt (hV.mem_nhds hw₀)
    have hfdC : HasFDerivAt (fun w => F (x, w))
        ((fderiv ℂ (fun w => F (x, w)) w₀).restrictScalars ℝ) w₀ :=
      hdiffC.hasFDerivAt.restrictScalars ℝ
    have hfdR : HasFDerivAt (fun w => F (x, w))
        ((fderiv ℝ F (x, w₀)).comp inr) w₀ := by
      have hF_at : DifferentiableAt ℝ F (x, w₀) :=
        (hF.contDiffAt (hop.mem_nhds ⟨hx, hw₀⟩)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun w : E => (x, w)) inr w₀ :=
        (hasFDerivAt_const x w₀).prodMk (hasFDerivAt_id w₀)
      exact hF_at.hasFDerivAt.comp w₀ h1
    have heq := hfdR.unique hfdC
    have h1 : fderiv ℝ F (x, w₀) (0, Complex.I • v) =
        fderiv ℂ (fun w => F (x, w)) w₀ (Complex.I • v) := by
      simpa [inr] using congrArg (fun T : E →L[ℝ] ℂ => T (Complex.I • v)) heq
    have h2 : fderiv ℝ F (x, w₀) (0, v) =
        fderiv ℂ (fun w => F (x, w)) w₀ v := by
      simpa [inr] using congrArg (fun T : E →L[ℝ] ℂ => T v) heq
    rw [h1, h2, map_smul, smul_eq_mul]
  let evIv : ((H × E) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((0 : H), Complex.I • v)
  let evV : ((H × E) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((0 : H), v)
  let mulI : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ Complex.I).restrictScalars ℝ
  have hmulI : ∀ z : ℂ, mulI z = Complex.I * z := fun z => by
    change z * Complex.I = Complex.I * z; ring
  have h1 : HasFDerivAt (fun x : H => fderiv ℝ F (x, w₀) (0, Complex.I • v))
      (evIv.comp ((fderiv ℝ (fderiv ℝ F) (x₀, w₀)).comp inl)) x₀ := by
    have ha : HasFDerivAt (fun x : H => (x, w₀)) inl x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const w₀ x₀)
    exact evIv.hasFDerivAt.comp x₀ (hDF_at.hasFDerivAt.comp x₀ ha)
  have h2 : HasFDerivAt (fun x : H => Complex.I * fderiv ℝ F (x, w₀) (0, v))
      (mulI.comp (evV.comp ((fderiv ℝ (fderiv ℝ F) (x₀, w₀)).comp inl))) x₀ := by
    have ha : HasFDerivAt (fun x : H => (x, w₀)) inl x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const w₀ x₀)
    have hb := evV.hasFDerivAt.comp x₀ (hDF_at.hasFDerivAt.comp x₀ ha)
    have hc := mulI.hasFDerivAt.comp x₀ hb
    have hfun : (mulI ∘ evV ∘ fderiv ℝ F ∘ fun x : H => (x, w₀)) =
        fun x : H => Complex.I * fderiv ℝ F (x, w₀) (0, v) :=
      funext fun x => hmulI _
    rwa [hfun] at hc
  have hev : (fun x : H => fderiv ℝ F (x, w₀) (0, Complex.I • v)) =ᶠ[𝓝 x₀]
      (fun x : H => Complex.I * fderiv ℝ F (x, w₀) (0, v)) :=
    Filter.mem_of_superset (hU.mem_nhds hx₀) hcr
  have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
  have hval := congrArg (fun T : H →L[ℝ] ℂ => T h₀) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    hmulI, evH, evIv, evV, inl, inr] at hval ⊢
  rw [hsym (0, Complex.I • v) (h₀, 0), hsym (0, v) (h₀, 0)]
  exact hval

def lieInfVec {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X : MatG n) (f : IndSmooth n A hdim) (g : GL (Fin n) ℝ) : SmoothLevi A where
  toFun s w := if ‖w‖ ≤ 1 then deriv (fun t : ℝ => (f (g * expGL (t • X))).toFun s w) 0 else 0
  holo s := by
    set U := Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1
    have hopen_sub : Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.ball (0 : PolyVar A) 1 ⊆ U :=
      Set.prod_mono Subset.rfl Metric.ball_subset_closedBall
    have hdiff := differentiableOn_fderiv_fst_holo Selberg.Automorphic.Arch.isOpen_unitSet
      Metric.isOpen_ball ((f.smooth s).mono hopen_sub)
      (fun M hM => by
        have hM' : IsUnit (Matrix.of M) := hM
        exact ((f hM'.unit).holo s).congr fun w _ => by simp only [extInd, hM', ↓reduceDIte])
      (toMat_mem g) (toMat ((g : MatG n) * X))
    refine hdiff.congr fun w hw => ?_
    have hwcb : w ∈ Metric.closedBall (0 : PolyVar A) 1 := Metric.ball_subset_closedBall hw
    have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwcb
    rw [ite_eq_left hwn, deriv_ind_eq_fderivWithin f X g s hwcb]
    have hnhds : U ∈ 𝓝 (toMat (g : MatG n), w) :=
      Filter.mem_of_superset
        ((Selberg.Automorphic.Arch.isOpen_unitSet.prod Metric.isOpen_ball).mem_nhds
          ⟨toMat_mem g, hw⟩) hopen_sub
    rw [fderivWithin_of_mem_nhds hnhds]
  smooth s := by
    set U := Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1
    have hDF : ContDiffOn ℝ ∞ (fderivWithin ℝ (extInd A f s) U) U :=
      (f.smooth s).fderivWithin (uniqueDiffOn_unitSet_prod_closedBall n A) (by simp)
    have h1 : ContDiffOn ℝ ∞ (fun w : PolyVar A =>
        fderivWithin ℝ (extInd A f s) U (toMat (g : MatG n), w) (toMat ((g : MatG n) * X), 0))
        (Metric.closedBall (0 : PolyVar A) 1) := by
      have hpair : ContDiffOn ℝ ∞ (fun w : PolyVar A => (toMat (g : MatG n), w))
          (Metric.closedBall (0 : PolyVar A) 1) :=
        contDiffOn_const.prodMk contDiffOn_id
      have hmaps : MapsTo (fun w : PolyVar A => (toMat (g : MatG n), w))
          (Metric.closedBall (0 : PolyVar A) 1) U :=
        fun w hw => ⟨toMat_mem g, hw⟩
      exact (hDF.comp hpair hmaps).clm_apply contDiffOn_const
    refine h1.congr fun w hw => ?_
    have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [ite_eq_left hwn, deriv_ind_eq_fderivWithin f X g s hw]
  zero_out s w hw := ite_eq_right (not_le.mpr hw)

def lieInf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X : MatG n) (f : IndSmooth n A hdim) : IndSmooth n A hdim where
  toFun := lieInfVec X f
  smooth s := by
    set U := Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1
    have hDF : ContDiffOn ℝ ∞ (fderivWithin ℝ (extInd A f s) U) U :=
      (f.smooth s).fderivWithin (uniqueDiffOn_unitSet_prod_closedBall n A) (by simp)
    have hdir : ContDiff ℝ ∞ (fun p : MatFun n × PolyVar A =>
        (toMat (Matrix.of p.1 * X), (0 : PolyVar A))) :=
      ((contDiff_mulRight X).comp contDiff_fst).prodMk contDiff_const
    refine (hDF.clm_apply hdir.contDiffOn).congr fun p hp => ?_
    rcases p with ⟨M, w⟩
    have hM : IsUnit (Matrix.of M) := hp.1
    have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
    simp only [extInd, hM, ↓reduceDIte, lieInfVec, ite_eq_left hwn]
    rw [deriv_ind_eq_fderivWithin f X hM.unit s hp.2]
    rfl
  equiv p g := by
    ext s w hw
    have hwcb : w ∈ Metric.closedBall (0 : PolyVar A) 1 := Metric.ball_subset_closedBall hw
    have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwcb
    set M := leviProj (sum_blockDim hdim) p
    set c : ℂ := (Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) *
      (oneChar A M *
        ∏ i : TwoIdx A,
          ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          epsSign2 (twoWeight A i) (leviTwo M i) *
          ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹)
    set s' : SignChoice A := fun i => flip2 (leviTwo M i) (s i)
    set w' : PolyVar A := fun i => diskMobB (s i) (posify2 (leviTwo M i)) (w i)
    have hw'cb : w' ∈ Metric.closedBall (0 : PolyVar A) 1 := by
      rw [mem_closedBall_polyVar_iff]
      intro i
      have hwi : w i ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hwcb i
      have := diskMobB_mem_closedBall (s i) (matDet_posify2_pos (leviTwo M i)) hwi
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hw'n : ‖(fun i : TwoIdx A => diskMobB (s i) (posify2 (leviTwo M i)) (w i) : PolyVar A)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, w'] using hw'cb
    have hfun : (fun t : ℝ => (f ((p : GL (Fin n) ℝ) * g * expGL (t • X))).toFun s w) =
        fun t : ℝ => c * (f (g * expGL (t • X))).toFun s' w' := by
      funext t
      rw [mul_assoc, f.equiv p (g * expGL (t • X))]
      simp only [SmoothLevi.smul_toFun, sigmaM, ite_eq_left hwn, c, s', w', M]
      ring
    simp only [lieInfVec, SmoothLevi.smul_toFun, sigmaM, ite_eq_left hwn]
    rw [ite_eq_left hw'n, hfun, deriv_const_mul_field']
    simp only [c, s', w', M]
    ring

theorem smooth_eval_ind {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) (s : SignChoice A)
    {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    Smooth (fun g : GL (Fin n) ℝ => (f g).toFun s w) := by
  have hpair : ContDiffOn ℝ ∞ (fun M : MatFun n => (M, w)) (Selberg.Automorphic.Arch.unitSet n) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hmaps : MapsTo (fun M : MatFun n => (M, w)) (Selberg.Automorphic.Arch.unitSet n)
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
    fun M hM => ⟨hM, hw⟩
  refine ((f.smooth s).comp hpair hmaps).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [Function.comp_apply, Selberg.Automorphic.Arch.ext, extInd, hM', ↓reduceDIte]

theorem lieInf_toFun_eq_R {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X : MatG n) (f : IndSmooth n A hdim) (g : GL (Fin n) ℝ) (s : SignChoice A)
    {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    (lieInf X f g).toFun s w = R X (fun g' => (f g').toFun s w) g := by
  have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  simp only [lieInf, lieInfVec, ite_eq_left hwn, R]

theorem lieInf_add_fun {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X : MatG n) (f₁ f₂ : IndSmooth n A hdim) :
    lieInf X (f₁ + f₂) = lieInf X f₁ + lieInf X f₂ := by
  ext g s w hw
  have hwcb := Metric.ball_subset_closedBall hw
  rw [IndSmooth.add_apply, SmoothLevi.add_toFun, lieInf_toFun_eq_R X (f₁ + f₂) g s hwcb,
    lieInf_toFun_eq_R X f₁ g s hwcb, lieInf_toFun_eq_R X f₂ g s hwcb]
  exact congrFun (R_add_fun (smooth_eval_ind f₁ s hwcb) (smooth_eval_ind f₂ s hwcb) X) g

theorem lieInf_smul_fun {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X : MatG n) (c : ℂ) (f : IndSmooth n A hdim) :
    lieInf X (c • f) = c • lieInf X f := by
  ext g s w hw
  have hwcb := Metric.ball_subset_closedBall hw
  rw [IndSmooth.smul_apply, SmoothLevi.smul_toFun, lieInf_toFun_eq_R X (c • f) g s hwcb,
    lieInf_toFun_eq_R X f g s hwcb]
  exact congrFun (R_smul_fun c (fun g' => (f g').toFun s w) X) g

theorem lieInf_add_mat {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X Y : MatG n) (f : IndSmooth n A hdim) :
    lieInf (X + Y) f = lieInf X f + lieInf Y f := by
  ext g s w hw
  have hwcb := Metric.ball_subset_closedBall hw
  rw [IndSmooth.add_apply, SmoothLevi.add_toFun, lieInf_toFun_eq_R (X + Y) f g s hwcb,
    lieInf_toFun_eq_R X f g s hwcb, lieInf_toFun_eq_R Y f g s hwcb]
  exact congrFun (R_add (smooth_eval_ind f s hwcb) X Y) g

theorem lieInf_comm {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X Y : MatG n) (f : IndSmooth n A hdim) :
    lieInf X (lieInf Y f) - lieInf Y (lieInf X f) = lieInf (X * Y - Y * X) f := by
  ext g s w hw
  have hwcb := Metric.ball_subset_closedBall hw
  rw [IndSmooth.sub_apply, SmoothLevi.sub_toFun,
    lieInf_toFun_eq_R X (lieInf Y f) g s hwcb,
    lieInf_toFun_eq_R Y (lieInf X f) g s hwcb,
    lieInf_toFun_eq_R (X * Y - Y * X) f g s hwcb]
  have hY : (fun g' => (lieInf Y f g').toFun s w) = R Y (fun g' => (f g').toFun s w) :=
    funext fun g' => lieInf_toFun_eq_R Y f g' s hwcb
  have hX : (fun g' => (lieInf X f g').toFun s w) = R X (fun g' => (f g').toFun s w) :=
    funext fun g' => lieInf_toFun_eq_R X f g' s hwcb
  rw [hY, hX]
  exact R_comm (smooth_eval_ind f s hwcb) X Y g

theorem exists_supNormLevi_bound_Ksub {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Ksub n, supNormLevi (f k) ≤ B := by
  have hbound_s : ∀ s : SignChoice A, ∃ B : ℝ, 0 ≤ B ∧
      ∀ k : Ksub n, ∀ w ∈ Metric.closedBall (0 : PolyVar A) 1, ‖(f k).toFun s w‖ ≤ B := by
    intro s
    let φ : Ksub n × PolyVar A → MatFun n × PolyVar A :=
      fun p => (toMat ((p.1 : GL (Fin n) ℝ) : MatG n), p.2)
    have hφ_cont : Continuous φ :=
      ((continuous_pi fun i => continuous_pi fun j =>
        (continuous_entry i j).comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo φ (Set.univ ×ˢ Metric.closedBall (0 : PolyVar A) 1)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      fun p hp => ⟨toMat_mem p.1.1, hp.2⟩
    have hc : ContinuousOn (fun p : Ksub n × PolyVar A => ‖extInd A f s (φ p)‖)
        (Set.univ ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      ((f.smooth s).continuousOn.comp hφ_cont.continuousOn hmaps).norm
    have hcomp : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : PolyVar A) 1 : Set (Ksub n × PolyVar A)) :=
      isCompact_univ.prod (isCompact_closedBall 0 1)
    obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hc).bddAbove
    refine ⟨max B 0, le_max_right _ _, fun k w hw => ?_⟩
    have hle : ‖extInd A f s (φ (k, w))‖ ≤ B :=
      hB ⟨(k, w), ⟨Set.mem_univ k, hw⟩, rfl⟩
    rw [extInd_toMat] at hle
    exact hle.trans (le_max_left B 0)
  choose Bs hBs0 hBs using hbound_s
  refine ⟨∑ s : SignChoice A, Bs s, Finset.sum_nonneg fun s _ => hBs0 s, fun k => ?_⟩
  refine supNormLevi_le (f k) fun s w hw => ?_
  exact (hBs s k w hw).trans (Finset.single_le_sum (fun t _ => hBs0 t) (Finset.mem_univ s))

theorem continuous_innerM_ind {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f₁ f₂ : IndSmooth n A hdim) :
    Continuous fun g : GL (Fin n) ℝ => innerM A (f₁ g) (f₂ g) := by
  have heq : (fun g : GL (Fin n) ℝ => innerM A (f₁ g) (f₂ g)) =
      fun g => ∑ s : SignChoice A, ∫ w in Metric.ball (0 : PolyVar A) 1,
        ((polyWeight A w : ℝ) : ℂ) * ((f₁ g).toFun s w * starRingEnd ℂ ((f₂ g).toFun s w)) :=
    funext fun g => innerM_eq_polydisk_sum hwt (f₁ g) (f₂ g)
  rw [heq]
  refine continuous_finsetSum _ fun s _ => ?_
  rw [continuous_iff_continuousAt]
  intro g₀
  have hpw_cont : Continuous (polyWeight A) := by
    unfold polyWeight
    exact continuous_finsetProd _ fun i _ =>
      continuous_const.mul ((continuous_const.sub (((continuous_apply i).norm).pow 2)).pow _)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Selberg.Automorphic.Arch.isOpen_unitSet
    (toMat (g₀ : MatG n)) (toMat_mem g₀)
  set r2 : ℝ := r / 2
  have hr2_pos : 0 < r2 := half_pos hr_pos
  have hcb_sub : Metric.closedBall (toMat (g₀ : MatG n)) r2 ⊆ Selberg.Automorphic.Arch.unitSet n :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let F : MatFun n × PolyVar A → ℂ := fun p =>
    ((polyWeight A p.2 : ℝ) : ℂ) * (extInd A f₁ s p * starRingEnd ℂ (extInd A f₂ s p))
  have hF_cont : ContinuousOn F
      (Metric.closedBall (toMat (g₀ : MatG n)) r2 ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
    have hsub := Set.prod_mono hcb_sub (Set.Subset.refl (Metric.closedBall (0 : PolyVar A) 1))
    exact ((Complex.continuous_ofReal.comp hpw_cont).comp continuous_snd).continuousOn.mul
      (((f₁.smooth s).continuousOn.mono hsub).mul
        (Complex.continuous_conj.comp_continuousOn ((f₂.smooth s).continuousOn.mono hsub)))
  have hK : IsCompact (Metric.closedBall (toMat (g₀ : MatG n)) r2 ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hF_cont.norm).bddAbove
  have htoMat_cont : Continuous fun g : GL (Fin n) ℝ => toMat (g : MatG n) :=
    continuous_pi fun i => continuous_pi fun j => continuous_entry i j
  let V : Set (GL (Fin n) ℝ) := (fun g => toMat (g : MatG n)) ⁻¹' Metric.ball (toMat (g₀ : MatG n)) r2
  have hV_nhds : V ∈ 𝓝 g₀ :=
    (Metric.isOpen_ball.preimage htoMat_cont).mem_nhds (Metric.mem_ball_self hr2_pos)
  refine continuousAt_of_dominated (bound := fun _ : PolyVar A => max C 0) ?_ ?_ ?_ ?_
  · refine Filter.mem_of_superset hV_nhds fun g _ => ?_
    have hc : ContinuousOn (fun w : PolyVar A =>
        ((polyWeight A w : ℝ) : ℂ) * ((f₁ g).toFun s w * starRingEnd ℂ ((f₂ g).toFun s w)))
        (Metric.ball 0 1) :=
      (Complex.continuous_ofReal.comp hpw_cont).continuousOn.mul
        (((f₁ g).smooth s).continuousOn.mono Metric.ball_subset_closedBall |>.mul
          (Complex.continuous_conj.comp_continuousOn
            (((f₂ g).smooth s).continuousOn.mono Metric.ball_subset_closedBall)))
    exact hc.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  · refine Filter.mem_of_superset hV_nhds fun g hg => ?_
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Eventually.of_forall fun w hw => ?_)
    have hmem : (toMat (g : MatG n), w) ∈
        Metric.closedBall (toMat (g₀ : MatG n)) r2 ×ˢ Metric.closedBall (0 : PolyVar A) 1 :=
      ⟨Metric.ball_subset_closedBall hg, Metric.ball_subset_closedBall hw⟩
    have hle : ‖F (toMat (g : MatG n), w)‖ ≤ C := hC ⟨_, hmem, rfl⟩
    simp only [F, extInd_toMat] at hle
    exact hle.trans (le_max_left C 0)
  · exact integrableOn_const (hs := measure_ball_lt_top.ne)
  · refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Eventually.of_forall fun w hw => ?_)
    have hnhds : Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1 ∈
        𝓝 (toMat (g₀ : MatG n), w) :=
      Filter.mem_of_superset
        ((Selberg.Automorphic.Arch.isOpen_unitSet.prod Metric.isOpen_ball).mem_nhds
          ⟨toMat_mem g₀, hw⟩)
        (Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall)
    have h1 := (f₁.smooth s).continuousOn.continuousAt hnhds
    have h2 := (f₂.smooth s).continuousOn.continuousAt hnhds
    have hpair : ContinuousAt (fun g : GL (Fin n) ℝ => (toMat (g : MatG n), w)) g₀ :=
      (htoMat_cont.prodMk continuous_const).continuousAt
    have hc1 : ContinuousAt (fun g : GL (Fin n) ℝ => (f₁ g).toFun s w) g₀ :=
      (ContinuousAt.comp (f := fun g : GL (Fin n) ℝ => (toMat (g : MatG n), w)) h1 hpair).congr
        (Eventually.of_forall fun g => extInd_toMat A f₁ s g w)
    have hc2 : ContinuousAt (fun g : GL (Fin n) ℝ => (f₂ g).toFun s w) g₀ :=
      (ContinuousAt.comp (f := fun g : GL (Fin n) ℝ => (toMat (g : MatG n), w)) h2 hpair).congr
        (Eventually.of_forall fun g => extInd_toMat A f₂ s g w)
    exact continuousAt_const.mul (hc1.mul (Complex.continuous_conj.continuousAt.comp hc2))

theorem modCharP_one {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    modCharP hd 1 = 1 := by
  unfold modCharP
  refine Finset.prod_eq_one fun r _ => ?_
  rw [map_one]
  change |((1 : GL (Fin (d r)) ℝ) : Selberg.Automorphic.Measure.Mat (d r)).det| ^ blockExp d n r = 1
  simp

theorem abs_det_Ksub_general {k : ℕ} {u : GL (Fin k) ℝ} (hu : u ∈ Ksub k) :
    |(u : Selberg.Automorphic.Measure.Mat k).det| = 1 := by
  have h := congrArg Matrix.det (show (u : Selberg.Automorphic.Measure.Mat k)ᵀ *
    (u : Selberg.Automorphic.Measure.Mat k) = 1 from hu)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hsq : |(u : Selberg.Automorphic.Measure.Mat k).det| ^ 2 = 1 := by
    rw [sq_abs, sq]; exact h
  nlinarith [abs_nonneg (u : Selberg.Automorphic.Measure.Mat k).det]

theorem modCharP_eq_one_of_mem_Ksub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {q : Psub d hd} (hqK : (q : GL (Fin n) ℝ) ∈ Ksub n) :
    modCharP hd q = 1 := by
  have hqinv : (q.1⁻¹ : GL (Fin n) ℝ) ∈ Psub d hd := (Psub d hd).inv_mem q.2
  have hqT : ((q.1 : GL (Fin n) ℝ) : MatG n)ᵀ = ((q.1⁻¹ : GL (Fin n) ℝ) : MatG n) := by
    rw [Matrix.coe_units_inv]
    exact (Matrix.inv_eq_left_inv hqK).symm
  have hblk_diag : ∀ a b : Fin n, blockIdx hd a ≠ blockIdx hd b →
      ((q.1 : GL (Fin n) ℝ) : MatG n) a b = 0 := by
    intro a b hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hqinv hlt
      rw [← hqT] at h1
      exact h1
    · exact q.2 hgt
  have hleviK : ∀ r : Fin m, leviProj hd q r ∈ Ksub (d r) := by
    intro r
    change (leviBlock hd (q.1 : MatG n) r)ᵀ * leviBlock hd (q.1 : MatG n) r = 1
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hqK_ent := congrFun (congrFun hqK (blockEquiv d hd ⟨r, i⟩)) (blockEquiv d hd ⟨r, j⟩)
    rw [Matrix.mul_apply, ← (blockEquiv d hd).sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single r] at hqK_ent
    · convert hqK_ent using 1
      · refine Finset.sum_congr rfl fun k _ => rfl
      · rw [Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : blockEquiv d hd ⟨r, i⟩ ≠ blockEquiv d hd ⟨r, j⟩ := fun h =>
            hij (by simpa using (blockEquiv d hd).injective h)
          simp [hij, hne]
    · intro q' _ hne
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.transpose_apply, hblk_diag (blockEquiv d hd ⟨q', k⟩) (blockEquiv d hd ⟨r, i⟩)
        (by simpa [blockIdx_apply] using hne), zero_mul]
    · simp
  unfold modCharP
  refine Finset.prod_eq_one fun r _ => ?_
  rw [abs_det_Ksub_general (hleviK r), Real.one_rpow]

theorem modCharP_tri_embKM_mul {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (u : KM d) (x : GL (Fin n) ℝ) :
    modCharP hd ⟨tri ((embKM hd u : GL (Fin n) ℝ) * x), Bsub_le_Psub hd (tri_mem _)⟩ =
      modCharP hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ := by
  let uP : Psub d hd := ⟨(embKM hd u : GL (Fin n) ℝ), blockDiagGL_mem_Psub hd _⟩
  let txP : Psub d hd := ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩
  let tuxP : Psub d hd := ⟨tri ((embKM hd u : GL (Fin n) ℝ) * x), Bsub_le_Psub hd (tri_mem _)⟩
  let q : Psub d hd := tuxP⁻¹ * (uP * txP)
  have hqK : (q : GL (Fin n) ℝ) ∈ Ksub n := by
    have heq : (q : GL (Fin n) ℝ) = ort ((embKM hd u : GL (Fin n) ℝ) * x) * (ort x)⁻¹ := by
      change (tri ((embKM hd u : GL (Fin n) ℝ) * x))⁻¹ * ((embKM hd u : GL (Fin n) ℝ) * tri x) = _
      generalize hy_def : (embKM hd u : GL (Fin n) ℝ) * x = y
      have hs1 : y = tri y * ort y := split_real y
      have hs2 : x = tri x * ort x := split_real x
      have hy : (embKM hd u : GL (Fin n) ℝ) * tri x = tri y * (ort y * (ort x)⁻¹) := by
        calc (embKM hd u : GL (Fin n) ℝ) * tri x
            = (embKM hd u : GL (Fin n) ℝ) * (tri x * ort x) * (ort x)⁻¹ := by group
          _ = y * (ort x)⁻¹ := by rw [← hs2, hy_def]
          _ = (tri y * ort y) * (ort x)⁻¹ := by rw [← hs1]
          _ = tri y * (ort y * (ort x)⁻¹) := by group
      rw [hy]
      group
    rw [heq]
    exact (Ksub n).mul_mem (ort_mem _) ((Ksub n).inv_mem (ort_mem x))
  have hq1 : modCharP hd q = 1 := modCharP_eq_one_of_mem_Ksub hd hqK
  have hu1 : modCharP hd uP = 1 := modCharP_eq_one_of_mem_Ksub hd (embKM hd u).2
  have hmul : modCharP hd tuxP * modCharP hd q = modCharP hd uP * modCharP hd txP := by
    rw [← modCharP_mul, ← modCharP_mul]
    congr 1
    simp only [q]
    group
  rw [hq1, hu1, mul_one, one_mul] at hmul
  exact hmul

theorem continuous_modCharP_tri {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    Continuous fun x : GL (Fin n) ℝ =>
      modCharP hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ := by
  unfold modCharP
  refine continuous_finsetProd _ fun r _ => ?_
  have hdet_cont : Continuous fun x : GL (Fin n) ℝ =>
      |((leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r : GL (Fin (d r)) ℝ) :
        Selberg.Automorphic.Measure.Mat (d r)).det| := by
    refine Continuous.abs (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_))
    exact (continuous_entry (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, j⟩)).comp continuous_tri
  exact hdet_cont.rpow continuous_const fun x =>
    Or.inl (abs_ne_zero.mpr (Matrix.isUnits_det_units _).ne_zero)

theorem integral_parabolic_iwasawa_inv {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    {F : GL (Fin n) ℝ → ℂ} (hFc : Continuous F)
    (hFp : ∀ (p : Psub d hd) (x : GL (Fin n) ℝ),
      F ((p : GL (Fin n) ℝ) * x) = (modCharP hd p : ℂ) * F x)
    (g : GL (Fin n) ℝ) :
    ∫ k : Ksub n, F ((k : GL (Fin n) ℝ) * g) ∂haarK n = ∫ k : Ksub n, F k ∂haarK n := by
  let Φ : GL (Fin n) ℝ → ℂ := fun x =>
    ((modCharR n (tri x) / modCharP hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ : ℝ) : ℂ) * F x
  have hΦc : Continuous Φ :=
    (Complex.continuous_ofReal.comp (continuous_modCharR_tri.div (continuous_modCharP_tri hd)
      fun x => (modCharP_pos hd _).ne')).mul hFc
  have hΦb : ∀ b ∈ Bsub n, ∀ x : GL (Fin n) ℝ, Φ (b * x) = (modCharR n b : ℂ) * Φ x := by
    intro b hb x
    set bP : Psub d hd := ⟨b, Bsub_le_Psub hd hb⟩
    set txP : Psub d hd := ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩
    have htri : (⟨tri (b * x), Bsub_le_Psub hd (tri_mem (b * x))⟩ : Psub d hd) = bP * txP :=
      Subtype.ext (tri_mul_B hb x)
    simp only [Φ]
    rw [htri, modCharP_mul, tri_mul_B hb x, modCharR_mul hb (tri_mem x), hFp bP x]
    have hpb : modCharP hd bP ≠ 0 := (modCharP_pos hd bP).ne'
    have hreal : modCharR n b * modCharR n (tri x) / (modCharP hd bP * modCharP hd txP) *
        modCharP hd bP =
        modCharR n b * (modCharR n (tri x) / modCharP hd txP) := by
      field_simp [hpb]
    calc ((modCharR n b * modCharR n (tri x) / (modCharP hd bP * modCharP hd txP) : ℝ) : ℂ) *
          ((modCharP hd bP : ℂ) * F x)
        = (((modCharR n b * modCharR n (tri x) / (modCharP hd bP * modCharP hd txP)) *
            modCharP hd bP : ℝ) : ℂ) * F x := by push_cast; ring
      _ = ((modCharR n b * (modCharR n (tri x) / modCharP hd txP) : ℝ) : ℂ) * F x := by
          rw [hreal]
      _ = (modCharR n b : ℂ) *
            (((modCharR n (tri x) / modCharP hd txP : ℝ) : ℂ) * F x) := by push_cast; ring
  have havg : ∀ x : GL (Fin n) ℝ,
      ∫ u : KM d, Φ ((embKM hd u : GL (Fin n) ℝ) * x) ∂haarKM d = F x := by
    intro x
    have hmod_eq : ∀ u : KM d,
        modCharR n (tri ((embKM hd u : GL (Fin n) ℝ) * x)) /
          modCharP hd ⟨tri ((embKM hd u : GL (Fin n) ℝ) * x), Bsub_le_Psub hd (tri_mem _)⟩ =
        ∏ r : Fin m, modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) *
          leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r)) := by
      intro u
      rw [modCharP_tri_embKM_mul hd u x, ← modCharR_tri_embKM_mul hd u x]
      exact mul_div_cancel_left₀ _ (modCharP_pos hd _).ne'
    have hFu : ∀ u : KM d, F ((embKM hd u : GL (Fin n) ℝ) * x) = F x := by
      intro u
      let uP : Psub d hd := ⟨(embKM hd u : GL (Fin n) ℝ), blockDiagGL_mem_Psub hd _⟩
      have h := hFp uP x
      rw [modCharP_eq_one_of_mem_Ksub hd (embKM hd u).2, Complex.ofReal_one, one_mul] at h
      exact h
    have hrew : (fun u : KM d => Φ ((embKM hd u : GL (Fin n) ℝ) * x)) =
        fun u : KM d =>
          ((∏ r : Fin m, modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) *
            leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r)) : ℝ) : ℂ) * F x := by
      funext u
      simp only [Φ, hmod_eq u, hFu u]
    rw [hrew, integral_mul_const]
    have hreal_int : ∫ u : KM d,
        (∏ r : Fin m, modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) *
          leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r))) ∂haarKM d = 1 := by
      unfold haarKM
      rw [integral_fintype_prod_eq_prod (μ := fun r => haarK (d r))
        (fun r (ur : Ksub (d r)) => modCharR (d r) (tri ((ur : GL (Fin (d r)) ℝ) *
          leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r)))]
      refine Finset.prod_eq_one fun r _ => ?_
      have hinv := integral_iwasawa_inv_real (n := d r) continuous_modCharR_tri
        (fun b hb y => by rw [tri_mul_B hb, modCharR_mul hb (tri_mem y)])
        (leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r)
      rw [hinv]
      have h1 : (fun ur : Ksub (d r) => modCharR (d r) (tri ur)) = fun _ => (1 : ℝ) := by
        funext ur; rw [tri_K ur.2, modCharR_one]
      rw [h1]
      simp
    have hhint : Integrable (fun u : KM d =>
        ∏ r : Fin m, modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) *
          leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r))) (haarKM d) := by
      have hc : Continuous fun u : KM d =>
          ∏ r : Fin m, modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) *
            leviProj hd ⟨tri x, Bsub_le_Psub hd (tri_mem x)⟩ r)) :=
        continuous_finsetProd _ fun r _ =>
          continuous_modCharR_tri.comp ((continuous_subtype_val.comp (continuous_apply r)).mul continuous_const)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc_int := Complex.ofRealCLM.integral_comp_comm hhint
    simp only [Complex.ofRealCLM_apply] at hc_int
    rw [hc_int, hreal_int, Complex.ofReal_one, one_mul]
  have hΦ_K : ∀ k : Ksub n, Φ k = F k := by
    intro k
    simp only [Φ, tri_K k.2, modCharR_one]
    have h1 : (⟨(1 : GL (Fin n) ℝ), Bsub_le_Psub hd (Bsub n).one_mem⟩ : Psub d hd) = 1 := rfl
    rw [h1, modCharP_one, div_one, Complex.ofReal_one, one_mul]
  have hcont_prod : Continuous (Function.uncurry fun (k : Ksub n) (u : KM d) =>
      Φ ((embKM hd u : GL (Fin n) ℝ) * ((k : GL (Fin n) ℝ) * g))) :=
    hΦc.comp ((continuous_subtype_val.comp ((continuous_embKM hd).comp continuous_snd)).mul
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  have hint_prod : Integrable (Function.uncurry fun (k : Ksub n) (u : KM d) =>
      Φ ((embKM hd u : GL (Fin n) ℝ) * ((k : GL (Fin n) ℝ) * g))) ((haarK n).prod (haarKM d)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ k : Ksub n, F ((k : GL (Fin n) ℝ) * g) ∂haarK n
      = ∫ k : Ksub n, (∫ u : KM d, Φ ((embKM hd u : GL (Fin n) ℝ) * ((k : GL (Fin n) ℝ) * g))
          ∂haarKM d) ∂haarK n := by
        refine integral_congr_ae (Eventually.of_forall fun k => (havg _).symm)
    _ = ∫ u : KM d, (∫ k : Ksub n, Φ ((embKM hd u : GL (Fin n) ℝ) * ((k : GL (Fin n) ℝ) * g))
          ∂haarK n) ∂haarKM d := integral_integral_swap hint_prod
    _ = ∫ _u : KM d, (∫ k : Ksub n, Φ ((k : GL (Fin n) ℝ) * g) ∂haarK n) ∂haarKM d := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have heq : (fun k : Ksub n => Φ ((embKM hd u : GL (Fin n) ℝ) * ((k : GL (Fin n) ℝ) * g))) =
            fun k : Ksub n => (fun j : Ksub n => Φ ((j : GL (Fin n) ℝ) * g)) (embKM hd u * k) := by
          funext k; simp only [Subgroup.coe_mul, mul_assoc]
        dsimp only
        rw [heq]
        exact integral_mul_left_eq_self (fun j : Ksub n => Φ ((j : GL (Fin n) ℝ) * g)) (embKM hd u)
    _ = ∫ k : Ksub n, Φ ((k : GL (Fin n) ℝ) * g) ∂haarK n := by simp
    _ = ∫ k : Ksub n, Φ k ∂haarK n := integral_iwasawa_inv hΦc hΦb g
    _ = ∫ k : Ksub n, F k ∂haarK n := integral_congr_ae (Eventually.of_forall hΦ_K)

def innerInf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f₁ f₂ : IndSmooth n A hdim) : ℂ :=
  ∫ k : Ksub n, innerM A (f₁ k) (f₂ k) ∂haarK n

theorem innerInf_add_left {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f₁ f₂ f₃ : IndSmooth n A hdim) :
    innerInf (f₁ + f₂) f₃ = innerInf f₁ f₃ + innerInf f₂ f₃ := by
  unfold innerInf
  have h1 : Integrable (fun k : Ksub n => innerM A (f₁ k) (f₃ k)) (haarK n) :=
    ((continuous_innerM_ind hwt f₁ f₃).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun k : Ksub n => innerM A (f₂ k) (f₃ k)) (haarK n) :=
    ((continuous_innerM_ind hwt f₂ f₃).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun k => innerM_add_left hwt (f₁ k) (f₂ k) (f₃ k))

theorem innerInf_add_right {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f₁ f₂ f₃ : IndSmooth n A hdim) :
    innerInf f₁ (f₂ + f₃) = innerInf f₁ f₂ + innerInf f₁ f₃ := by
  unfold innerInf
  have h1 : Integrable (fun k : Ksub n => innerM A (f₁ k) (f₂ k)) (haarK n) :=
    ((continuous_innerM_ind hwt f₁ f₂).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun k : Ksub n => innerM A (f₁ k) (f₃ k)) (haarK n) :=
    ((continuous_innerM_ind hwt f₁ f₃).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun k => innerM_add_right hwt (f₁ k) (f₂ k) (f₃ k))

theorem innerInf_smul_left {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (c : ℂ) (f₁ f₂ : IndSmooth n A hdim) :
    innerInf (c • f₁) f₂ = c * innerInf f₁ f₂ := by
  unfold innerInf
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun k => innerM_smul_left c (f₁ k) (f₂ k))

theorem innerInf_smul_right {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (c : ℂ) (f₁ f₂ : IndSmooth n A hdim) :
    innerInf f₁ (c • f₂) = starRingEnd ℂ c * innerInf f₁ f₂ := by
  unfold innerInf
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun k => innerM_smul_right c (f₁ k) (f₂ k))

theorem innerInf_zero_left {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) : innerInf 0 f = 0 := by
  unfold innerInf
  simp [innerM_zero_left]

theorem innerInf_conj_symm {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f₁ f₂ : IndSmooth n A hdim) :
    starRingEnd ℂ (innerInf f₁ f₂) = innerInf f₂ f₁ := by
  unfold innerInf
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun k => innerM_conj_symm (f₁ k) (f₂ k))

theorem innerInf_self_nonneg {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (f : IndSmooth n A hdim) :
    0 ≤ (innerInf f f).re := by
  have hint : Integrable (fun k : Ksub n => innerM A (f k) (f k)) (haarK n) :=
    ((continuous_innerM_ind hwt f f).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change 0 ≤ RCLike.re (∫ k : Ksub n, innerM A (f k) (f k) ∂haarK n)
  rw [← integral_re hint]
  exact integral_nonneg fun k => innerM_self_nonneg hwt (f k)

theorem innerInf_self_eq_zero_iff {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (f : IndSmooth n A hdim) :
    innerInf f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hint : Integrable (fun k : Ksub n => innerM A (f k) (f k)) (haarK n) :=
      ((continuous_innerM_ind hwt f f).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_cont : Continuous fun k : Ksub n => (innerM A (f k) (f k)).re :=
      Complex.continuous_re.comp ((continuous_innerM_ind hwt f f).comp continuous_subtype_val)
    have hre_int : Integrable (fun k : Ksub n => (innerM A (f k) (f k)).re) (haarK n) :=
      hre_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre0 : ∫ k : Ksub n, (innerM A (f k) (f k)).re ∂haarK n = 0 := by
      have := congrArg Complex.re h0
      change RCLike.re (∫ k : Ksub n, innerM A (f k) (f k) ∂haarK n) = 0 at this
      rwa [← integral_re hint] at this
    have hae : (fun k : Ksub n => (innerM A (f k) (f k)).re) =ᵐ[haarK n] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun k : Ksub n => innerM_self_nonneg hwt (f k)) hre_int).mp hre0
    have hk_zero : ∀ k : Ksub n, f k = 0 := by
      intro k
      have hre_k : (innerM A (f k) (f k)).re = 0 := by
        by_contra hne
        have hpos : 0 < (innerM A (f k) (f k)).re :=
          lt_of_le_of_ne (innerM_self_nonneg hwt (f k)) (Ne.symm hne)
        let U : Set (Ksub n) := {j | 0 < (innerM A (f j) (f j)).re}
        have hUo : IsOpen U := isOpen_lt continuous_const hre_cont
        have hUp : 0 < haarK n U := hUo.measure_pos (haarK n) ⟨k, hpos⟩
        have hU0 : haarK n U = 0 := by
          have hsub : U ⊆ {j : Ksub n | (innerM A (f j) (f j)).re ≠ 0} := fun j hj => hj.ne'
          have hae' : haarK n {j : Ksub n | (innerM A (f j) (f j)).re ≠ 0} = 0 := by
            simpa [Filter.EventuallyEq, ae_iff] using hae
          exact measure_mono_null hsub hae'
        exact hUp.ne' hU0
      have hinner0 : innerM A (f k) (f k) = 0 := by
        rw [innerM_self_eq_ofReal hwt (f k)]
        rw [innerM_self_re hwt (f k)] at hre_k
        simp [hre_k]
      exact (innerM_self_eq_zero_iff hwt (f k)).mp hinner0
    ext g
    rw [IndSmooth.zero_apply]
    conv_lhs => rw [split_real g]
    let bP : Psub (blockDim A) (sum_blockDim hdim) :=
      ⟨tri g, Bsub_le_Psub (sum_blockDim hdim) (tri_mem g)⟩
    have := f.equiv bP (ort g)
    change f ((bP : GL (Fin n) ℝ) * ort g) = _ at this
    rw [this, hk_zero ⟨ort g, ort_mem g⟩, sigmaM_zero, smul_zero]
  · rintro rfl
    exact innerInf_zero_left 0

theorem innerInf_R_inf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (g : GL (Fin n) ℝ) (f₁ f₂ : IndSmooth n A hdim) :
    innerInf (R_inf g f₁) (R_inf g f₂) = innerInf f₁ f₂ := by
  refine integral_parabolic_iwasawa_inv (blockDim A) (sum_blockDim hdim)
    (continuous_innerM_ind hwt f₁ f₂) (fun p x => ?_) g
  rw [f₁.equiv p x, f₂.equiv p x, innerM_smul_left, innerM_smul_right,
    innerM_sigmaM hwt, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (modCharP_pos (sum_blockDim hdim) p).le]

def J_inf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) : IndSmooth n A hdim where
  toFun g := JM A (f g)
  smooth s := by
    let φ : MatFun n × PolyVar A → MatFun n × PolyVar A :=
      fun p => (p.1, fun i => starRingEnd ℂ (p.2 i))
    have hφ : ContDiff ℝ ∞ φ :=
      contDiff_fst.prodMk (contDiff_pi.mpr fun i =>
        Complex.conjCLE.contDiff.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff.comp contDiff_snd))
    have hmaps : MapsTo φ
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
      rintro ⟨M, w⟩ ⟨hM, hw⟩
      refine ⟨hM, ?_⟩
      rw [mem_closedBall_polyVar_iff]
      intro i
      dsimp only [φ]
      simpa using mem_closedBall_polyVar_iff.mp hw i
    refine (Complex.conjCLE.contDiff.comp_contDiffOn
      ((f.smooth (fun i => !(s i))).comp hφ.contDiffOn hmaps)).congr fun p hp => ?_
    rcases p with ⟨M, w⟩
    have hM : IsUnit (Matrix.of M) := hp.1
    simp only [Function.comp_apply, φ, extInd, hM, ↓reduceDIte, Complex.conjCLE_apply, JM]
  equiv p g := by
    dsimp only
    rw [f.equiv p g, JM_smul, Complex.conj_ofReal, JM_sigmaM]

@[simp]
theorem J_inf_apply {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) (g : GL (Fin n) ℝ) : J_inf f g = JM A (f g) := rfl

theorem J_inf_add {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f₁ f₂ : IndSmooth n A hdim) : J_inf (f₁ + f₂) = J_inf f₁ + J_inf f₂ := by
  apply IndSmooth.ext; intro g; exact JM_add A (f₁ g) (f₂ g)

theorem J_inf_smul {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (c : ℂ) (f : IndSmooth n A hdim) : J_inf (c • f) = starRingEnd ℂ c • J_inf f := by
  apply IndSmooth.ext; intro g; exact JM_smul A c (f g)

theorem J_inf_invol {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) : J_inf (J_inf f) = f := by
  apply IndSmooth.ext; intro g; exact JM_invol A (f g)

theorem J_inf_equivariant {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (g : GL (Fin n) ℝ) (f : IndSmooth n A hdim) :
    J_inf (R_inf g f) = R_inf g (J_inf f) := rfl

theorem innerInf_J_inf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (f₁ f₂ : IndSmooth n A hdim) :
    innerInf (J_inf f₁) (J_inf f₂) = innerInf f₂ f₁ := by
  unfold innerInf
  exact integral_congr_ae (Eventually.of_forall fun k => innerM_JM hwt (f₁ k) (f₂ k))

def B_inf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f₁ f₂ : IndSmooth n A hdim) : ℂ :=
  innerInf f₁ (J_inf f₂)

theorem B_inf_add_left {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (f₁ f₂ f₃ : IndSmooth n A hdim) :
    B_inf (f₁ + f₂) f₃ = B_inf f₁ f₃ + B_inf f₂ f₃ :=
  innerInf_add_left hwt f₁ f₂ (J_inf f₃)

theorem B_inf_smul_left {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (c : ℂ) (f₁ f₂ : IndSmooth n A hdim) :
    B_inf (c • f₁) f₂ = c * B_inf f₁ f₂ :=
  innerInf_smul_left c f₁ (J_inf f₂)

theorem B_inf_add_right {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (f₁ f₂ f₃ : IndSmooth n A hdim) :
    B_inf f₁ (f₂ + f₃) = B_inf f₁ f₂ + B_inf f₁ f₃ := by
  unfold B_inf; rw [J_inf_add, innerInf_add_right hwt]

theorem B_inf_smul_right {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (c : ℂ) (f₁ f₂ : IndSmooth n A hdim) :
    B_inf f₁ (c • f₂) = c * B_inf f₁ f₂ := by
  unfold B_inf; rw [J_inf_smul, innerInf_smul_right, starRingEnd_self_apply]

theorem B_inf_invariant {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (g : GL (Fin n) ℝ) (f₁ f₂ : IndSmooth n A hdim) :
    B_inf (R_inf g f₁) (R_inf g f₂) = B_inf f₁ f₂ := by
  unfold B_inf
  rw [J_inf_equivariant g f₂, innerInf_R_inf hwt g f₁ (J_inf f₂)]

theorem matrixCoeff_ind_tempered_bound {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f₁ f₂ : IndSmooth n A hdim) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : GL (Fin n) ℝ,
      ‖innerInf (R_inf g f₁) f₂‖ ≤ C * XiR n g := by
  obtain ⟨B₁, hB₁, hf₁B⟩ := exists_supNormLevi_bound_Ksub f₁
  obtain ⟨B₂, hB₂, hf₂B⟩ := exists_supNormLevi_bound_Ksub f₂
  refine ⟨constLevi A * B₁ * B₂, mul_nonneg (mul_nonneg (constLevi_nonneg A) hB₁) hB₂, fun g => ?_⟩
  let H := LeviHilbert A hwt
  let σ : LeviG (blockDim A) → H → H := fun M u => ⟨sigmaM A M u.val⟩
  have hconj : ‖innerInf (R_inf g f₁) f₂‖ =
      ‖∫ k : Ksub n, @inner ℂ H _ (⟨f₁ ((k : GL (Fin n) ℝ) * g)⟩ : H) (⟨f₂ k⟩ : H) ∂haarK n‖ := by
    rw [← RCLike.norm_conj (innerInf (R_inf g f₁) f₂)]
    unfold innerInf
    rw [← integral_conj]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [R_inf_apply, innerM_conj_symm]
    rfl
  rw [hconj]
  refine parabolic_matrix_coeff_bound (blockDim A) (sum_blockDim hdim) σ
    (fun x => ⟨f₁ x⟩) (fun x => ⟨f₂ x⟩) (fun p x => ?_) (fun M k₁ k₂ => ?_) g
  · exact congrArg LeviHilbert.mk (f₁.equiv p x)
  · change ‖innerM A (f₂ k₂) (sigmaM A M (f₁ k₁))‖ ≤ _
    rw [← RCLike.norm_conj, innerM_conj_symm]
    have hb := matrixCoeff_levi_bound hwt M (f₁ k₁) (f₂ k₂)
    have hXi_nn : 0 ≤ ∏ r : Fin A.length, XiR (blockDim A r) (M r) :=
      Finset.prod_nonneg fun r _ => (XiR_pos _).le
    have hc_nn : 0 ≤ constLevi A := constLevi_nonneg A
    have h1 : constLevi A * supNormLevi (f₁ k₁) * supNormLevi (f₂ k₂) ≤ constLevi A * B₁ * B₂ := by
      have h1a : 0 ≤ supNormLevi (f₁ k₁) := supNormLevi_nonneg _
      have h2a : 0 ≤ supNormLevi (f₂ k₂) := supNormLevi_nonneg _
      gcongr
      · exact hf₁B k₁
      · exact hf₂B k₂
    exact hb.trans (mul_le_mul_of_nonneg_right h1 hXi_nn)

theorem sum_detSign_eq (A : List WeilBlock) :
    ∑ r : Fin A.length, (A.get r).detSign = (A.map WeilBlock.detSign).sum := by
  induction A with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      List.map_cons, List.sum_cons]
    exact congrArg (b.detSign + ·) ih

theorem scal_mem_Psub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {a : ℝ} {z : GL (Fin n) ℝ} (hz : (z : MatG n) = a • 1) :
    z ∈ Psub d hd := by
  intro i j hij
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  rw [hz, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]

theorem modCharP_scal {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {a : ℝ} (ha : a ≠ 0) {z : GL (Fin n) ℝ} (hz : (z : MatG n) = a • 1) :
    modCharP hd ⟨z, scal_mem_Psub hd hz⟩ = 1 := by
  have habs_pos : 0 < |a| := abs_pos.mpr ha
  let w : GL (Fin n) ℝ :=
    { val := |a| • (1 : MatG n)
      inv := |a|⁻¹ • (1 : MatG n)
      val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ habs_pos.ne', one_smul]
      inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ habs_pos.ne', one_smul] }
  have hw : (w : MatG n) = |a| • 1 := rfl
  have hwB : w ∈ Bsub n := scal_pos_mem_Bsub habs_pos hw
  have h1 := modCharR_eq_modCharP_mul hd hwB
  rw [modCharR_scal habs_pos hw] at h1
  have hprod1 : (∏ r : Fin m, modCharR (d r) (leviProj hd ⟨w, Bsub_le_Psub hd hwB⟩ r)) = 1 := by
    refine Finset.prod_eq_one fun r _ => ?_
    refine modCharR_scal habs_pos ?_
    ext i j
    change (w : MatG n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, j⟩) = _
    rw [hw, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : blockEquiv d hd ⟨r, i⟩ ≠ blockEquiv d hd ⟨r, j⟩ := fun h =>
        hij (by simpa using (blockEquiv d hd).injective h)
      simp [hij, hne]
  rw [hprod1, mul_one] at h1
  have heq : modCharP hd ⟨z, scal_mem_Psub hd hz⟩ = modCharP hd ⟨w, Bsub_le_Psub hd hwB⟩ := by
    unfold modCharP
    refine Finset.prod_congr rfl fun r _ => ?_
    have hz_blk : ((leviProj hd ⟨z, scal_mem_Psub hd hz⟩ r : GL (Fin (d r)) ℝ) : MatG (d r)) = a • 1 := by
      ext i j
      change (z : MatG n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, j⟩) = _
      rw [hz, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : blockEquiv d hd ⟨r, i⟩ ≠ blockEquiv d hd ⟨r, j⟩ := fun h =>
          hij (by simpa using (blockEquiv d hd).injective h)
        simp [hij, hne]
    have hw_blk : ((leviProj hd ⟨w, Bsub_le_Psub hd hwB⟩ r : GL (Fin (d r)) ℝ) : MatG (d r)) = |a| • 1 := by
      ext i j
      change (w : MatG n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, j⟩) = _
      rw [hw, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : blockEquiv d hd ⟨r, i⟩ ≠ blockEquiv d hd ⟨r, j⟩ := fun h =>
          hij (by simpa using (blockEquiv d hd).injective h)
        simp [hij, hne]
    rw [hz_blk, hw_blk, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one,
      Fintype.card_fin, abs_pow, abs_pow, abs_abs]
  rw [heq, ← h1]

theorem sigmaM_scal {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {a : ℝ} (ha : a ≠ 0) {z : GL (Fin n) ℝ} (hz : (z : MatG n) = a • 1) (F : SmoothLevi A) :
    sigmaM A (leviProj (sum_blockDim hdim) ⟨z, scal_mem_Psub (sum_blockDim hdim) hz⟩) F =
      ((sgnR a : ℂ) ^ (A.map WeilBlock.detSign).sum) • F := by
  set M := leviProj (sum_blockDim hdim) ⟨z, scal_mem_Psub (sum_blockDim hdim) hz⟩
  have hM_blk : ∀ r : Fin A.length,
      ((M r : GL (Fin (blockDim A r)) ℝ) : MatG (blockDim A r)) = a • 1 := by
    intro r
    ext i j
    change (z : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, i⟩)
      (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j⟩) = _
    rw [hz, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, i⟩ ≠
          blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j⟩ := fun h =>
        hij (by simpa using (blockEquiv (blockDim A) (sum_blockDim hdim)).injective h)
      simp [hij, hne]
  have hM_one : ∀ r : OneIdx A, leviOne M r = a := by
    intro r
    unfold leviOne
    rw [castGL_entry, hM_blk r.1]
    simp
  have hM_two : ∀ i : TwoIdx A, ((leviTwo M i : RealG 2) : RM 2) = a • 1 := by
    intro i
    ext p q
    unfold leviTwo
    rw [castGL_entry, hM_blk i.1]
    simp only [Matrix.smul_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : Fin.cast i.2.symm p ≠ Fin.cast i.2.symm q := fun h =>
        hpq (Fin.cast_injective i.2.symm h)
      simp [hpq, hne]
  have hdet2 : ∀ i : TwoIdx A, matDet (leviTwo M i) = a ^ 2 := by
    intro i; rw [matDet_eq, hM_two i]; simp [sq]
  have hdet2_pos : ∀ i : TwoIdx A, 0 < matDet (leviTwo M i) := fun i => by
    rw [hdet2 i]; exact sq_pos_of_ne_zero ha
  have hα2 : ∀ i : TwoIdx A, alphaG (leviTwo M i) = (a : ℂ) := by
    intro i; unfold alphaG; rw [hM_two i]; simp
  have hβ2 : ∀ i : TwoIdx A, betaG (leviTwo M i) = 0 := by
    intro i; unfold betaG; rw [hM_two i]; simp
  ext s w hw
  have hwn : ‖w‖ ≤ 1 := by
    have := Metric.ball_subset_closedBall hw
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  simp only [sigmaM, SmoothLevi.smul_toFun, ite_eq_left hwn]
  have hflip : (fun i : TwoIdx A => flip2 (leviTwo M i) (s i)) = s :=
    funext fun i => ite_eq_left (hdet2_pos i)
  have hmob : (fun i : TwoIdx A => diskMobB (s i) (posify2 (leviTwo M i)) (w i)) = w := by
    funext i
    rw [show posify2 (leviTwo M i) = leviTwo M i from ite_eq_left (hdet2_pos i)]
    cases s i
    · simp only [diskMobB, Bool.false_eq_true, ↓reduceIte, diskMobM, diskDenM, hα2 i, hβ2 i,
        Complex.conj_ofReal, map_zero, zero_mul, add_zero, zero_add]
      exact mul_div_cancel_left₀ (w i) (Complex.ofReal_ne_zero.mpr ha)
    · simp only [diskMobB, ↓reduceIte, diskMobP, diskDenP, hα2 i, hβ2 i,
        Complex.conj_ofReal, map_zero, zero_mul, add_zero, zero_add]
      exact mul_div_cancel_left₀ (w i) (Complex.ofReal_ne_zero.mpr ha)
  rw [hflip, hmob]
  congr 1
  have hone : oneChar A M = ∏ r : OneIdx A, (sgnR a : ℂ) ^ (A.get r.1).detSign := by
    unfold oneChar
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hM_one r]
    congr 1
    have hd : (A.get r.1).dim = 1 := r.2
    cases h : A.get r.1 with
    | one _ e => unfold blockSign WeilBlock.detSign; rw [h]
    | two _ _ => rw [h] at hd; simp [WeilBlock.dim] at hd
  have htwo : (∏ i : TwoIdx A,
      ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
      epsSign2 (twoWeight A i) (leviTwo M i) *
      ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹) =
      ∏ i : TwoIdx A, (sgnR a : ℂ) ^ (A.get i.1).detSign := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show posify2 (leviTwo M i) = leviTwo M i from ite_eq_left (hdet2_pos i),
      show epsSign2 (twoWeight A i) (leviTwo M i) = 1 from ite_eq_left (hdet2_pos i), mul_one,
      hdet2 i, abs_pow]
    have hden : diskDenB (s i) (leviTwo M i) (w i) = (a : ℂ) := by
      cases s i <;> simp [diskDenB, diskDenP, diskDenM, hα2 i, hβ2 i]
    rw [hden]
    have hpow : (|a| ^ (2 : ℕ)) ^ ((twoWeight A i : ℝ) / 2) = |a| ^ (twoWeight A i) := by
      rw [← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a),
        show ((2 : ℕ) : ℝ) * ((twoWeight A i : ℝ) / 2) = (twoWeight A i : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hdetS : (A.get i.1).detSign = twoWeight A i := by
      have hd : (A.get i.1).dim = 2 := i.2
      cases h : A.get i.1 with
      | one _ _ => rw [h] at hd; simp [WeilBlock.dim] at hd
      | two k _ => unfold twoWeight blockWeight WeilBlock.detSign; rw [h]
    rw [hpow, hdetS, sgnR_eq_abs_div ha, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
      mul_pow, inv_pow, Complex.ofReal_pow]
  have hsplit : (∏ r : Fin A.length, (sgnR a : ℂ) ^ (A.get r).detSign) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin A.length => blockDim A r = 1),
        (sgnR a : ℂ) ^ (A.get r).detSign) *
      (∏ r ∈ Finset.univ.filter (fun r : Fin A.length => ¬ blockDim A r = 1),
        (sgnR a : ℂ) ^ (A.get r).detSign) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
  have hfilt2 : Finset.univ.filter (fun r : Fin A.length => ¬ blockDim A r = 1) =
      Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases blockDim_eq_one_or_two A r with h1 | h2
    · simp [h1]
    · simp [h2]
  have hprod_eq :
      (∏ r : OneIdx A, (sgnR a : ℂ) ^ (A.get r.1).detSign) *
      (∏ i : TwoIdx A, (sgnR a : ℂ) ^ (A.get i.1).detSign) =
      ∏ r : Fin A.length, (sgnR a : ℂ) ^ (A.get r).detSign := by
    rw [hsplit, hfilt2,
      Finset.prod_subtype (p := fun r : Fin A.length => blockDim A r = 1)
        (Finset.univ.filter (fun r : Fin A.length => blockDim A r = 1)) (fun r => by simp),
      Finset.prod_subtype (p := fun r : Fin A.length => blockDim A r = 2)
        (Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2)) (fun r => by simp)]
  rw [hone, htwo, hprod_eq, Finset.prod_pow_eq_pow_sum, sum_detSign_eq A]

theorem R_inf_scalar {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {a : ℝ} (ha : a ≠ 0) {z : GL (Fin n) ℝ} (hz : (z : MatG n) = a • 1)
    (f : IndSmooth n A hdim) :
    R_inf z f = ((sgnR a : ℂ) ^ (A.map WeilBlock.detSign).sum) • f := by
  apply IndSmooth.ext
  intro g
  rw [R_inf_apply, IndSmooth.smul_apply, ← scal_comm hz g]
  let zP : Psub (blockDim A) (sum_blockDim hdim) := ⟨z, scal_mem_Psub (sum_blockDim hdim) hz⟩
  have h := f.equiv zP g
  change f (z * g) = _ at h
  rw [h, modCharP_scal (sum_blockDim hdim) ha hz, Real.sqrt_one, Complex.ofReal_one, one_smul]
  exact sigmaM_scal (hdim := hdim) ha hz (f g)

theorem R_inf_scalar_trivial {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hcent : (A.map WeilBlock.detSign).sum % 2 = 0)
    {a : ℝ} (ha : a ≠ 0) {z : GL (Fin n) ℝ} (hz : (z : MatG n) = a • 1)
    (f : IndSmooth n A hdim) :
    R_inf z f = f := by
  rw [R_inf_scalar ha hz f]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hcent
  have hpow : (sgnR a : ℂ) ^ (A.map WeilBlock.detSign).sum = 1 := by
    rw [hq, pow_mul, sq, ← Complex.ofReal_mul, sgnR_sq ha, Complex.ofReal_one, one_pow]
  rw [hpow, one_smul]

end InducedSpace

section PrincipalSeriesEmbed

variable {n : ℕ}

def nuPaired (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) (a : Fin n) : ℂ :=
  let p := (blockEquiv (blockDim A) (sum_blockDim hdim)).symm a
  match A.get p.1 with
  | .one t _ => t
  | .two k t => if p.2.val = 0 then t + ((k : ℂ) - 1) / 2 else t - ((k : ℂ) - 1) / 2

theorem nuPaired_blockEquiv (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (r : Fin A.length) (i : Fin (blockDim A r)) :
    nuPaired A hdim (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, i⟩) =
      match A.get r with
      | .one t _ => t
      | .two k t => if i.val = 0 then t + ((k : ℂ) - 1) / 2 else t - ((k : ℂ) - 1) / 2 := by
  unfold nuPaired
  rw [Equiv.symm_apply_apply]

theorem bind_list_eq_flatMap {α β : Type*} (L : List α) (f : α → List β) :
    (Finset.univ : Finset (Fin L.length)).val.bind (fun r => (f (L.get r) : Multiset β)) =
      (L.flatMap f : Multiset β) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hfin : (Finset.univ : Finset (Fin (xs.length + 1))).val =
        (0 : Fin (xs.length + 1)) ::ₘ (Finset.univ : Finset (Fin xs.length)).val.map Fin.succ := by
      have h1 : (Finset.univ : Finset (Fin (xs.length + 1))) =
          insert 0 ((Finset.univ : Finset (Fin xs.length)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
          true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      rw [h1, Finset.insert_val_of_notMem (by simp), Finset.map_val]
      rfl
    change (Finset.univ : Finset (Fin (xs.length + 1))).val.bind
      (fun r => (f ((x :: xs).get r) : Multiset β)) = ((x :: xs).flatMap f : Multiset β)
    rw [hfin, Multiset.cons_bind, Multiset.bind_map, List.flatMap_cons, ← Multiset.coe_add]
    exact congrArg ((f x : Multiset β) + ·) ih

theorem map_nuPaired_eq_weights (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) :
    (Finset.univ : Finset (Fin n)).val.map (nuPaired A hdim) =
      ↑(A.flatMap WeilBlock.weights) := by
  let e := blockEquiv (blockDim A) (sum_blockDim hdim)
  have h1 : (Finset.univ : Finset (Fin n)).val =
      (Finset.univ : Finset ((r : Fin A.length) × Fin (blockDim A r))).val.map e := by
    have hs : (Finset.univ : Finset (Fin n)) =
        (Finset.univ : Finset ((r : Fin A.length) × Fin (blockDim A r))).map e.toEmbedding := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
      exact ⟨e.symm a, e.apply_symm_apply a⟩
    rw [hs, Finset.map_val]
    rfl
  rw [h1, Multiset.map_map]
  have hsig : (Finset.univ : Finset ((r : Fin A.length) × Fin (blockDim A r))).val =
      (Finset.univ : Finset (Fin A.length)).val.bind fun r =>
        (Finset.univ : Finset (Fin (blockDim A r))).val.map (Sigma.mk r) := by
    have hs : (Finset.univ : Finset ((r : Fin A.length) × Fin (blockDim A r))) =
        (Finset.univ : Finset (Fin A.length)).sigma fun r => Finset.univ := by
      ext ⟨r, i⟩; simp
    rw [hs]
    rfl
  rw [hsig, Multiset.map_bind]
  have heach : ∀ r : Fin A.length,
      ((Finset.univ : Finset (Fin (blockDim A r))).val.map (Sigma.mk r)).map (nuPaired A hdim ∘ e) =
        ((A.get r).weights : Multiset ℂ) := by
    intro r
    rw [Multiset.map_map]
    have hfun : ((nuPaired A hdim ∘ e) ∘ Sigma.mk r) =
        fun i : Fin (blockDim A r) =>
          match A.get r with
          | .one t _ => t
          | .two k t => if i.val = 0 then t + ((k : ℂ) - 1) / 2 else t - ((k : ℂ) - 1) / 2 :=
      funext fun i => nuPaired_blockEquiv A hdim r i
    rw [hfun]
    have hd_eq : blockDim A r = (A.get r).dim := rfl
    generalize hm : blockDim A r = m at hd_eq ⊢
    generalize hget : A.get r = b at hd_eq ⊢
    cases b with
    | one t e =>
      have hm1 : m = 1 := hd_eq
      subst hm1
      have hu : (Finset.univ : Finset (Fin 1)).val = {0} := by decide
      rw [hu]
      simp [WeilBlock.weights]
    | two k t =>
      have hm2 : m = 2 := hd_eq
      subst hm2
      have hu : (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} := by decide
      rw [hu]
      simp [WeilBlock.weights]
      rfl
  have hcongr : (Finset.univ : Finset (Fin A.length)).val.bind
      (fun r => ((Finset.univ : Finset (Fin (blockDim A r))).val.map (Sigma.mk r)).map
        (nuPaired A hdim ∘ e)) =
      (Finset.univ : Finset (Fin A.length)).val.bind fun r => ((A.get r).weights : Multiset ℂ) := by
    congr 1
    funext r
    exact heach r
  rw [hcongr]
  exact bind_list_eq_flatMap A WeilBlock.weights

theorem evalOne_add (A : List WeilBlock) (F₁ F₂ : SmoothLevi A) :
    evalOne A (F₁ + F₂) = evalOne A F₁ + evalOne A F₂ := by
  unfold evalOne
  rw [← Finset.sum_add_distrib]
  rfl

theorem evalOne_smul (A : List WeilBlock) (c : ℂ) (F : SmoothLevi A) :
    evalOne A (c • F) = c * evalOne A F := by
  unfold evalOne
  rw [Finset.mul_sum]
  rfl

def rowDen (b : Bool) (g : RealG 2) : ℂ :=
  if b then ((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)
  else ((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)

def rowRat (b : Bool) (g : RealG 2) : ℂ :=
  if b then (((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)) /
      (((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ))
  else (((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)) /
      (((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ))

theorem diskDenB_one_pos (b : Bool) (g : RealG 2) :
    diskDenB b g 1 = rowDen b g := by
  cases b
  · unfold diskDenB diskDenM rowDen alphaG betaG
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    push_cast; ring
  · unfold diskDenB diskDenP rowDen alphaG betaG
    simp only [↓reduceIte, mul_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

theorem diskMobB_one_pos (b : Bool) (g : RealG 2) :
    diskMobB b g 1 = rowRat b g := by
  cases b
  · unfold diskMobB diskMobM rowRat
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hden : diskDenM g 1 = ((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ) := by
      simpa [diskDenB, rowDen] using diskDenB_one_pos false g
    rw [hden]
    congr 1
    unfold alphaG betaG
    simp only [mul_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · unfold diskMobB diskMobP rowRat
    simp only [↓reduceIte]
    have hden : diskDenP g 1 = ((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ) := by
      simpa [diskDenB, rowDen] using diskDenB_one_pos true g
    rw [hden]
    congr 1
    unfold alphaG betaG
    simp only [mul_one]
    push_cast; ring

theorem single_coord_evalOne_factor (k : ℕ) (b : Bool) (g : RealG 2) :
    epsSign2 k g * ((diskDenB b (posify2 g) 1) ^ k)⁻¹ = ((rowDen (flip2 g b) g) ^ k)⁻¹ ∧
    diskMobB b (posify2 g) 1 = rowRat (flip2 g b) g := by
  by_cases hg : 0 < matDet g
  · rw [show posify2 g = g from ite_eq_left hg,
      show flip2 g b = b from ite_eq_left hg,
      show epsSign2 k g = 1 from ite_eq_left hg, one_mul,
      diskDenB_one_pos b g, diskMobB_one_pos b g]
    exact ⟨rfl, rfl⟩
  · rw [show posify2 g = g * epsGL from ite_eq_right hg,
      show flip2 g b = !b from ite_eq_right hg,
      show epsSign2 k g = (-1 : ℂ) ^ k from ite_eq_right hg,
      diskDenB_one_pos b (g * epsGL), diskMobB_one_pos b (g * epsGL)]
    have h10 : ((g * epsGL : RealG 2) : RM 2) 1 0 = (g : RM 2) 1 0 := by
      simp [epsGL, epsMat, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : ((g * epsGL : RealG 2) : RM 2) 1 1 = -((g : RM 2) 1 1) := by
      simp [epsGL, epsMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hneg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by rw [← inv_pow, inv_neg, inv_one]
    have hneg1_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    cases b
    · simp only [rowDen, rowRat, Bool.false_eq_true, ↓reduceIte, Bool.not_false, h10, h11]
      have hd : (-((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)) =
          (-1 : ℂ) * (((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)) := by ring
      have hn : (-((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)) =
          (-1 : ℂ) * (((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)) := by ring
      push_cast
      rw [hd, hn, mul_pow, mul_inv, hneg1, ← mul_assoc, hneg1_sq, one_mul,
        mul_div_mul_left _ _ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact ⟨rfl, rfl⟩
    · simp only [rowDen, rowRat, ↓reduceIte, Bool.not_true, Bool.false_eq_true, h10, h11]
      have hd : (-((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)) =
          (-1 : ℂ) * (((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)) := by ring
      have hn : (-((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)) =
          (-1 : ℂ) * (((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)) := by ring
      push_cast
      rw [hd, hn, mul_pow, mul_inv, hneg1, ← mul_assoc, hneg1_sq, one_mul,
        mul_div_mul_left _ _ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact ⟨rfl, rfl⟩

theorem evalOne_sigmaM (A : List WeilBlock) (M : LeviG (blockDim A)) (F : SmoothLevi A) :
    evalOne A (sigmaM A M F) =
      oneChar A M *
      (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) *
      ∑ s : SignChoice A,
        (∏ i : TwoIdx A, ((rowDen (s i) (leviTwo M i)) ^ (twoWeight A i))⁻¹) *
        F.toFun s (fun i => rowRat (s i) (leviTwo M i)) := by
  have h1n : ‖(fun _ : TwoIdx A => (1 : ℂ) : PolyVar A)‖ ≤ 1 := by
    have : (fun _ : TwoIdx A => (1 : ℂ) : PolyVar A) ∈ Metric.closedBall (0 : PolyVar A) 1 := by
      rw [mem_closedBall_polyVar_iff]; intro _; simp
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  let e : SignChoice A ≃ SignChoice A :=
    { toFun := fun s i => flip2 (leviTwo M i) (s i)
      invFun := fun s i => flip2 (leviTwo M i) (s i)
      left_inv := fun s => funext fun i => by dsimp only; unfold flip2; split_ifs <;> simp
      right_inv := fun s => funext fun i => by dsimp only; unfold flip2; split_ifs <;> simp }
  unfold evalOne
  rw [Finset.mul_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [sigmaM, ite_eq_left h1n, e, Equiv.coe_fn_mk]
  have hff : ∀ i : TwoIdx A, flip2 (leviTwo M i) (flip2 (leviTwo M i) (s i)) = s i := fun i => by
    unfold flip2; split_ifs <;> simp
  have hmob : (fun i : TwoIdx A => diskMobB (flip2 (leviTwo M i) (s i)) (posify2 (leviTwo M i)) 1) =
      fun i : TwoIdx A => rowRat (s i) (leviTwo M i) :=
    funext fun i => by
      rw [(single_coord_evalOne_factor (twoWeight A i) (flip2 (leviTwo M i) (s i)) (leviTwo M i)).2, hff i]
  have hflip_s : (fun i : TwoIdx A => flip2 (leviTwo M i) (flip2 (leviTwo M i) (s i))) = s :=
    funext hff
  rw [hmob, hflip_s]
  have hprod : (∏ i : TwoIdx A,
      ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
      epsSign2 (twoWeight A i) (leviTwo M i) *
      ((diskDenB (flip2 (leviTwo M i) (s i)) (posify2 (leviTwo M i)) 1) ^ (twoWeight A i))⁻¹) =
      (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) *
      (∏ i : TwoIdx A, ((rowDen (s i) (leviTwo M i)) ^ (twoWeight A i))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc, (single_coord_evalOne_factor (twoWeight A i) (flip2 (leviTwo M i) (s i)) (leviTwo M i)).1, hff i]
  rw [hprod]
  ring

def embedPS (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) :
    IndSmooth n A hdim →ₗ[ℂ] (GL (Fin n) ℝ → ℂ) where
  toFun f g := evalOne A (f g)
  map_add' f₁ f₂ := funext fun g => evalOne_add A (f₁ g) (f₂ g)
  map_smul' c f := funext fun g => by simpa using evalOne_smul A c (f g)

theorem embedPS_apply (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (f : IndSmooth n A hdim) (g : GL (Fin n) ℝ) :
    embedPS A hdim f g = evalOne A (f g) := rfl

theorem embedPS_smooth (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (f : IndSmooth n A hdim) : Smooth (embedPS A hdim f) := by
  have heq : embedPS A hdim f = ∑ s : SignChoice A, fun g : GL (Fin n) ℝ => (f g).toFun s (fun _ => 1) := by
    funext g
    simp [embedPS_apply, evalOne]
  rw [heq]
  have h1cb : (fun _ : TwoIdx A => (1 : ℂ) : PolyVar A) ∈ Metric.closedBall (0 : PolyVar A) 1 := by
    rw [mem_closedBall_polyVar_iff]; intro _; simp
  exact smooth_sum Finset.univ fun s => smooth_eval_ind f s h1cb

theorem embedPS_R_inf (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (h : GL (Fin n) ℝ) (f : IndSmooth n A hdim) :
    embedPS A hdim (R_inf h f) = rTr h (embedPS A hdim f) := rfl

theorem embedPS_lieInf (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (X : MatG n) (f : IndSmooth n A hdim) :
    embedPS A hdim (lieInf X f) = R X (embedPS A hdim f) := by
  have h1cb : (fun _ : TwoIdx A => (1 : ℂ) : PolyVar A) ∈ Metric.closedBall (0 : PolyVar A) 1 := by
    rw [mem_closedBall_polyVar_iff]; intro _; simp
  have heq : embedPS A hdim f = ∑ s : SignChoice A, fun g : GL (Fin n) ℝ => (f g).toFun s (fun _ => 1) := by
    funext g; simp [embedPS_apply, evalOne]
  rw [heq, R_sum_fun Finset.univ (fun s => smooth_eval_ind f s h1cb) X]
  funext g
  simp only [embedPS_apply, evalOne, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => lieInf_toFun_eq_R X f g s h1cb

theorem embedPS_B {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (f : IndSmooth n A hdim)
    {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) (g : GL (Fin n) ℝ) :
    embedPS A hdim f (b * g) = borelEigenChar (nuPaired A hdim) b * embedPS A hdim f g := by
  let bP : Psub (blockDim A) (sum_blockDim hdim) := ⟨b, Bsub_le_Psub (sum_blockDim hdim) hb⟩
  set M := leviProj (sum_blockDim hdim) bP
  rw [embedPS_apply, show b * g = (bP : GL (Fin n) ℝ) * g from rfl, f.equiv bP g,
    evalOne_smul, evalOne_sigmaM]
  have hone : oneChar A M = 1 := by
    unfold oneChar
    refine Finset.prod_eq_one fun r _ => ?_
    have hpos : 0 < leviOne M r := (castGL_mem_Bsub r.2 (leviProj_mem_Bsub _ hb r.1)).2 0
    have hsgn : sgnR (leviOne M r) = 1 := by simp [sgnR, hpos]
    rw [hsgn, Complex.ofReal_one, one_pow]
  have hrow : ∀ i : TwoIdx A, ∀ s : Bool,
      rowDen s (leviTwo M i) = (((leviTwo M i : RealG 2) : RM 2) 1 1 : ℂ) ∧
      rowRat s (leviTwo M i) = 1 := by
    intro i s
    have hbi : leviTwo M i ∈ Bsub 2 := castGL_mem_Bsub i.2 (leviProj_mem_Bsub _ hb i.1)
    have h10 : ((leviTwo M i : RealG 2) : RM 2) 1 0 = 0 := hbi.1 (by decide : (0 : Fin 2) < 1)
    have h11 : ((leviTwo M i : RealG 2) : RM 2) 1 1 ≠ 0 := (hbi.2 1).ne'
    cases s
    · simp [rowDen, rowRat, h10, div_self (Complex.ofReal_ne_zero.mpr h11)]
    · simp [rowDen, rowRat, h10, div_self (Complex.ofReal_ne_zero.mpr h11)]
  have hsum : (∑ s : SignChoice A,
      (∏ i : TwoIdx A, ((rowDen (s i) (leviTwo M i)) ^ (twoWeight A i))⁻¹) *
        (f g).toFun s (fun i => rowRat (s i) (leviTwo M i))) =
      (∏ i : TwoIdx A, ((((leviTwo M i : RealG 2) : RM 2) 1 1 : ℂ) ^ (twoWeight A i))⁻¹) *
        embedPS A hdim f g := by
    rw [embedPS_apply, evalOne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hr1 : (fun i : TwoIdx A => rowRat (s i) (leviTwo M i)) = fun _ => 1 :=
      funext fun i => (hrow i (s i)).2
    rw [hr1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hrow i (s i)).1]
  rw [hone, one_mul, hsum, ← mul_assoc, ← mul_assoc]
  congr 1
  have hnu_real : ∀ a : Fin n, nuPaired A hdim a =
      (((match A.get ((blockEquiv (blockDim A) (sum_blockDim hdim)).symm a).1 with
        | .one _ _ => (0 : ℝ)
        | .two k _ => if ((blockEquiv (blockDim A) (sum_blockDim hdim)).symm a).2.val = 0
            then ((k : ℝ) - 1) / 2 else -(((k : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
    intro a
    unfold nuPaired
    set p := (blockEquiv (blockDim A) (sum_blockDim hdim)).symm a
    dsimp only
    have hmem : A.get p.1 ∈ A := List.get_mem A p.1
    cases h : A.get p.1 with
    | one t e =>
      have ht : t = 0 := by
        have h1 := hexp _ hmem; unfold WeilBlock.exponent at h1; rw [h] at h1; exact h1
      rw [ht]
      simp
    | two k t =>
      have ht : t = 0 := by
        have h1 := hexp _ hmem; unfold WeilBlock.exponent at h1; rw [h] at h1; exact h1
      rw [ht]
      split_ifs <;> push_cast <;> ring
  let μ : Fin n → ℝ := fun a =>
    match A.get ((blockEquiv (blockDim A) (sum_blockDim hdim)).symm a).1 with
    | .one _ _ => 0
    | .two k _ => if ((blockEquiv (blockDim A) (sum_blockDim hdim)).symm a).2.val = 0
        then ((k : ℝ) - 1) / 2 else -(((k : ℝ) - 1) / 2)
  have hbc : borelEigenChar (nuPaired A hdim) b =
      ∏ a : Fin n, (((b : MatG n) a a ^ (μ a + ((n : ℝ) - 1 - 2 * a.val) / 2) : ℝ) : ℂ) := by
    rw [show nuPaired A hdim = fun a => (μ a : ℂ) from funext hnu_real]
    exact borelChar_ofReal_eq_rpow μ hb
  rw [hbc, ← (blockEquiv (blockDim A) (sum_blockDim hdim)).prod_comp, Fintype.prod_sigma]
  have hsqrt : (Real.sqrt (modCharP (sum_blockDim hdim) bP) : ℂ) =
      ∏ r : Fin A.length,
        (((|((M r : GL (Fin (blockDim A r)) ℝ) : MatG (blockDim A r)).det| ^
          (blockExp (blockDim A) n r / 2)) : ℝ) : ℂ) := by
    unfold modCharP
    rw [Real.sqrt_prod _ (fun r _ => Real.rpow_nonneg (abs_nonneg _) _), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _), mul_one_div]
  let blkFactor : Fin A.length → ℂ := fun r =>
    if h2 : blockDim A r = 2 then
      let d0 := (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, Fin.cast h2.symm 0⟩)
        (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, Fin.cast h2.symm 0⟩)
      let d1 := (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, Fin.cast h2.symm 1⟩)
        (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, Fin.cast h2.symm 1⟩)
      ((d0 ^ ((blockWeight A r : ℝ) / 2) * d1 ^ (-((blockWeight A r : ℝ) / 2)) : ℝ) : ℂ)
    else 1
  have htwo_prod :
      (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) *
      (∏ i : TwoIdx A, ((((leviTwo M i : RealG 2) : RM 2) 1 1 : ℂ) ^ (twoWeight A i))⁻¹) =
      ∏ r : Fin A.length, blkFactor r := by
    rw [← Finset.prod_mul_distrib]
    have hsplit : (∏ r : Fin A.length, blkFactor r) = ∏ i : TwoIdx A, blkFactor i.1 := by
      rw [← Finset.prod_subset (Finset.filter_subset (fun r : Fin A.length => blockDim A r = 2) Finset.univ)]
      · exact Finset.prod_subtype (p := fun r : Fin A.length => blockDim A r = 2)
          (Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2))
          (fun r => by simp) blkFactor
      · intro r _ hr
        have hne : blockDim A r ≠ 2 := by simpa using hr
        exact dite_eq_right hne
    rw [hsplit]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hbi : leviTwo M i ∈ Bsub 2 := castGL_mem_Bsub i.2 (leviProj_mem_Bsub _ hb i.1)
    have h10 : ((leviTwo M i : RealG 2) : RM 2) 1 0 = 0 := hbi.1 (by decide : (0 : Fin 2) < 1)
    have h0pos : 0 < ((leviTwo M i : RealG 2) : RM 2) 0 0 := hbi.2 0
    have h1pos : 0 < ((leviTwo M i : RealG 2) : RM 2) 1 1 := hbi.2 1
    have hdet : matDet (leviTwo M i) =
        ((leviTwo M i : RealG 2) : RM 2) 0 0 * ((leviTwo M i : RealG 2) : RM 2) 1 1 := by
      rw [matDet_eq, h10]; ring
    have hd0 : ((leviTwo M i : RealG 2) : RM 2) 0 0 =
        (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 0⟩)
          (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 0⟩) := by
      unfold leviTwo; rw [castGL_entry]; rfl
    have hd1 : ((leviTwo M i : RealG 2) : RM 2) 1 1 =
        (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩)
          (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) := by
      unfold leviTwo; rw [castGL_entry]; rfl
    simp only [blkFactor, i.2, ↓reduceDIte]
    change ((|matDet (leviTwo M i)| ^ ((blockWeight A i.1 : ℝ) / 2) : ℝ) : ℂ) *
        ((((leviTwo M i : RealG 2) : RM 2) 1 1 : ℂ) ^ (blockWeight A i.1))⁻¹ = _
    rw [hdet, abs_of_pos (mul_pos h0pos h1pos), Real.mul_rpow h0pos.le h1pos.le,
      ← hd0, ← hd1, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc]
    congr 1
    rw [← Real.rpow_natCast _ (blockWeight A i.1), ← Real.rpow_neg h1pos.le, ← Real.rpow_add h1pos]
    congr 1
    ring
  rw [hsqrt, mul_assoc, htwo_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hbr : M r ∈ Bsub (blockDim A r) := leviProj_mem_Bsub _ hb r
  have hdet_r : |((M r : GL (Fin (blockDim A r)) ℝ) : MatG (blockDim A r)).det| =
      ∏ j : Fin (blockDim A r),
        (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j⟩)
          (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j⟩) := by
    rw [Matrix.det_of_isUpperTriangular hbr.1, abs_of_pos (Finset.prod_pos fun j _ => hbr.2 j)]
    rfl
  rw [hdet_r]
  cases h : A.get r with
  | one t e =>
    have hd1 : blockDim A r = 1 := by unfold blockDim; rw [h]; rfl
    have hne2 : blockDim A r ≠ 2 := by rw [hd1]; decide
    have hbf : blkFactor r = 1 := dite_eq_right hne2
    let j0 : Fin (blockDim A r) := Fin.cast hd1.symm 0
    have hprod1 : ∀ f : Fin (blockDim A r) → ℝ, ∏ j : Fin (blockDim A r), f j = f j0 := fun f => by
      rw [← Equiv.prod_comp (finCongr hd1.symm), Fin.prod_univ_one]; rfl
    have hprod1C : ∀ f : Fin (blockDim A r) → ℂ, ∏ j : Fin (blockDim A r), f j = f j0 := fun f => by
      rw [← Equiv.prod_comp (finCongr hd1.symm), Fin.prod_univ_one]; rfl
    rw [hbf, hprod1, hprod1C, mul_one]
    congr 1
    congr 1
    have hmu0 : μ (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) = 0 := by
      simp only [μ, Equiv.symm_apply_apply, h]
    rw [hmu0, zero_add, blockEquiv_val, show j0.val = 0 from rfl, add_zero]
    unfold blockExp
    rw [hd1]
    push_cast
    ring
  | two k t =>
    have hd2 : blockDim A r = 2 := by unfold blockDim; rw [h]; rfl
    have hwt_r : blockWeight A r = k := by unfold blockWeight; rw [h]
    let j0 : Fin (blockDim A r) := Fin.cast hd2.symm 0
    let j1 : Fin (blockDim A r) := Fin.cast hd2.symm 1
    have hbf : blkFactor r =
        (((b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩)
            (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) ^ ((k : ℝ) / 2) *
          (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩)
            (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩) ^ (-((k : ℝ) / 2)) : ℝ) : ℂ) := by
      simp only [blkFactor, hd2, ↓reduceDIte, hwt_r, j0, j1]
    have hprod2 : ∀ f : Fin (blockDim A r) → ℝ, ∏ j : Fin (blockDim A r), f j = f j0 * f j1 := fun f => by
      rw [← Equiv.prod_comp (finCongr hd2.symm), Fin.prod_univ_two]; rfl
    have hprod2C : ∀ f : Fin (blockDim A r) → ℂ, ∏ j : Fin (blockDim A r), f j = f j0 * f j1 := fun f => by
      rw [← Equiv.prod_comp (finCongr hd2.symm), Fin.prod_univ_two]; rfl
    rw [hbf, hprod2, hprod2C]
    have hp0 : 0 < (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩)
        (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) := hb.2 _
    have hp1 : 0 < (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩)
        (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩) := hb.2 _
    rw [Real.mul_rpow hp0.le hp1.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hmu0 : μ (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) = ((k : ℝ) - 1) / 2 := by
      dsimp only [μ]
      rw [Equiv.symm_apply_apply, h]
      simp [j0]
    have hmu1 : μ (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩) = -(((k : ℝ) - 1) / 2) := by
      dsimp only [μ]
      rw [Equiv.symm_apply_apply, h]
      simp [j1]
    have he0 : blockExp (blockDim A) n r / 2 + (k : ℝ) / 2 =
        μ (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) +
          ((n : ℝ) - 1 - 2 * ((blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩ : Fin n).val : ℝ)) / 2 := by
      rw [hmu0, blockEquiv_val, show j0.val = 0 from rfl, add_zero]
      unfold blockExp
      rw [hd2]
      push_cast
      ring
    have he1 : blockExp (blockDim A) n r / 2 + -((k : ℝ) / 2) =
        μ (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩) +
          ((n : ℝ) - 1 - 2 * ((blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩ : Fin n).val : ℝ)) / 2 := by
      rw [hmu1, blockEquiv_val, show j1.val = 1 from rfl]
      unfold blockExp
      rw [hd2]
      push_cast
      ring
    calc _ = ((b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩)
                (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) ^ (blockExp (blockDim A) n r / 2) *
              (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩)
                (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j0⟩) ^ ((k : ℝ) / 2)) *
             ((b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩)
                (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩) ^ (blockExp (blockDim A) n r / 2) *
              (b : MatG n) (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩)
                (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j1⟩) ^ (-((k : ℝ) / 2))) := by
            ring
      _ = _ := by rw [← Real.rpow_add hp0, ← Real.rpow_add hp1, he0, he1]

def realSlots (A : List WeilBlock) : List ℕ :=
  A.flatMap fun b => match b with
    | .one _ e => [e.toNat]
    | .two k _ => [0, k]

def realWeight (A : List WeilBlock) (j : ℕ) : ℕ :=
  (realSlots A)[j]?.getD 0

theorem realWeight_blockEquiv (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (r : Fin A.length) (i : Fin (blockDim A r)) :
    realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, i⟩).val =
      match A.get r with
      | .one _ e => e.toNat
      | .two k _ => if i.val = 0 then 0 else k := by
  rw [blockEquiv_val]
  have hgen : ∀ (L : List WeilBlock) (r : Fin L.length) (i : Fin (blockDim L r)),
      realWeight L (blockOffset (blockDim L) r + i.val) =
        match L.get r with
        | .one _ e => e.toNat
        | .two k _ => if i.val = 0 then 0 else k := by
    intro L
    induction L with
    | nil => intro r; exact Fin.elim0 r
    | cons b bs ih =>
      intro r
      refine Fin.cases ?_ ?_ r
      · intro i
        have hoff : blockOffset (blockDim (b :: bs)) 0 = 0 := by simp [blockOffset]
        rw [hoff, zero_add]
        cases b with
        | one t e =>
          have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
          simp [realWeight, realSlots, hi]
        | two k t =>
          have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; simp [blockDim, WeilBlock.dim] at this; omega
          rcases hi with h0 | h1
          · simp [realWeight, realSlots, h0]
          · simp [realWeight, realSlots, h1]
      · intro r' i
        have hoff : blockOffset (blockDim (b :: bs)) r'.succ = b.dim + blockOffset (blockDim bs) r' := by
          unfold blockOffset
          have hset : Finset.Iio r'.succ =
              insert 0 ((Finset.Iio r').map ⟨Fin.succ, Fin.succ_injective _⟩) := by
            ext q
            simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            refine Fin.cases ?_ ?_ q
            · simp [Fin.succ_pos]
            · intro q'
              simp [Fin.succ_lt_succ_iff]
          rw [hset, Finset.sum_insert (by simp), Finset.sum_map]
          rfl
        rw [hoff, add_assoc]
        have hrw : realWeight (b :: bs) (b.dim + (blockOffset (blockDim bs) r' + i.val)) =
            realWeight bs (blockOffset (blockDim bs) r' + i.val) := by
          cases b with
          | one _ e =>
            simp only [realWeight, realSlots, WeilBlock.dim, List.flatMap_cons, List.singleton_append]
            rw [Nat.add_comm 1]
            rfl
          | two k _ =>
            simp only [realWeight, realSlots, WeilBlock.dim, List.flatMap_cons, List.cons_append,
              List.nil_append]
            rw [show 2 + (blockOffset (blockDim bs) r' + i.val) =
              (blockOffset (blockDim bs) r' + i.val) + 1 + 1 by omega]
            rfl
        rw [hrw]
        exact ih r' i
  exact hgen A r i

theorem embedPS_sign {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (f : IndSmooth n A hdim) {u : GL (Fin n) ℝ} {s : Fin n → ℝ}
    (hu : u ∈ Ksub n) (hs : (u : MatG n) = Matrix.diagonal s) (g : GL (Fin n) ℝ) :
    embedPS A hdim f (u * g) = (∏ a : Fin n, (s a : ℂ) ^ realWeight A a.val) * embedPS A hdim f g := by
  have hs2 : ∀ a : Fin n, s a * s a = 1 := fun a => by
    have h := congrFun (congrFun (show (u : MatG n)ᵀ * (u : MatG n) = 1 from hu) a) a
    rw [hs, diagonal_transpose, diagonal_mul_diagonal] at h
    simpa using h
  have huP_mem : u ∈ Psub (blockDim A) (sum_blockDim hdim) := by
    intro a b hab
    have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    rw [hs, Matrix.diagonal_apply_ne _ hne]
  let uP : Psub (blockDim A) (sum_blockDim hdim) := ⟨u, huP_mem⟩
  set M := leviProj (sum_blockDim hdim) uP
  rw [embedPS_apply, show u * g = (uP : GL (Fin n) ℝ) * g from rfl, f.equiv uP g,
    modCharP_eq_one_of_mem_Ksub (sum_blockDim hdim) hu, Real.sqrt_one, Complex.ofReal_one, one_smul,
    evalOne_sigmaM]
  have hs_ne : ∀ a : Fin n, s a ≠ 0 := fun a h0 => by have := hs2 a; simp [h0] at this
  have hs_abs : ∀ a : Fin n, |s a| = 1 := fun a => by
    have := sq_abs (s a); nlinarith [hs2 a, abs_nonneg (s a)]
  have hs_sgn : ∀ a : Fin n, sgnR (s a) = s a := fun a => by
    rw [sgnR_eq_abs_div (hs_ne a), hs_abs a, one_div]
    exact inv_eq_of_mul_eq_one_right (hs2 a)
  have hM_one : ∀ r : OneIdx A,
      leviOne M r = s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r.1, Fin.cast r.2.symm 0⟩) := by
    intro r
    unfold leviOne
    rw [castGL_entry]
    change (u : MatG n) _ _ = _
    rw [hs, Matrix.diagonal_apply_eq]
  have hM_two : ∀ i : TwoIdx A,
      ((leviTwo M i : RealG 2) : RM 2) =
        Matrix.diagonal ![s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 0⟩),
          s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩)] := by
    intro i
    ext p q
    unfold leviTwo
    rw [castGL_entry]
    change (u : MatG n) _ _ = _
    rw [hs]
    fin_cases p <;> fin_cases q <;> simp
  have hdet_two : ∀ i : TwoIdx A, |matDet (leviTwo M i)| = 1 := by
    intro i
    rw [matDet_eq, hM_two i]
    simp [abs_mul, hs_abs]
  have hrow_two : ∀ i : TwoIdx A, ∀ b : Bool,
      rowDen b (leviTwo M i) =
        (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) : ℂ) ∧
      rowRat b (leviTwo M i) = 1 := by
    intro i b
    have h10 : ((leviTwo M i : RealG 2) : RM 2) 1 0 = 0 := by rw [hM_two i]; simp
    have h11 : ((leviTwo M i : RealG 2) : RM 2) 1 1 =
        s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) := by
      rw [hM_two i]; simp
    have hne : (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hs_ne _)
    cases b
    · simp [rowDen, rowRat, h10, h11, div_self hne]
    · simp [rowDen, rowRat, h10, h11, div_self hne]
  have hdet_prod : (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [hdet_two i, Real.one_rpow, Complex.ofReal_one]
  rw [hdet_prod, mul_one]
  have hsum : (∑ σ : SignChoice A,
      (∏ i : TwoIdx A, ((rowDen (σ i) (leviTwo M i)) ^ (twoWeight A i))⁻¹) *
        (f g).toFun σ (fun i => rowRat (σ i) (leviTwo M i))) =
      (∏ i : TwoIdx A,
        (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) : ℂ) ^
          (twoWeight A i)) *
        embedPS A hdim f g := by
    rw [embedPS_apply, evalOne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hr1 : (fun i : TwoIdx A => rowRat (σ i) (leviTwo M i)) = fun _ => 1 :=
      funext fun i => (hrow_two i (σ i)).2
    rw [hr1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hrow_two i (σ i)).1, ← inv_pow]
    congr 1
    have hsq : (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) : ℂ) *
        (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) : ℂ) = 1 := by
      exact_mod_cast hs2 _
    exact inv_eq_of_mul_eq_one_right hsq
  rw [hsum, ← mul_assoc]
  congr 1
  rw [← (blockEquiv (blockDim A) (sum_blockDim hdim)).prod_comp, Fintype.prod_sigma]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun r : Fin A.length => blockDim A r = 1)
    (fun r : Fin A.length => ∏ j : Fin (blockDim A r),
      (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j⟩) : ℂ) ^
        realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, j⟩).val)).symm
  rw [hsplit]
  have hfilt2 : Finset.univ.filter (fun r : Fin A.length => ¬ blockDim A r = 1) =
      Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases blockDim_eq_one_or_two A r with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [hfilt2,
    Finset.prod_subtype (p := fun r : Fin A.length => blockDim A r = 1)
      (Finset.univ.filter (fun r : Fin A.length => blockDim A r = 1)) (fun r => by simp),
    Finset.prod_subtype (p := fun r : Fin A.length => blockDim A r = 2)
      (Finset.univ.filter (fun r : Fin A.length => blockDim A r = 2)) (fun r => by simp)]
  congr 1
  · unfold oneChar
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hM_one r, hs_sgn]
    have hprod1 : (∏ j : Fin (blockDim A r.1),
        (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r.1, j⟩) : ℂ) ^
          realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r.1, j⟩).val) =
        (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r.1, Fin.cast r.2.symm 0⟩) : ℂ) ^
          realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r.1, Fin.cast r.2.symm 0⟩).val := by
      rw [← Equiv.prod_comp (finCongr r.2.symm), Fin.prod_univ_one]; rfl
    rw [hprod1, realWeight_blockEquiv A hdim]
    have hd : (A.get r.1).dim = 1 := r.2
    cases h : A.get r.1 with
    | one _ e => unfold blockSign; rw [h]
    | two _ _ => rw [h] at hd; simp [WeilBlock.dim] at hd
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hprod2 : (∏ j : Fin (blockDim A i.1),
        (s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, j⟩) : ℂ) ^
          realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, j⟩).val) =
        ((s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 0⟩) : ℂ) ^
          realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 0⟩).val) *
        ((s (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩) : ℂ) ^
          realWeight A (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨i.1, Fin.cast i.2.symm 1⟩).val) := by
      rw [← Equiv.prod_comp (finCongr i.2.symm), Fin.prod_univ_two]; rfl
    rw [hprod2, realWeight_blockEquiv A hdim, realWeight_blockEquiv A hdim]
    have hd : (A.get i.1).dim = 2 := i.2
    cases h : A.get i.1 with
    | one _ _ => rw [h] at hd; simp [WeilBlock.dim] at hd
    | two k _ =>
      have hk : twoWeight A i = k := by unfold twoWeight blockWeight; rw [h]
      rw [hk]
      simp

theorem circle_integral_eq_zero_of_cauchy {k : ℕ} (hk : 2 ≤ k) {fPlus fMinus : ℂ → ℂ}
    (hcP : ContinuousOn fPlus (Metric.closedBall 0 1))
    (_hcM : ContinuousOn fMinus (Metric.closedBall 0 1))
    (hciP : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • fPlus z) = fPlus w)
    (hciM : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • fMinus z) = fMinus w)
    (hcauchyM : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k - 1) * fMinus η / (1 - w * η)) = 0)
    (hrel0 : ∀ θ : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * fPlus (Complex.exp (2 * Complex.I * (θ : ℂ))) +
      Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) * fMinus (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) = 0) :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, fPlus w = 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1, fMinus w = 0) := by
  have hrel : ∀ φ : ℝ, fPlus (Complex.exp ((φ : ℂ) * Complex.I)) =
      -Complex.exp (-(k : ℂ) * ((φ : ℂ) * Complex.I)) *
        fMinus (Complex.exp (-((φ : ℂ) * Complex.I))) := by
    intro φ
    have h := hrel0 (φ / 2)
    have h1 : 2 * Complex.I * ((φ / 2 : ℝ) : ℂ) = (φ : ℂ) * Complex.I := by push_cast; ring
    rw [h1] at h
    have hmul := congrArg (fun z : ℂ => Complex.exp (-(Complex.I * (k : ℂ) * ((φ / 2 : ℝ) : ℂ))) * z) h
    simp only [mul_zero, mul_add, ← mul_assoc, ← Complex.exp_add] at hmul
    have ha : -(Complex.I * (k : ℂ) * ((φ / 2 : ℝ) : ℂ)) + Complex.I * (k : ℂ) * ((φ / 2 : ℝ) : ℂ) = 0 := by ring
    have hb : -(Complex.I * (k : ℂ) * ((φ / 2 : ℝ) : ℂ)) + -(Complex.I * (k : ℂ) * ((φ / 2 : ℝ) : ℂ)) =
        -(k : ℂ) * ((φ : ℂ) * Complex.I) := by push_cast; ring
    rw [ha, hb, Complex.exp_zero, one_mul] at hmul
    simpa [neg_mul] using eq_neg_of_add_eq_zero_left hmul
  have hfPlus0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, fPlus w = 0 := by
    intro w hw
    have hci := hciP w hw
    have hci_eq : (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • fPlus z) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.I * Complex.exp ((φ : ℂ) * Complex.I) *
            (Complex.exp ((φ : ℂ) * Complex.I) - w)⁻¹ *
            fPlus (Complex.exp ((φ : ℂ) * Complex.I)) := by
      unfold circleIntegral
      refine intervalIntegral.integral_congr fun φ _ => ?_
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, deriv_circleMap, smul_eq_mul]
      ring
    have hzero : (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • fPlus z) = 0 := by
      rw [hci_eq]
      let H : ℂ → ℂ := fun η => η ^ (k - 1) * fMinus η / (1 - w * η)
      have hflip : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.I * Complex.exp ((φ : ℂ) * Complex.I) *
            (Complex.exp ((φ : ℂ) * Complex.I) - w)⁻¹ *
            fPlus (Complex.exp ((φ : ℂ) * Complex.I))) =
          -(∮ η in C((0 : ℂ), (1 : ℝ)), H η) := by
        unfold circleIntegral
        rw [← intervalIntegral.integral_neg]
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun ψ : ℝ => -(deriv (circleMap 0 1) ψ • H (circleMap 0 1 ψ))) (2 * Real.pi)
          (a := 0) (b := 2 * Real.pi)
        simp only [sub_zero, sub_self] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun φ _ => ?_
        rw [hrel φ]
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, deriv_circleMap,
          smul_eq_mul, H]
        have hexp : Complex.exp (((2 * Real.pi - φ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((φ : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
          rw [h2pi, one_div, Complex.exp_neg]
        rw [hexp]
        set E : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
        have hEne : E ≠ 0 := Complex.exp_ne_zero _
        have hEinv : Complex.exp (-((φ : ℂ) * Complex.I)) = E⁻¹ := Complex.exp_neg _
        have hEk : Complex.exp (-(k : ℂ) * ((φ : ℂ) * Complex.I)) = (E ^ k)⁻¹ := by
          rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul]
        have h1wE : 1 - w * E⁻¹ = (E - w) * E⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ hEne]
        have hEk_split : (E ^ k)⁻¹ = E⁻¹ * E⁻¹ ^ (k - 1) := by
          rw [inv_pow, ← mul_inv, ← pow_succ', show k - 1 + 1 = k by omega]
        rw [hEinv, hEk, h1wE, div_eq_mul_inv, mul_inv, inv_inv, hEk_split]
        ring
      rw [hflip, hcauchyM w hw, neg_zero]
    rw [hzero, smul_zero] at hci
    exact hci.symm
  have hfPlus_cb : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, fPlus w = 0 :=
    eqOn_closedBall_of_ball hcP continuousOn_const hfPlus0
  have hfMinus_circle : ∀ φ : ℝ, fMinus (Complex.exp ((φ : ℂ) * Complex.I)) = 0 := by
    intro φ
    have h1 := hrel (-φ)
    have hnorm : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    rw [hfPlus_cb _ hnorm] at h1
    simp only [Complex.ofReal_neg, neg_mul, neg_neg] at h1
    have h2 : (-Complex.exp (-((k : ℂ) * (-((φ : ℂ) * Complex.I))))) *
        fMinus (Complex.exp ((φ : ℂ) * Complex.I)) = 0 := by
      simpa [neg_mul] using h1.symm
    have hne : -Complex.exp (-((k : ℂ) * (-((φ : ℂ) * Complex.I)))) ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp h2).resolve_left hne
  have hfMinus0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, fMinus w = 0 := by
    intro w hw
    have hci := hciM w hw
    have hzero : (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • fMinus z) = 0 := by
      unfold circleIntegral
      have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 1) φ • (circleMap 0 1 φ - w)⁻¹ • fMinus (circleMap 0 1 φ)) =
          ∫ _φ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ) :=
        intervalIntegral.integral_congr fun φ _ => by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, hfMinus_circle φ, smul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero, smul_zero] at hci
    exact hci.symm
  exact ⟨hfPlus0, hfMinus0⟩

theorem slice_cauchy_properties {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ}
    (hholo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hcont : ContinuousOn f (Metric.closedBall 0 1))
    {ζ : Fin m → ℂ} (hζ : ζ ∈ Metric.closedBall (0 : Fin m → ℂ) 1)
    {k : ℕ} (_hk : 2 ≤ k) :
    let g : ℂ → ℂ := fun u => f (Fin.snoc ζ u)
    ContinuousOn g (Metric.closedBall 0 1) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • g z) = g w) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1,
      (∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k - 1) * g η / (1 - w * η)) = 0) := by
  intro g
  have hsnoc_cont : Continuous fun p : (Fin m → ℂ) × ℂ => Fin.snoc (α := fun _ => ℂ) p.1 p.2 :=
    continuous_pi fun j =>
      Fin.lastCases (motive := fun j => Continuous fun p : (Fin m → ℂ) × ℂ => Fin.snoc (α := fun _ => ℂ) p.1 p.2 j)
        (by simp only [Fin.snoc_last]; exact continuous_snd)
        (fun i => by simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst) j
  have hsnoc_cb : ∀ (x : Fin m → ℂ), x ∈ Metric.closedBall (0 : Fin m → ℂ) 1 →
      ∀ (u : ℂ), u ∈ Metric.closedBall (0 : ℂ) 1 →
      Fin.snoc x u ∈ Metric.closedBall (0 : Fin (m + 1) → ℂ) 1 := by
    intro x hx u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hu
    · simpa using hx i
  have hsnoc_ball : ∀ (x : Fin m → ℂ), x ∈ Metric.ball (0 : Fin m → ℂ) 1 →
      ∀ (u : ℂ), u ∈ Metric.ball (0 : ℂ) 1 →
      Fin.snoc x u ∈ Metric.ball (0 : Fin (m + 1) → ℂ) 1 := by
    intro x hx u hu
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one] at hx ⊢
    rw [Metric.mem_ball, dist_zero_right] at hu
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hu
    · simpa using hx i
  have hg_cont : ContinuousOn g (Metric.closedBall 0 1) :=
    hcont.comp (hsnoc_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun u hu => hsnoc_cb ζ hζ u hu
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Fin (m + 1) → ℂ) 1).image_of_continuousOn hcont.norm).bddAbove
  have hM_bound : ∀ p ∈ Metric.closedBall (0 : Fin (m + 1) → ℂ) 1, ‖f p‖ ≤ max M 0 :=
    fun p hp => (hM ⟨p, hp, rfl⟩).trans (le_max_left M 0)
  let r : ℕ → ℝ := fun N => 1 - ((N : ℝ) + 2)⁻¹
  let ζN : ℕ → Fin m → ℂ := fun N => (r N : ℂ) • ζ
  have hr_mem : ∀ N : ℕ, 0 < r N ∧ r N < 1 := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hinv_pos : 0 < ((N : ℝ) + 2)⁻¹ := inv_pos.mpr hpos
    have hinv_lt : ((N : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hζN_ball : ∀ N : ℕ, ζN N ∈ Metric.ball (0 : Fin m → ℂ) 1 := by
    intro N
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hr_mem N).1.le]
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    exact (mul_le_of_le_one_right (hr_mem N).1.le hζ1).trans_lt (hr_mem N).2
  have hζN_tend : Tendsto ζN atTop (𝓝 ζ) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun N : ℕ => (r N : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    simpa [ζN] using h2.smul (tendsto_const_nhds (x := ζ))
  have hslice_holo : ∀ N : ℕ, DifferentiableOn ℂ (fun u => f (Fin.snoc (ζN N) u)) (Metric.ball 0 1) := by
    intro N
    have hmap : Differentiable ℂ (fun u : ℂ => Fin.snoc (α := fun _ => ℂ) (ζN N) u) := by
      intro u; rw [differentiableAt_pi]
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp
    exact hholo.comp hmap.differentiableOn fun u hu => hsnoc_ball (ζN N) (hζN_ball N) u hu
  have hslice_cont : ∀ N : ℕ, ContinuousOn (fun u => f (Fin.snoc (ζN N) u)) (Metric.closedBall 0 1) :=
    fun N => hcont.comp (hsnoc_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun u hu => hsnoc_cb (ζN N) (Metric.ball_subset_closedBall (hζN_ball N)) u hu
  have hpt_tend : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      Tendsto (fun N => f (Fin.snoc (ζN N) u)) atTop (𝓝 (g u)) := by
    intro u hu
    have ht : Tendsto (fun N => Fin.snoc (ζN N) u) atTop
        (𝓝[Metric.closedBall (0 : Fin (m + 1) → ℂ) 1] (Fin.snoc ζ u)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hsnoc_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hζN_tend)
        (Eventually.of_forall fun N => hsnoc_cb (ζN N) (Metric.ball_subset_closedBall (hζN_ball N)) u hu)
    exact (hcont _ (hsnoc_cb ζ hζ u hu)).tendsto.comp ht
  refine ⟨hg_cont, fun w hw => ?_, fun w hw => ?_⟩
  · have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hdist_pos : 0 < 1 - ‖w‖ := by linarith
    have hciN : ∀ N : ℕ,
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • f (Fin.snoc (ζN N) z)) =
          f (Fin.snoc (ζN N) w) := by
      intro N
      have hdc : DiffContOnCl ℂ (fun u => f (Fin.snoc (ζN N) u)) (Metric.ball 0 1) := by
        refine ⟨hslice_holo N, ?_⟩
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact hslice_cont N
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      rw [hdc.circleIntegral_sub_inv_smul hw, inv_smul_smul₀ h2pi_ne]
    have hlim_int : Tendsto (fun N : ℕ =>
        ∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • f (Fin.snoc (ζN N) z)) atTop
        (𝓝 (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • g z)) := by
      unfold circleIntegral
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 - ‖w‖)⁻¹ * max M 0) ?_ ?_ ?_ ?_
      · intro N
        have hc : Continuous fun φ : ℝ =>
            deriv (circleMap 0 1) φ • (circleMap 0 1 φ - w)⁻¹ • f (Fin.snoc (ζN N) (circleMap 0 1 φ)) := by
          have hcm : Continuous fun φ : ℝ => circleMap (0 : ℂ) 1 φ := continuous_circleMap 0 1
          have hne : ∀ φ : ℝ, circleMap (0 : ℂ) 1 φ - w ≠ 0 := fun φ h0 => by
            have h1 : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by simp [circleMap]
            rw [sub_eq_zero.mp h0] at h1; linarith
          have hcd : Continuous (deriv (circleMap (0 : ℂ) 1)) := by
            rw [show deriv (circleMap (0 : ℂ) 1) = fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I) * Complex.I from
              funext fun φ => by simp [deriv_circleMap, circleMap]]
            fun_prop
          refine hcd.smul ?_
          refine ((hcm.sub continuous_const).inv₀ hne).smul ?_
          exact (hslice_cont N).comp_continuous hcm fun φ => by
            rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap]
        exact hc.aestronglyMeasurable
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · intro N
        refine Eventually.of_forall fun φ => ?_
        have hcm1 : circleMap (0 : ℂ) 1 φ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap]
        have hderiv1 : ‖deriv (circleMap (0 : ℂ) 1) φ‖ = 1 := by simp [deriv_circleMap]
        have hsub_ge : 1 - ‖w‖ ≤ ‖circleMap (0 : ℂ) 1 φ - w‖ := by
          have := norm_sub_norm_le (circleMap (0 : ℂ) 1 φ) w
          have h1 : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by simp [circleMap]
          linarith
        rw [norm_smul, norm_smul, hderiv1, one_mul, norm_inv]
        exact mul_le_mul (inv_anti₀ hdist_pos hsub_ge)
          (hM_bound _ (hsnoc_cb (ζN N) (Metric.ball_subset_closedBall (hζN_ball N)) _ hcm1))
          (norm_nonneg _) (inv_nonneg.mpr hdist_pos.le)
      · refine Eventually.of_forall fun φ => ?_
        have hcm1 : circleMap (0 : ℂ) 1 φ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap]
        exact tendsto_const_nhds.smul (tendsto_const_nhds.smul (hpt_tend _ hcm1))
    have hlimL := (tendsto_const_nhds (x := (2 * Real.pi * Complex.I : ℂ)⁻¹)).smul hlim_int
    have hlimR := hpt_tend w (Metric.ball_subset_closedBall hw)
    have hlimL' : Tendsto (fun N => f (Fin.snoc (ζN N) w)) atTop
        (𝓝 ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
          (∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • g z))) :=
      hlimL.congr fun N => hciN N
    exact tendsto_nhds_unique hlimL' hlimR
  · have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hdist_pos : 0 < 1 - ‖w‖ := by linarith
    have hcauchyN : ∀ N : ℕ,
        (∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k - 1) * f (Fin.snoc (ζN N) η) / (1 - w * η)) = 0 := by
      intro N
      have h1w : ∀ η ∈ Metric.closedBall (0 : ℂ) 1, 1 - w * η ≠ 0 := by
        intro η hη h0
        have hη1 : ‖η‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hη
        have : ‖w * η‖ < 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg w) hη1).trans_lt hw1
        have : ‖w * η‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        linarith
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
        Set.countable_empty ?_ ?_
      · exact ((continuousOn_id.pow (k - 1)).mul (hslice_cont N)).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) h1w
      · intro η hη
        exact (((differentiableAt_id.pow (k - 1)).mul
          ((hslice_holo N).differentiableAt (Metric.isOpen_ball.mem_nhds hη.1))).div
          ((differentiableAt_const 1).sub ((differentiableAt_const w).mul differentiableAt_id))
          (h1w η (Metric.ball_subset_closedBall hη.1)))
    have hlim_int : Tendsto (fun N : ℕ =>
        ∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k - 1) * f (Fin.snoc (ζN N) η) / (1 - w * η)) atTop
        (𝓝 (∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k - 1) * g η / (1 - w * η))) := by
      unfold circleIntegral
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine tendsto_integral_of_dominated_convergence (fun _ => max M 0 / (1 - ‖w‖)) ?_ ?_ ?_ ?_
      · intro N
        have hc : Continuous fun φ : ℝ =>
            deriv (circleMap 0 1) φ •
              (circleMap 0 1 φ ^ (k - 1) * f (Fin.snoc (ζN N) (circleMap 0 1 φ)) /
                (1 - w * circleMap 0 1 φ)) := by
          have hcm : Continuous fun φ : ℝ => circleMap (0 : ℂ) 1 φ := continuous_circleMap 0 1
          have hne : ∀ φ : ℝ, 1 - w * circleMap (0 : ℂ) 1 φ ≠ 0 := fun φ h0 => by
            have h1 : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by simp [circleMap]
            have h2 : ‖w * circleMap (0 : ℂ) 1 φ‖ = ‖w‖ := by rw [norm_mul, h1, mul_one]
            have h3 : ‖w * circleMap (0 : ℂ) 1 φ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
            linarith
          have hcd : Continuous (deriv (circleMap (0 : ℂ) 1)) := by
            rw [show deriv (circleMap (0 : ℂ) 1) = fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I) * Complex.I from
              funext fun φ => by simp [deriv_circleMap, circleMap]]
            fun_prop
          refine hcd.smul ?_
          refine (((hcm.pow (k - 1)).mul ((hslice_cont N).comp_continuous hcm fun φ => by
            rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap])).div
            (continuous_const.sub (continuous_const.mul hcm)) hne)
        exact hc.aestronglyMeasurable
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · intro N
        refine Eventually.of_forall fun φ => ?_
        have hcm1 : circleMap (0 : ℂ) 1 φ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap]
        have hderiv1 : ‖deriv (circleMap (0 : ℂ) 1) φ‖ = 1 := by simp [deriv_circleMap]
        have hcm_norm : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by simp [circleMap]
        have hden_ge : 1 - ‖w‖ ≤ ‖1 - w * circleMap (0 : ℂ) 1 φ‖ := by
          have := norm_sub_norm_le (1 : ℂ) (w * circleMap (0 : ℂ) 1 φ)
          rw [norm_one, norm_mul, hcm_norm, mul_one] at this
          exact this
        rw [norm_smul, hderiv1, one_mul, norm_div, norm_mul, norm_pow, hcm_norm, one_pow, one_mul]
        exact div_le_div₀ (le_max_right M 0)
          (hM_bound _ (hsnoc_cb (ζN N) (Metric.ball_subset_closedBall (hζN_ball N)) _ hcm1))
          hdist_pos hden_ge
      · refine Eventually.of_forall fun φ => ?_
        have hcm1 : circleMap (0 : ℂ) 1 φ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap]
        exact tendsto_const_nhds.smul
          (((tendsto_const_nhds.mul (hpt_tend _ hcm1)).div_const _))
    have hlim0 : Tendsto (fun N : ℕ =>
        ∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k - 1) * f (Fin.snoc (ζN N) η) / (1 - w * η)) atTop (𝓝 0) := by
      simp_rw [hcauchyN]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_int hlim0

def sgnBoolC (b : Bool) : ℂ := if b then 1 else -1

theorem polydisk_rot_eq_zero :
    ∀ (m : ℕ) (k : Fin m → ℕ) (_hk : ∀ i, 2 ≤ k i)
      (F : (Fin m → Bool) → (Fin m → ℂ) → ℂ)
      (_hholo : ∀ s, DifferentiableOn ℂ (F s) (Metric.ball 0 1))
      (_hcont : ∀ s, ContinuousOn (F s) (Metric.closedBall 0 1))
      (_hzero : ∀ θ : Fin m → ℝ,
        ∑ s : Fin m → Bool,
          (∏ i : Fin m, Complex.exp (sgnBoolC (s i) * Complex.I * (k i : ℂ) * (θ i : ℂ))) *
            F s (fun i => Complex.exp (sgnBoolC (s i) * 2 * Complex.I * (θ i : ℂ))) = 0),
      ∀ s : Fin m → Bool, ∀ w ∈ Metric.ball (0 : Fin m → ℂ) 1, F s w = 0
  | 0, k, _, F, _, _, hzero, s, w, _ => by
    have h := hzero Fin.elim0
    rw [Fintype.sum_unique] at h
    have hs : s = @default (Fin 0 → Bool) Unique.instInhabited := Subsingleton.elim _ _
    have hw : w = (fun i : Fin 0 => Complex.exp (sgnBoolC ((@default (Fin 0 → Bool) Unique.instInhabited) i) * 2 * Complex.I * ((Fin.elim0 i : ℝ) : ℂ))) :=
      Subsingleton.elim _ _
    rw [hs, hw]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] using h
  | m + 1, k, hk, F, hholo, hcont, hzero, s, w, hw => by
    let k' : Fin m → ℕ := fun i => k i.castSucc
    have hk' : ∀ i : Fin m, 2 ≤ k' i := fun i => hk i.castSucc
    have hstep : ∀ (θ' : Fin m → ℝ) (b : Bool) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        ∑ s' : Fin m → Bool,
          (∏ i : Fin m, Complex.exp (sgnBoolC (s' i) * Complex.I * (k' i : ℂ) * (θ' i : ℂ))) *
            F (Fin.snoc s' b)
              (Fin.snoc (fun i => Complex.exp (sgnBoolC (s' i) * 2 * Complex.I * (θ' i : ℂ))) z) = 0 := by
      intro θ' b z hz
      let coef : (Fin m → Bool) → ℂ := fun s' =>
        ∏ i : Fin m, Complex.exp (sgnBoolC (s' i) * Complex.I * (k' i : ℂ) * (θ' i : ℂ))
      let ζs : (Fin m → Bool) → (Fin m → ℂ) := fun s' i =>
        Complex.exp (sgnBoolC (s' i) * 2 * Complex.I * (θ' i : ℂ))
      have hζs_cb : ∀ s' : Fin m → Bool, ζs s' ∈ Metric.closedBall (0 : Fin m → ℂ) 1 := by
        intro s'
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        cases hsi : s' i
        · have heq : sgnBoolC false * 2 * Complex.I * (θ' i : ℂ) = (((-(2 * θ' i) : ℝ) : ℂ) * Complex.I) := by
            simp [sgnBoolC]; ring
          simp only [ζs, hsi, heq, Complex.norm_exp_ofReal_mul_I, le_refl]
        · have heq : sgnBoolC true * 2 * Complex.I * (θ' i : ℂ) = (((2 * θ' i : ℝ) : ℂ) * Complex.I) := by
            simp [sgnBoolC]; ring
          simp only [ζs, hsi, heq, Complex.norm_exp_ofReal_mul_I, le_refl]
      let G : Bool → ℂ → ℂ := fun b₀ u =>
        ∑ s' : Fin m → Bool, coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') u)
      have hG_props : ∀ b₀ : Bool,
          ContinuousOn (G b₀) (Metric.closedBall 0 1) ∧
          (∀ u ∈ Metric.ball (0 : ℂ) 1,
            (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ y in C((0 : ℂ), (1 : ℝ)), (y - u)⁻¹ • G b₀ y) = G b₀ u) ∧
          (∀ u ∈ Metric.ball (0 : ℂ) 1,
            (∮ η in C((0 : ℂ), (1 : ℝ)), η ^ (k (Fin.last m) - 1) * G b₀ η / (1 - u * η)) = 0) := by
        intro b₀
        have hslice := fun s' => slice_cauchy_properties (hholo (Fin.snoc s' b₀))
          (hcont (Fin.snoc s' b₀)) (hζs_cb s') (hk (Fin.last m))
        refine ⟨continuousOn_finsetSum _ fun s' _ => continuousOn_const.mul (hslice s').1,
          fun u hu => ?_, fun u hu => ?_⟩
        · have hint : ∀ s' : Fin m → Bool,
              IntervalIntegrable (fun φ : ℝ => deriv (circleMap (0 : ℂ) 1) φ •
                (circleMap (0 : ℂ) 1 φ - u)⁻¹ • (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))))
                volume 0 (2 * Real.pi) := by
            intro s'
            have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
            have hcm : Continuous fun φ : ℝ => circleMap (0 : ℂ) 1 φ := continuous_circleMap 0 1
            have hne : ∀ φ : ℝ, circleMap (0 : ℂ) 1 φ - u ≠ 0 := fun φ h0 => by
              have h1 : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by simp [circleMap]
              rw [sub_eq_zero.mp h0] at h1; linarith
            have hcd : Continuous (deriv (circleMap (0 : ℂ) 1)) := by
              rw [show deriv (circleMap (0 : ℂ) 1) = fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I) * Complex.I from
                funext fun φ => by simp [deriv_circleMap, circleMap]]
              fun_prop
            have hc : Continuous fun φ : ℝ => deriv (circleMap (0 : ℂ) 1) φ •
                (circleMap (0 : ℂ) 1 φ - u)⁻¹ • (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))) :=
              hcd.smul
                (((hcm.sub continuous_const).inv₀ hne).smul
                  (continuous_const.mul ((hslice s').1.comp_continuous hcm fun φ => by
                    rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap])))
            exact hc.intervalIntegrable _ _
          have hsum_int : (∮ y in C((0 : ℂ), (1 : ℝ)), (y - u)⁻¹ • G b₀ y) =
              ∑ s' : Fin m → Bool, coef s' *
                (∮ y in C((0 : ℂ), (1 : ℝ)), (y - u)⁻¹ • F (Fin.snoc s' b₀) (Fin.snoc (ζs s') y)) := by
            unfold circleIntegral
            have hrew : (fun φ : ℝ => deriv (circleMap (0 : ℂ) 1) φ • (circleMap (0 : ℂ) 1 φ - u)⁻¹ •
                G b₀ (circleMap (0 : ℂ) 1 φ)) =
                fun φ => ∑ s' : Fin m → Bool, deriv (circleMap (0 : ℂ) 1) φ •
                  (circleMap (0 : ℂ) 1 φ - u)⁻¹ •
                    (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))) := by
              funext φ; simp only [G, Finset.smul_sum]
            rw [hrew, intervalIntegral.integral_finsetSum (fun s' _ => hint s')]
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun φ _ => ?_
            simp only [smul_eq_mul]; ring
          rw [hsum_int, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s' _ => ?_
          have hci := (hslice s').2.1 u hu
          dsimp only at hci
          rw [← hci]
          simp only [smul_eq_mul]
          ring
        · have hint : ∀ s' : Fin m → Bool,
              IntervalIntegrable (fun φ : ℝ => deriv (circleMap (0 : ℂ) 1) φ •
                (circleMap (0 : ℂ) 1 φ ^ (k (Fin.last m) - 1) *
                  (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))) /
                  (1 - u * circleMap (0 : ℂ) 1 φ))) volume 0 (2 * Real.pi) := by
            intro s'
            have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
            have hcm : Continuous fun φ : ℝ => circleMap (0 : ℂ) 1 φ := continuous_circleMap 0 1
            have hne : ∀ φ : ℝ, 1 - u * circleMap (0 : ℂ) 1 φ ≠ 0 := fun φ h0 => by
              have h1 : ‖circleMap (0 : ℂ) 1 φ‖ = 1 := by simp [circleMap]
              have h2 : ‖u * circleMap (0 : ℂ) 1 φ‖ = ‖u‖ := by rw [norm_mul, h1, mul_one]
              have h3 : ‖u * circleMap (0 : ℂ) 1 φ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
              linarith
            have hcd : Continuous (deriv (circleMap (0 : ℂ) 1)) := by
              rw [show deriv (circleMap (0 : ℂ) 1) = fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I) * Complex.I from
                funext fun φ => by simp [deriv_circleMap, circleMap]]
              fun_prop
            have hc : Continuous fun φ : ℝ => deriv (circleMap (0 : ℂ) 1) φ •
                (circleMap (0 : ℂ) 1 φ ^ (k (Fin.last m) - 1) *
                  (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))) /
                  (1 - u * circleMap (0 : ℂ) 1 φ)) :=
              hcd.smul
                (((hcm.pow _).mul (continuous_const.mul ((hslice s').1.comp_continuous hcm fun φ => by
                  rw [Metric.mem_closedBall, dist_zero_right]; simp [circleMap]))).div
                  (continuous_const.sub (continuous_const.mul hcm)) hne)
            exact hc.intervalIntegrable _ _
          unfold circleIntegral
          have hrew : (fun φ : ℝ => deriv (circleMap (0 : ℂ) 1) φ •
              (circleMap (0 : ℂ) 1 φ ^ (k (Fin.last m) - 1) * G b₀ (circleMap (0 : ℂ) 1 φ) /
                (1 - u * circleMap (0 : ℂ) 1 φ))) =
              fun φ => ∑ s' : Fin m → Bool, deriv (circleMap (0 : ℂ) 1) φ •
                (circleMap (0 : ℂ) 1 φ ^ (k (Fin.last m) - 1) *
                  (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))) /
                  (1 - u * circleMap (0 : ℂ) 1 φ)) := by
            funext φ
            simp only [G, Finset.mul_sum, Finset.sum_div, Finset.smul_sum]
          rw [hrew, intervalIntegral.integral_finsetSum (fun s' _ => hint s')]
          refine Finset.sum_eq_zero fun s' _ => ?_
          have hfac : (∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap (0 : ℂ) 1) φ •
              (circleMap (0 : ℂ) 1 φ ^ (k (Fin.last m) - 1) *
                (coef s' * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') (circleMap 0 1 φ))) /
                (1 - u * circleMap (0 : ℂ) 1 φ))) =
              coef s' * (∮ η in C((0 : ℂ), (1 : ℝ)),
                η ^ (k (Fin.last m) - 1) * F (Fin.snoc s' b₀) (Fin.snoc (ζs s') η) / (1 - u * η)) := by
            unfold circleIntegral
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun φ _ => ?_
            simp only [smul_eq_mul]; ring
          rw [hfac, (hslice s').2.2 u hu, mul_zero]
      have hrel_G : ∀ θm : ℝ,
          Complex.exp (Complex.I * (k (Fin.last m) : ℂ) * (θm : ℂ)) *
            G true (Complex.exp (2 * Complex.I * (θm : ℂ))) +
          Complex.exp (-(Complex.I * (k (Fin.last m) : ℂ) * (θm : ℂ))) *
            G false (Complex.exp (-(2 * Complex.I * (θm : ℂ)))) = 0 := by
        intro θm
        let θ : Fin (m + 1) → ℝ := Fin.snoc θ' θm
        have h := hzero θ
        let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun s => (Fin.init s, s (Fin.last m))
            left_inv := fun p => Prod.ext (by funext i; simp [Fin.init]) (by simp)
            right_inv := fun s => by
              funext j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · simp
              · simp [Fin.init] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool] at h
        have hterm : ∀ b₀ : Bool,
            (∑ s' : Fin m → Bool,
              (∏ i : Fin (m + 1), Complex.exp (sgnBoolC (e (s', b₀) i) * Complex.I * (k i : ℂ) *
                (θ i : ℂ))) *
                F (e (s', b₀)) (fun i => Complex.exp (sgnBoolC (e (s', b₀) i) * 2 * Complex.I *
                  (θ i : ℂ)))) =
            Complex.exp (sgnBoolC b₀ * Complex.I * (k (Fin.last m) : ℂ) * (θm : ℂ)) *
              G b₀ (Complex.exp (sgnBoolC b₀ * 2 * Complex.I * (θm : ℂ))) := by
          intro b₀
          simp only [G, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Fin.prod_univ_castSucc]
          have hsnoc_w : (fun i : Fin (m + 1) =>
              Complex.exp (sgnBoolC (Fin.snoc (α := fun _ => Bool) s' b₀ i) * 2 * Complex.I * (θ i : ℂ))) =
              Fin.snoc (ζs s') (Complex.exp (sgnBoolC b₀ * 2 * Complex.I * (θm : ℂ))) := by
            funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [θ]
            · simp [ζs, θ]
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, hsnoc_w, coef, k', θ]
          ring
        rw [hterm true, hterm false] at h
        simpa [sgnBoolC] using h
      have hres := circle_integral_eq_zero_of_cauchy (hk (Fin.last m))
        (hG_props true).1 (hG_props false).1 (hG_props true).2.1 (hG_props false).2.1
        (hG_props false).2.2 hrel_G
      cases b
      · exact hres.2 z hz
      · exact hres.1 z hz
    have hwl : w (Fin.last m) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (pi_norm_lt_iff zero_lt_one).mp (by simpa [Metric.mem_ball, dist_zero_right] using hw) (Fin.last m)
    have hwi : Fin.init w ∈ Metric.ball (0 : Fin m → ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro i
      exact (pi_norm_lt_iff zero_lt_one).mp (by simpa [Metric.mem_ball, dist_zero_right] using hw) i.castSucc
    let F' : (Fin m → Bool) → (Fin m → ℂ) → ℂ :=
      fun s' w' => F (Fin.snoc s' (s (Fin.last m))) (Fin.snoc w' (w (Fin.last m)))
    have hF'_holo : ∀ s' : Fin m → Bool, DifferentiableOn ℂ (F' s') (Metric.ball 0 1) := by
      intro s'
      have hmap : Differentiable ℂ (fun w' : Fin m → ℂ => Fin.snoc (α := fun _ => ℂ) w' (w (Fin.last m))) := by
        intro w'; rw [differentiableAt_pi]
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp
        · simp only [Fin.snoc_castSucc]
          exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiableAt
      refine (hholo (Fin.snoc s' (s (Fin.last m)))).comp hmap.differentiableOn fun w' hw' => ?_
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one] at hw' ⊢
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [Metric.mem_ball, dist_zero_right] using hwl
      · simpa using hw' i
    have hF'_cont : ∀ s' : Fin m → Bool, ContinuousOn (F' s') (Metric.closedBall 0 1) := by
      intro s'
      have hmap : Continuous (fun w' : Fin m → ℂ => Fin.snoc (α := fun _ => ℂ) w' (w (Fin.last m))) :=
        continuous_pi fun j =>
          Fin.lastCases (motive := fun j => Continuous fun w' : Fin m → ℂ => Fin.snoc (α := fun _ => ℂ) w' (w (Fin.last m)) j)
            (by simpa using continuous_const)
            (fun i => by simpa using continuous_apply i) j
      refine (hcont (Fin.snoc s' (s (Fin.last m)))).comp hmap.continuousOn fun w' hw' => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hw' ⊢
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have := Metric.ball_subset_closedBall hwl
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      · simpa using hw' i
    have hih := polydisk_rot_eq_zero m k' hk' F' hF'_holo hF'_cont
      (fun θ' => hstep θ' (s (Fin.last m)) (w (Fin.last m)) hwl) (Fin.init s) (Fin.init w) hwi
    have hs_eq : Fin.snoc (Fin.init s) (s (Fin.last m)) = s := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp [Fin.init]
    have hw_eq : Fin.snoc (Fin.init w) (w (Fin.last m)) = w := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp [Fin.init]
    simpa only [F', hs_eq, hw_eq] using hih

theorem evalOne_sigmaM_injective {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) {F : SmoothLevi A}
    (hzero : ∀ M : LeviG (blockDim A), evalOne A (sigmaM A M F) = 0) : F = 0 := by
  let e : TwoIdx A ≃ Fin (Fintype.card (TwoIdx A)) := Fintype.equivFin (TwoIdx A)
  let m : ℕ := Fintype.card (TwoIdx A)
  let k : Fin m → ℕ := fun j => twoWeight A (e.symm j)
  have hk : ∀ j : Fin m, 2 ≤ k j := fun j => twoWeight_ge_two hwt (e.symm j)
  let hreidx_lin : (Fin m → ℂ) →L[ℂ] PolyVar A :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (e i)
  let Φ : (Fin m → Bool) → (Fin m → ℂ) → ℂ :=
    fun s w => F.toFun (fun i => s (e i)) (hreidx_lin w)
  have hreidx_ball : MapsTo hreidx_lin (Metric.ball 0 1) (Metric.ball (0 : PolyVar A) 1) := by
    intro w hw
    rw [mem_ball_polyVar_iff]
    intro i
    simp only [hreidx_lin, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    exact (pi_norm_lt_iff zero_lt_one).mp (by simpa [Metric.mem_ball, dist_zero_right] using hw) (e i)
  have hreidx_cb : MapsTo hreidx_lin (Metric.closedBall 0 1) (Metric.closedBall (0 : PolyVar A) 1) := by
    intro w hw
    rw [mem_closedBall_polyVar_iff]
    intro i
    simp only [hreidx_lin, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) (e i)
  have hΦ_holo : ∀ s : Fin m → Bool, DifferentiableOn ℂ (Φ s) (Metric.ball 0 1) :=
    fun s => (F.holo (fun i => s (e i))).comp hreidx_lin.differentiable.differentiableOn hreidx_ball
  have hΦ_cont : ∀ s : Fin m → Bool, ContinuousOn (Φ s) (Metric.closedBall 0 1) :=
    fun s => (F.smooth (fun i => s (e i))).continuousOn.comp hreidx_lin.continuous.continuousOn hreidx_cb
  have hΦ_zero : ∀ θ : Fin m → ℝ,
      ∑ s : Fin m → Bool,
        (∏ j : Fin m, Complex.exp (sgnBoolC (s j) * Complex.I * (k j : ℂ) * (θ j : ℂ))) *
          Φ s (fun j => Complex.exp (sgnBoolC (s j) * 2 * Complex.I * (θ j : ℂ))) = 0 := by
    intro θ
    let M : LeviG (blockDim A) := fun r =>
      if h2 : blockDim A r = 2 then (castGL h2).symm (discRot2 (θ (e ⟨r, h2⟩))) else 1
    have hM_one : ∀ r : OneIdx A, leviOne M r = 1 := by
      intro r
      have hne : blockDim A r.1 ≠ 2 := by rw [r.2]; decide
      have hMr : M r.1 = 1 := dite_eq_right hne
      unfold leviOne
      rw [hMr, map_one]
      simp
    have hM_two : ∀ i : TwoIdx A, leviTwo M i = discRot2 (θ (e i)) := by
      intro i
      unfold leviTwo
      simp only [M, i.2, ↓reduceDIte, MulEquiv.apply_symm_apply]
    have hone : oneChar A M = 1 := by
      unfold oneChar
      refine Finset.prod_eq_one fun r _ => by rw [hM_one r, sgnR_one, Complex.ofReal_one, one_pow]
    have hdet : (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [hM_two i, matDet_rot2, abs_one, Real.one_rpow, Complex.ofReal_one]
    have hrow_rot : ∀ (b : Bool) (φ : ℝ) (k₀ : ℕ),
        ((rowDen b (discRot2 φ)) ^ k₀)⁻¹ = Complex.exp (sgnBoolC b * Complex.I * (k₀ : ℂ) * (φ : ℂ)) ∧
        rowRat b (discRot2 φ) = Complex.exp (sgnBoolC b * 2 * Complex.I * (φ : ℂ)) := by
      intro b φ k₀
      have h10 : ((discRot2 φ : RealG 2) : RM 2) 1 0 = Real.sin φ := by simp [discRot2, discRot2Mat]
      have h11 : ((discRot2 φ : RealG 2) : RM 2) 1 1 = Real.cos φ := by simp [discRot2, discRot2Mat]
      have hp : (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) = Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]; ring
      have hm : (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
        have h := congrArg (starRingEnd ℂ) hp
        rw [← Complex.exp_conj] at h
        simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul,
          ← sub_eq_add_neg] using h
      cases b
      · simp only [rowDen, rowRat, Bool.false_eq_true, ↓reduceIte, h10, h11, hp, hm, sgnBoolC]
        constructor
        · rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
        · rw [← Complex.exp_sub]; congr 1; ring
      · simp only [rowDen, rowRat, ↓reduceIte, h10, h11, hp, hm, sgnBoolC]
        constructor
        · rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
        · rw [← Complex.exp_sub]; congr 1; ring
    have hM := hzero M
    rw [evalOne_sigmaM, hone, hdet, one_mul, one_mul] at hM
    let eS : (Fin m → Bool) ≃ SignChoice A := Equiv.arrowCongr e.symm (Equiv.refl Bool)
    rw [← Equiv.sum_comp eS] at hM
    rw [← hM]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    · rw [← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [eS, Equiv.arrowCongr_apply, Equiv.symm_symm, hM_two i, k, Equiv.symm_apply_apply]
      exact (hrow_rot (s (e i)) (θ (e i)) (twoWeight A i)).1.symm
    · simp only [Φ, eS, Equiv.arrowCongr_apply, Equiv.symm_symm]
      congr 1
      funext i
      simp only [hreidx_lin, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, hM_two i]
      exact (hrow_rot (s (e i)) (θ (e i)) (twoWeight A i)).2.symm
  have hΦ0 := polydisk_rot_eq_zero m k hk Φ hΦ_holo hΦ_cont hΦ_zero
  ext s w hw
  have hwe : (fun j : Fin m => w (e.symm j)) ∈ Metric.ball (0 : Fin m → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro j
    exact mem_ball_polyVar_iff.mp hw (e.symm j)
  have h0 := hΦ0 (fun j => s (e.symm j)) (fun j => w (e.symm j)) hwe
  have hs_eq : (fun i : TwoIdx A => s (e.symm (e i))) = s := funext fun i => by simp
  have hw_eq : hreidx_lin (fun j : Fin m => w (e.symm j)) = w := funext fun i => by
    simp [hreidx_lin]
  dsimp only [Φ] at h0
  rw [hs_eq, hw_eq] at h0
  exact h0

theorem embedPS_injective {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    Function.Injective (embedPS A hdim) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply IndSmooth.ext
  intro g
  rw [IndSmooth.zero_apply]
  refine evalOne_sigmaM_injective hwt fun M => ?_
  let p : Psub (blockDim A) (sum_blockDim hdim) :=
    ⟨blockDiagGL (sum_blockDim hdim) M, blockDiagGL_mem_Psub (sum_blockDim hdim) M⟩
  have h1 := congrFun hf ((p : GL (Fin n) ℝ) * g)
  rw [Pi.zero_apply, embedPS_apply, f.equiv p g, evalOne_smul, leviProj_blockDiagGL] at h1
  have hpos : (Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (modCharP_pos (sum_blockDim hdim) p)).ne'
  exact (mul_eq_zero.mp h1).resolve_left hpos

theorem casR_embedPS {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (f : IndSmooth n A hdim) {k : ℕ} (hk : 1 ≤ k) :
    casR k (embedPS A hdim f) =
      hcScalar n k (↑(A.flatMap WeilBlock.weights)) • embedPS A hdim f := by
  rw [← map_nuPaired_eq_weights A hdim]
  exact casR_eq_hcScalar_smul (nuPaired A hdim) (embedPS_smooth A hdim f)
    (fun b hb g => embedPS_B hexp f hb g) hk

end PrincipalSeriesEmbed

section PureTensorCompat

theorem blockOneVal_of_eq {A : List WeilBlock} (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (r : OneIdx A) {t : ℂ} {e : Bool} (h : A.get r.1 = .one t e) :
    blockOneVal v r = cast (by rw [h]; rfl) (v r.1) := by
  unfold blockOneVal
  split
  · rename_i _ _ y _ hget hheq
    cases hget.symm.trans h
    exact eq_of_heq (hheq.symm.trans (cast_heq _ (v r.1)).symm)
  · rename_i _ _ _ _ hget _
    exact absurd (hget.symm.trans h) (by simp)

theorem blockTwoVal_of_eq {A : List WeilBlock} (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (i : TwoIdx A) {k : ℕ} {t : ℂ} (h : A.get i.1 = .two k t) :
    blockTwoVal v i = cast (by unfold twoWeight blockWeight; rw [h]; rfl) (v i.1) := by
  unfold blockTwoVal
  split
  · rename_i _ _ y _ hget hheq
    cases hget.symm.trans h
    exact eq_of_heq ((cast_heq _ y).trans (hheq.symm.trans (cast_heq _ (v i.1)).symm))
  · rename_i _ _ _ _ hget _
    exact absurd (hget.symm.trans h) (by simp)

theorem evalOne_sigmaM_pureTensor (A : List WeilBlock) (M : LeviG (blockDim A))
    (v : ∀ r : Fin A.length, BlockVec (A.get r)) :
    evalOne A (sigmaM A M (pureTensor A v)) =
      (∏ r : OneIdx A, ((sgnR (leviOne M r) : ℂ) ^ (blockSign A r.1).toNat) * blockOneVal v r) *
      (∏ i : TwoIdx A, psiEmbed (twoWeight A i) (blockTwoVal v i) (leviTwo M i)) := by
  rw [evalOne_sigmaM]
  have hrat_n : ∀ s : SignChoice A, ‖(fun i : TwoIdx A => rowRat (s i) (leviTwo M i) : PolyVar A)‖ ≤ 1 := by
    intro s
    have hcb : (fun i : TwoIdx A => rowRat (s i) (leviTwo M i) : PolyVar A) ∈
        Metric.closedBall (0 : PolyVar A) 1 := by
      rw [mem_closedBall_polyVar_iff]
      intro i
      have hmob := (single_coord_evalOne_factor (twoWeight A i) (flip2 (leviTwo M i) (s i))
        (leviTwo M i)).2
      have hff : flip2 (leviTwo M i) (flip2 (leviTwo M i) (s i)) = s i := by
        unfold flip2; split_ifs <;> simp
      rw [hff] at hmob
      rw [← hmob]
      have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
      have := diskMobB_mem_closedBall (flip2 (leviTwo M i) (s i))
        (matDet_posify2_pos (leviTwo M i)) h1
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    simpa [Metric.mem_closedBall, dist_zero_right] using hcb
  have hsum_eq : (∑ s : SignChoice A,
      (∏ i : TwoIdx A, ((rowDen (s i) (leviTwo M i)) ^ (twoWeight A i))⁻¹) *
        (pureTensor A v).toFun s (fun i => rowRat (s i) (leviTwo M i))) =
      (∏ r : OneIdx A, blockOneVal v r) *
      (∏ i : TwoIdx A,
        (((rowDen true (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          (blockTwoVal v i).fPlus (rowRat true (leviTwo M i)) +
         ((rowDen false (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          (blockTwoVal v i).fMinus (rowRat false (leviTwo M i)))) := by
    have hterm : ∀ s : SignChoice A,
        (∏ i : TwoIdx A, ((rowDen (s i) (leviTwo M i)) ^ (twoWeight A i))⁻¹) *
          (pureTensor A v).toFun s (fun i => rowRat (s i) (leviTwo M i)) =
        (∏ r : OneIdx A, blockOneVal v r) *
          ∏ i : TwoIdx A, ((rowDen (s i) (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
            smoothVecSign (blockTwoVal v i) (s i) (rowRat (s i) (leviTwo M i)) := by
      intro s
      simp only [pureTensor, ite_eq_left (hrat_n s)]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    have hpair : ∀ i : TwoIdx A,
        (((rowDen true (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          (blockTwoVal v i).fPlus (rowRat true (leviTwo M i)) +
         ((rowDen false (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          (blockTwoVal v i).fMinus (rowRat false (leviTwo M i))) =
        ∑ b : Bool, ((rowDen b (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          smoothVecSign (blockTwoVal v i) b (rowRat b (leviTwo M i)) := by
      intro i; simp [smoothVecSign]
    simp_rw [hpair]
    rw [Fintype.prod_sum]
  rw [hsum_eq]
  have hone : oneChar A M * (∏ r : OneIdx A, blockOneVal v r) =
      ∏ r : OneIdx A, ((sgnR (leviOne M r) : ℂ) ^ (blockSign A r.1).toNat) * blockOneVal v r := by
    unfold oneChar; rw [Finset.prod_mul_distrib]
  have htwo : (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) *
      (∏ i : TwoIdx A,
        (((rowDen true (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          (blockTwoVal v i).fPlus (rowRat true (leviTwo M i)) +
         ((rowDen false (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
          (blockTwoVal v i).fMinus (rowRat false (leviTwo M i)))) =
      ∏ i : TwoIdx A, psiEmbed (twoWeight A i) (blockTwoVal v i) (leviTwo M i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [psiEmbed, rowDen, rowRat]
  calc oneChar A M * (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) *
        ((∏ r : OneIdx A, blockOneVal v r) *
         (∏ i : TwoIdx A,
           (((rowDen true (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
             (blockTwoVal v i).fPlus (rowRat true (leviTwo M i)) +
            ((rowDen false (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
             (blockTwoVal v i).fMinus (rowRat false (leviTwo M i)))))
      = (oneChar A M * (∏ r : OneIdx A, blockOneVal v r)) *
        ((∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ)) *
         (∏ i : TwoIdx A,
           (((rowDen true (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
             (blockTwoVal v i).fPlus (rowRat true (leviTwo M i)) +
            ((rowDen false (leviTwo M i)) ^ (twoWeight A i))⁻¹ *
             (blockTwoVal v i).fMinus (rowRat false (leviTwo M i))))) := by ring
    _ = _ := by rw [hone, htwo]

end PureTensorCompat

section OpenBruhatSection

variable {n : ℕ}

def dRev {m : ℕ} (d : Fin m → ℕ) : Fin m → ℕ := fun r => d r.rev

theorem hdRev {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    ∑ r : Fin m, dRev d r = n := by
  unfold dRev
  rw [← Equiv.sum_comp (Fin.revPerm (n := m))] at hd
  exact hd

def wPPerm {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Equiv.Perm (Fin n) :=
  (blockEquiv (dRev d) (hdRev hd)).symm.trans
    ((Equiv.sigmaCongr (Fin.revPerm (n := m)) fun r => Equiv.refl (Fin (d r.rev))).trans
      (blockEquiv d hd))

theorem perm_apply_inv (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem perm_inv_apply (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

theorem wPPerm_blockEquiv {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (r : Fin m) (i : Fin (dRev d r)) :
    wPPerm d hd (blockEquiv (dRev d) (hdRev hd) ⟨r, i⟩) = blockEquiv d hd ⟨r.rev, i⟩ := by
  simp [wPPerm, Equiv.sigmaCongr, Equiv.sigmaCongrRight]
  rfl

theorem wPPerm_inv_blockEquiv {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (r : Fin m) (i : Fin (d r)) :
    (wPPerm d hd)⁻¹ (blockEquiv d hd ⟨r, i⟩) =
      blockEquiv (dRev d) (hdRev hd) ⟨r.rev, Fin.cast (by simp [dRev]) i⟩ := by
  apply (wPPerm d hd).injective
  rw [perm_apply_inv, wPPerm_blockEquiv]
  congr 1
  symm
  exact Sigma.ext (Fin.rev_rev r) ((Fin.heq_ext_iff (congrArg d (Fin.rev_rev r))).mpr (by simp))

theorem blockIdx_wPPerm {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (b : Fin n) :
    blockIdx hd (wPPerm d hd b) = (blockIdx (hdRev hd) b).rev := by
  obtain ⟨⟨r, i⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective b
  rw [wPPerm_blockEquiv, blockIdx_apply]
  exact blockIdx_apply hd r.rev i

theorem blockIdx_wPPerm_inv {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (a : Fin n) :
    blockIdx (hdRev hd) ((wPPerm d hd)⁻¹ a) = (blockIdx hd a).rev := by
  have h := blockIdx_wPPerm hd ((wPPerm d hd)⁻¹ a)
  rw [perm_apply_inv] at h
  rw [h, Fin.rev_rev]

def permMat (σ : Equiv.Perm (Fin n)) : MatG n :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem permMat_one : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

theorem permMat_mul (σ τ : Equiv.Perm (Fin n)) :
    permMat σ * permMat τ = permMat (σ * τ) := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_transpose (σ : Equiv.Perm (Fin n)) :
    (permMat σ)ᵀ = permMat σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMat, Matrix.of_apply]
  by_cases h : j = σ i
  · subst h
    have h1 : i = σ⁻¹ (σ i) := (perm_inv_apply σ i).symm
    rw [ite_eq_left rfl, ite_eq_left h1]
  · have h' : i ≠ σ⁻¹ j := fun he => h (by rw [he, perm_apply_inv])
    rw [ite_eq_right h, ite_eq_right h']

def permGL (σ : Equiv.Perm (Fin n)) : GL (Fin n) ℝ where
  val := permMat σ
  inv := permMat σ⁻¹
  val_inv := by rw [permMat_mul, mul_inv_cancel, permMat_one]
  inv_val := by rw [permMat_mul, inv_mul_cancel, permMat_one]

theorem permGL_mem_Ksub (σ : Equiv.Perm (Fin n)) : permGL σ ∈ Ksub n := by
  change (permMat σ)ᵀ * permMat σ = 1
  rw [permMat_transpose, permMat_mul, inv_mul_cancel, permMat_one]

theorem permMat_mul_left_apply (σ : Equiv.Perm (Fin n)) (M : MatG n) (i j : Fin n) :
    (permMat σ * M) i j = M (σ⁻¹ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · simp [permMat]
  · intro k _ hk
    have hne : i ≠ σ k := fun h => hk (by rw [h, perm_inv_apply])
    simp [permMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_mul_right_apply (σ : Equiv.Perm (Fin n)) (M : MatG n) (i j : Fin n) :
    (M * permMat σ) i j = M i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permMat]
  · intro k _ hk; simp [permMat, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_conj_apply (σ : Equiv.Perm (Fin n)) (M : MatG n) (i j : Fin n) :
    (permMat σ * M * permMat σ⁻¹) i j = M (σ⁻¹ i) (σ⁻¹ j) := by
  rw [permMat_mul_right_apply, permMat_mul_left_apply]

def wP {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : GL (Fin n) ℝ :=
  permGL (wPPerm d hd)

def w0GL (n : ℕ) : GL (Fin n) ℝ :=
  permGL (Fin.revPerm (n := n))

theorem blockOffset_dRev {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (r : Fin m) :
    blockOffset d r + d r + blockOffset (dRev d) r.rev = n := by
  have hlt : blockOffset (dRev d) r.rev = ∑ s ∈ Finset.Ioi r, d s := by
    unfold blockOffset dRev
    have hbij : Finset.Iio r.rev = (Finset.Ioi r).map (Fin.revPerm (n := m)).toEmbedding := by
      ext q
      simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_Ioi, Equiv.coe_toEmbedding,
        Fin.revPerm_apply]
      constructor
      · intro hq
        refine ⟨q.rev, ?_, Fin.rev_rev q⟩
        exact Fin.rev_lt_rev.mp (by simpa using hq)
      · rintro ⟨s, hs, rfl⟩
        exact Fin.rev_lt_rev.mpr hs
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hlt, ← hd]
  unfold blockOffset
  have hpart : (Finset.univ : Finset (Fin m)) = (Finset.Iio r ∪ {r}) ∪ Finset.Ioi r := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
      Finset.mem_Ioi, true_iff]
    rcases lt_trichotomy s r with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint (Finset.Iio r) ({r} : Finset (Fin m)) := by
    simp [Finset.disjoint_singleton_right]
  have hd2 : Disjoint (Finset.Iio r ∪ {r}) (Finset.Ioi r) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton] at hs1
    simp only [Finset.mem_Ioi] at hs2
    rcases hs1 with h | rfl
    · exact lt_asymm h hs2
    · exact lt_irrefl s hs2
  conv_rhs => rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]

theorem w0_mul_wP_inv_eq_blockDiag {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    w0GL n * (wP d hd)⁻¹ = blockDiagGL hd (fun r => permGL (Fin.revPerm (n := d r))) := by
  have hperm : ∀ r : Fin m, ∀ i : Fin (d r),
      Fin.rev ((wPPerm d hd)⁻¹ (blockEquiv d hd ⟨r, i⟩)) = blockEquiv d hd ⟨r, i.rev⟩ := by
    intro r i
    rw [wPPerm_inv_blockEquiv]
    apply Fin.ext
    rw [Fin.val_rev, blockEquiv_val, blockEquiv_val, Fin.val_rev]
    simp only [Fin.val_cast]
    have hsum := blockOffset_dRev d hd r
    have hi : i.val < d r := i.isLt
    omega
  apply Units.ext
  ext a b
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
  change (permMat (Fin.revPerm (n := n)) * permMat (wPPerm d hd)⁻¹) _ _ =
    blockDiagMat hd (fun r => permMat (Fin.revPerm (n := d r))) _ _
  rw [permMat_mul, permMat, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    Fin.revPerm_apply, hperm r₂ i₂]
  unfold blockDiagMat blockDiagEntry
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  dsimp only
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceDIte, permMat, Matrix.of_apply, Fin.revPerm_apply]
    by_cases hi : i₁ = i₂.rev
    · subst hi; simp
    · have hne : blockEquiv d hd ⟨r₁, i₁⟩ ≠ blockEquiv d hd ⟨r₁, i₂.rev⟩ := fun h =>
        hi (by simpa using (blockEquiv d hd).injective h)
      simp [hi, hne]
  · simp only [hr, ↓reduceDIte]
    have hne : blockEquiv d hd ⟨r₁, i₁⟩ ≠ blockEquiv d hd ⟨r₂, i₂.rev⟩ := fun h =>
      hr (congrArg Sigma.fst ((blockEquiv d hd).injective h))
    simp [hne]

theorem block_mul_diag_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    {b : ι → α} {A B : Matrix ι ι ℝ} (hA : A.BlockTriangular b) (hB : B.BlockTriangular b)
    {i j : ι} (hij : b i = b j) :
    (A * B) i j = ∑ k ∈ Finset.univ.filter (fun k : ι => b k = b i), A i k * B k j := by
  rw [Matrix.mul_apply]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have hne : b k ≠ b i := by simpa using hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hA hlt, zero_mul]
  · rw [hB (hij ▸ hgt), mul_zero]

theorem det_eq_one_of_blockUnitriangular {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (b : ι → α) (S : Matrix ι ι ℝ) (htri : S.BlockTriangular b)
    (hdiag : ∀ i j : ι, b i = b j → S i j = if i = j then 1 else 0) : S.det = 1 := by
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hsub : S.toSquareBlock b a = 1 := by
    ext i j
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    rw [hdiag i.1 j.1 (i.2.trans j.2.symm)]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun e => h (Subtype.ext e)
      simp [h, hne]
  rw [hsub, Matrix.det_one]

def UnipN (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : MatG n).IsUpperTriangular ∧ ∀ i : Fin n, (u : MatG n) i i = 1}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one, fun i => by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1, fun i => ?_⟩
    rw [Units.val_mul, block_mul_diag_eq ha.1 hb.1 rfl]
    have hfilt : Finset.univ.filter (fun k : Fin n => id k = id i) = {i} := by
      ext k; simp
    rw [hfilt, Finset.sum_singleton, ha.2 i, hb.2 i, mul_one]
  inv_mem' {a} ha := by
    have hu : ((a⁻¹ : GL (Fin n) ℝ) : MatG n).IsUpperTriangular := by
      let _ := Units.invertible a
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, fun i => ?_⟩
    have h1 := block_mul_diag_eq ha.1 hu (i := i) (j := i) rfl
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h1
    have hfilt : Finset.univ.filter (fun k : Fin n => id k = id i) = {i} := by
      ext k; simp
    rw [hfilt, Finset.sum_singleton, ha.2 i, one_mul] at h1
    exact h1.symm

def oppNPsub {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : MatG n).BlockTriangular (OrderDual.toDual ∘ blockIdx hd) ∧
    ∀ i j : Fin n, blockIdx hd i = blockIdx hd j → (u : MatG n) i j = if i = j then 1 else 0}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one,
    fun i j _ => by simp [Matrix.one_apply]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1, fun i j hij => ?_⟩
    have hij' : (OrderDual.toDual ∘ blockIdx hd) i = (OrderDual.toDual ∘ blockIdx hd) j :=
      congrArg OrderDual.toDual hij
    rw [Units.val_mul, block_mul_diag_eq ha.1 hb.1 hij']
    rw [Finset.sum_eq_single i]
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul, hb.2 i j hij]
    · intro k hk hki
      have hbk : blockIdx hd k = blockIdx hd i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (by simp) hi
  inv_mem' {a} ha := by
    have hu : ((a⁻¹ : GL (Fin n) ℝ) : MatG n).BlockTriangular (OrderDual.toDual ∘ blockIdx hd) := by
      let _ := Units.invertible a
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, fun i j hij => ?_⟩
    have hij' : (OrderDual.toDual ∘ blockIdx hd) i = (OrderDual.toDual ∘ blockIdx hd) j :=
      congrArg OrderDual.toDual hij
    have h1 := block_mul_diag_eq ha.1 hu hij'
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul] at h1
      exact h1.symm
    · intro k hk hki
      have hbk : blockIdx hd k = blockIdx hd i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (by simp) hi

def NOpen {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : MatG n).BlockTriangular (blockIdx (hdRev hd)) ∧
    ∀ i j : Fin n, blockIdx (hdRev hd) i = blockIdx (hdRev hd) j →
      (u : MatG n) i j = if i = j then 1 else 0}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one,
    fun i j _ => by simp [Matrix.one_apply]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1, fun i j hij => ?_⟩
    rw [Units.val_mul, block_mul_diag_eq ha.1 hb.1 hij]
    rw [Finset.sum_eq_single i]
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul, hb.2 i j hij]
    · intro k hk hki
      have hbk : blockIdx (hdRev hd) k = blockIdx (hdRev hd) i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (by simp) hi
  inv_mem' {a} ha := by
    have hu : ((a⁻¹ : GL (Fin n) ℝ) : MatG n).BlockTriangular (blockIdx (hdRev hd)) := by
      let _ := Units.invertible a
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, fun i j hij => ?_⟩
    have h1 := block_mul_diag_eq ha.1 hu hij
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul] at h1
      exact h1.symm
    · intro k hk hki
      have hbk : blockIdx (hdRev hd) k = blockIdx (hdRev hd) i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (by simp) hi

theorem NOpen_le_UnipN {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    NOpen d hd ≤ UnipN n := by
  intro u hu
  refine ⟨fun i j hij => ?_, fun i => by rw [hu.2 i i rfl, ite_eq_left rfl]⟩
  have hij' : j < i := hij
  rcases lt_trichotomy (blockIdx (hdRev hd) j) (blockIdx (hdRev hd) i) with hlt | heq | hgt
  · exact hu.1 hlt
  · rw [hu.2 i j heq.symm, ite_eq_right (ne_of_gt hij')]
  · exact absurd (lt_of_blockIdx_lt (hdRev hd) hgt) (not_lt_of_gt hij')

theorem conj_wP_mem_oppNPsub_iff {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (u : GL (Fin n) ℝ) :
    wP d hd * u * (wP d hd)⁻¹ ∈ oppNPsub d hd ↔ u ∈ NOpen d hd := by
  have hval : ((wP d hd * u * (wP d hd)⁻¹ : GL (Fin n) ℝ) : MatG n) =
      permMat (wPPerm d hd) * (u : MatG n) * permMat (wPPerm d hd)⁻¹ := rfl
  constructor
  · rintro ⟨htri, hdiag⟩
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have hlt : blockIdx hd (wPPerm d hd i) < blockIdx hd (wPPerm d hd j) := by
        rw [blockIdx_wPPerm, blockIdx_wPPerm]; exact Fin.rev_lt_rev.mpr hij
      have h0 := htri (show OrderDual.toDual (blockIdx hd (wPPerm d hd j)) <
          OrderDual.toDual (blockIdx hd (wPPerm d hd i)) from hlt)
      rw [hval, permMat_conj_apply, perm_inv_apply, perm_inv_apply] at h0
      exact h0
    · have heq : blockIdx hd (wPPerm d hd i) = blockIdx hd (wPPerm d hd j) := by
        rw [blockIdx_wPPerm, blockIdx_wPPerm, hij]
      have h0 := hdiag (wPPerm d hd i) (wPPerm d hd j) heq
      rw [hval, permMat_conj_apply, perm_inv_apply, perm_inv_apply] at h0
      simpa [(wPPerm d hd).injective.eq_iff] using h0
  · rintro ⟨htri, hdiag⟩
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have hlt : blockIdx hd i < blockIdx hd j := hij
      have hlt' : blockIdx (hdRev hd) ((wPPerm d hd)⁻¹ j) <
          blockIdx (hdRev hd) ((wPPerm d hd)⁻¹ i) := by
        rw [blockIdx_wPPerm_inv, blockIdx_wPPerm_inv]; exact Fin.rev_lt_rev.mpr hlt
      rw [hval, permMat_conj_apply]
      exact htri hlt'
    · have heq : blockIdx (hdRev hd) ((wPPerm d hd)⁻¹ i) =
          blockIdx (hdRev hd) ((wPPerm d hd)⁻¹ j) := by
        rw [blockIdx_wPPerm_inv, blockIdx_wPPerm_inv, hij]
      rw [hval, permMat_conj_apply, hdiag _ _ heq]
      simp

abbrev OpenNIdx {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :=
  {p : Fin n × Fin n // blockIdx (hdRev hd) p.1 < blockIdx (hdRev hd) p.2}

def openNMat {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (x : OpenNIdx d hd → ℝ) : MatG n :=
  Matrix.of fun i j =>
    if h : blockIdx (hdRev hd) i < blockIdx (hdRev hd) j then x ⟨(i, j), h⟩
    else if i = j then 1 else 0

theorem openNMat_tri {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (x : OpenNIdx d hd → ℝ) :
    (openNMat hd x).BlockTriangular (blockIdx (hdRev hd)) := by
  intro i j hij
  have h1 : ¬ blockIdx (hdRev hd) i < blockIdx (hdRev hd) j := not_lt_of_gt hij
  have h2 : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  simp [openNMat, h1, h2]

theorem openNMat_diag {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (x : OpenNIdx d hd → ℝ) (i j : Fin n) (hij : blockIdx (hdRev hd) i = blockIdx (hdRev hd) j) :
    openNMat hd x i j = if i = j then 1 else 0 := by
  have h1 : ¬ blockIdx (hdRev hd) i < blockIdx (hdRev hd) j := by rw [hij]; exact lt_irrefl _
  simp [openNMat, h1]

theorem openNMat_det {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (x : OpenNIdx d hd → ℝ) : (openNMat hd x).det = 1 :=
  det_eq_one_of_blockUnitriangular (blockIdx (hdRev hd)) (openNMat hd x)
    (openNMat_tri hd x) (openNMat_diag hd x)

def openNGL {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (x : OpenNIdx d hd → ℝ) : NOpen d hd :=
  ⟨((Matrix.isUnit_iff_isUnit_det (openNMat hd x)).mpr
      (by rw [openNMat_det hd x]; exact isUnit_one)).unit,
    ⟨openNMat_tri hd x, openNMat_diag hd x⟩⟩

def openNCoord {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (u : NOpen d hd) : OpenNIdx d hd → ℝ :=
  fun p => ((u : GL (Fin n) ℝ) : MatG n) p.1.1 p.1.2

theorem openNCoord_openNGL {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (x : OpenNIdx d hd → ℝ) : openNCoord hd (openNGL hd x) = x := by
  funext ⟨⟨i, j⟩, h⟩
  change openNMat hd x i j = x ⟨(i, j), h⟩
  simp [openNMat, h]

theorem openNGL_openNCoord {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (u : NOpen d hd) : openNGL hd (openNCoord hd u) = u := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change openNMat hd (openNCoord hd u) i j = ((u : GL (Fin n) ℝ) : MatG n) i j
  rcases lt_trichotomy (blockIdx (hdRev hd) i) (blockIdx (hdRev hd) j) with hlt | heq | hgt
  · simp [openNMat, openNCoord, hlt]
  · rw [openNMat_diag hd _ i j heq, u.2.2 i j heq]
  · rw [openNMat_tri hd _ hgt, u.2.1 hgt]

theorem continuous_openNGL_val {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    Continuous fun x : OpenNIdx d hd → ℝ => (openNGL hd x : GL (Fin n) ℝ) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  have hval : Continuous fun x : OpenNIdx d hd → ℝ => openNMat hd x := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold openNMat
    by_cases h : blockIdx (hdRev hd) i < blockIdx (hdRev hd) j
    · simp only [Matrix.of_apply, h, ↓reduceDIte]
      exact continuous_apply (⟨(i, j), h⟩ : OpenNIdx d hd)
    · simp only [Matrix.of_apply, h, ↓reduceDIte]
      exact continuous_const
  have hinv : Continuous fun x : OpenNIdx d hd → ℝ => (openNMat hd x)⁻¹ := by
    have heq : (fun x : OpenNIdx d hd → ℝ => (openNMat hd x)⁻¹) =
        fun x => (openNMat hd x).adjugate := by
      funext x
      rw [Matrix.inv_def, openNMat_det hd x, Ring.inverse_one, one_smul]
    rw [heq]
    exact Continuous.matrix_adjugate hval
  have hinv_eq : (fun x : OpenNIdx d hd → ℝ =>
      MulOpposite.op (((openNGL hd x : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : MatG n)) =
      fun x => MulOpposite.op (openNMat hd x)⁻¹ := by
    funext x
    congr 1
    let _ := Units.invertible (openNGL hd x : GL (Fin n) ℝ)
    rw [Matrix.coe_units_inv]
    rfl
  have hinv2 : Continuous fun x : OpenNIdx d hd → ℝ =>
      MulOpposite.op (((openNGL hd x : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : MatG n) := by
    rw [hinv_eq]
    exact MulOpposite.continuous_op.comp hinv
  exact hval.prodMk hinv2

def NMOpen {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | u ∈ UnipN n ∧ ∀ i j : Fin n, blockIdx (hdRev hd) i ≠ blockIdx (hdRev hd) j →
    (u : MatG n) i j = 0}
  one_mem' := ⟨(UnipN n).one_mem, fun i j hij => by
    rw [Units.val_one, Matrix.one_apply_ne (fun h => hij (congrArg _ h))]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(UnipN n).mul_mem ha.1 hb.1, fun i j hij => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : blockIdx (hdRev hd) i = blockIdx (hdRev hd) k
    · rw [hb.2 k j (hk ▸ hij), mul_zero]
    · rw [ha.2 i k hk, zero_mul]
  inv_mem' {a} ha := by
    refine ⟨(UnipN n).inv_mem ha.1, fun i j hij => ?_⟩
    have hblk : (a : MatG n).BlockTriangular (blockIdx (hdRev hd)) := fun p q hpq =>
      ha.2 p q (ne_of_gt hpq)
    have hblk_dual : (a : MatG n).BlockTriangular (OrderDual.toDual ∘ blockIdx (hdRev hd)) :=
      fun p q hpq => ha.2 p q (ne_of_lt hpq)
    let _ := Units.invertible a
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hinv := blockTriangular_inv_of_blockTriangular hblk_dual
      rw [← Matrix.coe_units_inv] at hinv
      exact hinv hlt
    · have hinv := blockTriangular_inv_of_blockTriangular hblk
      rw [← Matrix.coe_units_inv] at hinv
      exact hinv hgt

theorem conj_wP_NMOpen_eq_blockDiag {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (u : NMOpen d hd) :
    ∃ M : LeviG d,
      wP d hd * u.1 * (wP d hd)⁻¹ = blockDiagGL hd M ∧
      ∀ r : Fin m, M r ∈ UnipN (d r) := by
  have hu_P : u.1 ∈ Psub (dRev d) (hdRev hd) := fun i j hij => u.2.2 i j (ne_of_gt hij)
  let M_rev : LeviG (dRev d) := leviProj (hdRev hd) ⟨u.1, hu_P⟩
  let M : LeviG d := fun r =>
    castGL (show dRev d r.rev = d r by simp [dRev]) (M_rev r.rev)
  refine ⟨M, ?_, fun r => ?_⟩
  · apply Units.ext
    ext a b
    obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
    obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
    change (permMat (wPPerm d hd) * (u.1 : MatG n) * permMat (wPPerm d hd)⁻¹) _ _ =
      blockDiagMat hd (fun r => (M r : MatG (d r))) _ _
    rw [permMat_conj_apply, wPPerm_inv_blockEquiv, wPPerm_inv_blockEquiv]
    unfold blockDiagMat blockDiagEntry
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp only
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceDIte, M, castGL_entry]
      change (u.1 : MatG n) _ _ = (u.1 : MatG n) _ _
      rfl
    · simp only [hr, ↓reduceDIte]
      refine u.2.2 _ _ ?_
      rw [blockIdx_apply, blockIdx_apply]
      exact fun h => hr (Fin.rev_injective h)
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hij' : j < i := hij
      simp only [M, castGL_entry]
      change (u.1 : MatG n) _ _ = 0
      exact u.2.1.1 (show (blockEquiv (dRev d) (hdRev hd) ⟨r.rev, Fin.cast (by simp [dRev]) j⟩) <
          (blockEquiv (dRev d) (hdRev hd) ⟨r.rev, Fin.cast (by simp [dRev]) i⟩) by
        rw [Fin.lt_def, blockEquiv_val, blockEquiv_val]
        simp only [Fin.val_cast]
        have := Fin.lt_def.mp hij'
        omega)
    · simp only [M, castGL_entry]
      exact u.2.1.2 _

theorem unipN_factor_NMOpen_NOpen {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (u : UnipN n) :
    ∃ (uM : NMOpen d hd) (uU : NOpen d hd), u.1 = uM.1 * uU.1 := by
  have hu_P : u.1 ∈ Psub (dRev d) (hdRev hd) := fun i j hij =>
    u.2.1 (lt_of_blockIdx_lt (hdRev hd) hij)
  let M : LeviG (dRev d) := leviProj (hdRev hd) ⟨u.1, hu_P⟩
  let uM_gl : GL (Fin n) ℝ := blockDiagGL (hdRev hd) M
  have huM_mem : uM_gl ∈ NMOpen d hd := by
    refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i j hij => ?_⟩
    · obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective i
      obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective j
      change blockDiagMat (hdRev hd) (fun r => (M r : MatG (dRev d r))) _ _ = 0
      unfold blockDiagMat blockDiagEntry
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      dsimp only
      by_cases hr : r₁ = r₂
      · subst hr
        simp only [↓reduceDIte]
        exact u.2.1 hij
      · simp [hr]
    · obtain ⟨⟨r, i₁⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective i
      change blockDiagMat (hdRev hd) (fun r => (M r : MatG (dRev d r))) _ _ = 1
      unfold blockDiagMat blockDiagEntry
      rw [Equiv.symm_apply_apply]
      simp only [↓reduceDIte]
      exact u.2.2 _
    · obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective i
      obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective j
      rw [blockIdx_apply, blockIdx_apply] at hij
      change blockDiagMat (hdRev hd) (fun r => (M r : MatG (dRev d r))) _ _ = 0
      unfold blockDiagMat blockDiagEntry
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [hij]
  let uM : NMOpen d hd := ⟨uM_gl, huM_mem⟩
  let uU_gl : GL (Fin n) ℝ := uM_gl⁻¹ * u.1
  have huM_P : uM_gl ∈ Psub (dRev d) (hdRev hd) := blockDiagGL_mem_Psub (hdRev hd) M
  have huU_P : uU_gl ∈ Psub (dRev d) (hdRev hd) :=
    (Psub (dRev d) (hdRev hd)).mul_mem ((Psub (dRev d) (hdRev hd)).inv_mem huM_P) hu_P
  have huU_levi : leviProj (hdRev hd) ⟨uU_gl, huU_P⟩ = 1 := by
    have hmul : (⟨uU_gl, huU_P⟩ : Psub (dRev d) (hdRev hd)) =
        ⟨uM_gl, huM_P⟩⁻¹ * ⟨u.1, hu_P⟩ := rfl
    rw [hmul, map_mul, map_inv]
    have h1 : leviProj (hdRev hd) ⟨uM_gl, huM_P⟩ = M := leviProj_blockDiagGL (hdRev hd) M
    rw [h1, inv_mul_cancel]
  have huU_mem : uU_gl ∈ NOpen d hd := by
    refine ⟨huU_P, fun i j hij => ?_⟩
    obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective i
    obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv (dRev d) (hdRev hd)).surjective j
    rw [blockIdx_apply, blockIdx_apply] at hij
    subst hij
    have hblk := congrArg (fun L : LeviG (dRev d) => (L r₁ : MatG (dRev d r₁)) i₁ i₂) huU_levi
    change (uU_gl : MatG n) _ _ = (1 : MatG (dRev d r₁)) i₁ i₂ at hblk
    rw [hblk, Matrix.one_apply]
    simp [(blockEquiv (dRev d) (hdRev hd)).injective.eq_iff]
  exact ⟨uM, ⟨uU_gl, huU_mem⟩, by simp [uM, uU_gl]⟩

def tailSquare {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (a : Fin m) (M : MatG n) :
    Matrix {i : Fin n // a ≤ blockIdx hd i} {i : Fin n // a ≤ blockIdx hd i} ℝ :=
  M.submatrix Subtype.val Subtype.val

def lduMatSet {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Set (MatG n) :=
  {M | ∀ a : Fin m, IsUnit (tailSquare d hd a M).det}

def lduSet {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Set (GL (Fin n) ℝ) :=
  {g | (g : MatG n) ∈ lduMatSet d hd}

theorem isOpen_lduMatSet {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    IsOpen (lduMatSet d hd) := by
  have heq : lduMatSet d hd = ⋂ a : Fin m, {M : MatG n | (tailSquare d hd a M).det ≠ 0} := by
    ext M; simp [lduMatSet, isUnit_iff_ne_zero]
  rw [heq]
  refine isOpen_iInter_of_finite fun a => ?_
  have hc : Continuous fun M : MatG n => (tailSquare d hd a M).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.1).comp (continuous_apply i.1))
  exact isOpen_ne.preimage hc

def lduQMat {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (M : MatG n) : MatG n :=
  Matrix.of fun i k =>
    if h : blockIdx hd i ≤ blockIdx hd k then
      (tailSquare d hd (blockIdx hd i) M)⁻¹ ⟨i, le_rfl⟩ ⟨k, h⟩
    else 0

def lduYMat {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (M : MatG n) : MatG n :=
  lduQMat d hd M * M

theorem lduQMat_tri {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (M : MatG n) :
    (lduQMat d hd M).BlockTriangular (blockIdx hd) := by
  intro i k hik
  simp [lduQMat, not_le_of_gt hik]

theorem lduYMat_mem_oppNP {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {M : MatG n} (hM : M ∈ lduMatSet d hd) :
    (lduYMat d hd M).BlockTriangular (OrderDual.toDual ∘ blockIdx hd) ∧
    ∀ i j : Fin n, blockIdx hd i = blockIdx hd j →
      lduYMat d hd M i j = if i = j then 1 else 0 := by
  have hge : ∀ i j : Fin n, blockIdx hd i ≤ blockIdx hd j →
      lduYMat d hd M i j = if i = j then 1 else 0 := by
    intro i j hij
    change ∑ k : Fin n, lduQMat d hd M i k * M k j = _
    have hsub : ∑ k : Fin n, lduQMat d hd M i k * M k j =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blockIdx hd i ≤ blockIdx hd k),
          lduQMat d hd M i k * M k j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hlt : blockIdx hd k < blockIdx hd i := by simpa using hk
      rw [lduQMat_tri d hd M hlt, zero_mul]
    rw [hsub, Finset.sum_subtype (p := fun k : Fin n => blockIdx hd i ≤ blockIdx hd k)
      (Finset.univ.filter fun k : Fin n => blockIdx hd i ≤ blockIdx hd k) (fun _ => by simp)
      (fun k => lduQMat d hd M i k * M k j)]
    have hmul : ∑ k : {k : Fin n // blockIdx hd i ≤ blockIdx hd k}, lduQMat d hd M i k.1 * M k.1 j =
        ((tailSquare d hd (blockIdx hd i) M)⁻¹ * tailSquare d hd (blockIdx hd i) M)
          ⟨i, le_rfl⟩ ⟨j, hij⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [lduQMat, k.2, tailSquare]
    rw [hmul, Matrix.nonsing_inv_mul _ (hM (blockIdx hd i)), Matrix.one_apply]
    by_cases h : i = j <;> simp [Subtype.ext_iff, h]
  refine ⟨fun i j hij => ?_, fun i j hij => hge i j hij.le⟩
  have hlt : blockIdx hd i < blockIdx hd j := hij
  rw [hge i j hlt.le, ite_eq_right (fun e => (ne_of_lt hlt) (congrArg (blockIdx hd) e))]

theorem lduYMat_det {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {M : MatG n} (hM : M ∈ lduMatSet d hd) : (lduYMat d hd M).det = 1 :=
  det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ blockIdx hd) (lduYMat d hd M)
    (lduYMat_mem_oppNP hM).1 (lduYMat_mem_oppNP hM).2

theorem tailSquare_mul_left_P {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (a : Fin m) (p : Psub d hd) (M : MatG n) :
    tailSquare d hd a ((p.1 : MatG n) * M) =
      tailSquare d hd a (p.1 : MatG n) * tailSquare d hd a M := by
  ext i j
  simp only [tailSquare, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (p := fun k : Fin n => a ≤ blockIdx hd k)
    (Finset.univ.filter fun k : Fin n => a ≤ blockIdx hd k) (fun _ => by simp)
    (fun k => (p.1 : MatG n) i.1 k * M k j.1)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have hlt : blockIdx hd k < a := by simpa using hk
  rw [p.2 (lt_of_lt_of_le hlt i.2), zero_mul]

theorem isUnit_P_tailSquare {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (a : Fin m) (p : Psub d hd) : IsUnit (tailSquare d hd a (p.1 : MatG n)).det := by
  have hmul : tailSquare d hd a (p.1 : MatG n) * tailSquare d hd a (((p⁻¹ : Psub d hd).1 : GL (Fin n) ℝ) : MatG n) = 1 := by
    rw [← tailSquare_mul_left_P a p]
    have h1 : (p.1 : MatG n) * (((p⁻¹ : Psub d hd).1 : GL (Fin n) ℝ) : MatG n) = 1 := by
      rw [← Units.val_mul]; change ((p * p⁻¹ : Psub d hd).1 : MatG n) = 1; rw [mul_inv_cancel]; rfl
    rw [h1]
    ext i j
    simp [tailSquare, Matrix.one_apply, Subtype.ext_iff]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (left_ne_zero_of_mul_eq_one hdet).isUnit

theorem mem_lduSet_iff {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (g : GL (Fin n) ℝ) :
    g ∈ lduSet d hd ↔ ∃ (p : Psub d hd) (y : oppNPsub d hd), g = p.1 * y.1 := by
  constructor
  · intro hg
    have hYdet : IsUnit (lduYMat d hd (g : MatG n)).det := by
      rw [lduYMat_det hg]; exact isUnit_one
    let Ygl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det _).mpr hYdet).unit
    have hYmem : Ygl ∈ oppNPsub d hd := lduYMat_mem_oppNP hg
    have hQdet : IsUnit (lduQMat d hd (g : MatG n)).det := by
      have hmul : (lduQMat d hd (g : MatG n)).det * (g : MatG n).det = 1 := by
        rw [← Matrix.det_mul]; exact lduYMat_det hg
      exact (left_ne_zero_of_mul_eq_one hmul).isUnit
    let Qgl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det _).mpr hQdet).unit
    have hQmem : Qgl ∈ Psub d hd := lduQMat_tri d hd _
    refine ⟨⟨Qgl⁻¹, (Psub d hd).inv_mem hQmem⟩, ⟨Ygl, hYmem⟩, ?_⟩
    have hQG : Qgl * g = Ygl := Units.ext rfl
    calc g = Qgl⁻¹ * (Qgl * g) := by group
      _ = Qgl⁻¹ * Ygl := by rw [hQG]
  · rintro ⟨p, y, rfl⟩ a
    change IsUnit (tailSquare d hd a ((p.1 : MatG n) * (y.1 : MatG n))).det
    rw [tailSquare_mul_left_P, Matrix.det_mul]
    have hy1 : (tailSquare d hd a (y.1 : MatG n)).det = 1 :=
      det_eq_one_of_blockUnitriangular
        (fun i : {i : Fin n // a ≤ blockIdx hd i} => OrderDual.toDual (blockIdx hd i.1))
        (tailSquare d hd a (y.1 : MatG n))
        (fun i j hij => y.2.1 hij)
        (fun i j hij => by
          change (y.1 : MatG n) i.1 j.1 = _
          rw [y.2.2 i.1 j.1 hij]
          by_cases h : i = j
          · subst h; simp
          · have hne : i.1 ≠ j.1 := fun e => h (Subtype.ext e)
            simp [h, hne])
    rw [hy1, mul_one]
    exact isUnit_P_tailSquare a p

theorem Psub_inter_oppNPsub_eq_one {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    {g : GL (Fin n) ℝ} (hp : g ∈ Psub d hd) (hy : g ∈ oppNPsub d hd) : g = 1 := by
  apply Units.ext
  ext i j
  rw [Units.val_one]
  rcases lt_trichotomy (blockIdx hd i) (blockIdx hd j) with hlt | heq | hgt
  · rw [hy.1 (show OrderDual.toDual (blockIdx hd j) < OrderDual.toDual (blockIdx hd i) from hlt),
      Matrix.one_apply_ne (fun e => (ne_of_lt hlt) (congrArg (blockIdx hd) e))]
  · rw [hy.2 i j heq, Matrix.one_apply]
  · rw [hp hgt, Matrix.one_apply_ne (fun e => (ne_of_gt hgt) (congrArg (blockIdx hd) e))]

theorem ldu_unique {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    {p₁ p₂ : Psub d hd} {y₁ y₂ : oppNPsub d hd}
    (h : p₁.1 * y₁.1 = p₂.1 * y₂.1) : p₁ = p₂ ∧ y₁ = y₂ := by
  have he : p₂.1⁻¹ * p₁.1 = y₂.1 * y₁.1⁻¹ := by
    calc p₂.1⁻¹ * p₁.1 = p₂.1⁻¹ * (p₁.1 * y₁.1) * y₁.1⁻¹ := by group
      _ = p₂.1⁻¹ * (p₂.1 * y₂.1) * y₁.1⁻¹ := by rw [h]
      _ = y₂.1 * y₁.1⁻¹ := by group
  have h1 : p₂.1⁻¹ * p₁.1 = 1 :=
    Psub_inter_oppNPsub_eq_one d hd ((Psub d hd).mul_mem ((Psub d hd).inv_mem p₂.2) p₁.2)
      (he.symm ▸ (oppNPsub d hd).mul_mem y₂.2 ((oppNPsub d hd).inv_mem y₁.2))
  have hp : p₁ = p₂ := Subtype.ext (by
    calc p₁.1 = p₂.1 * (p₂.1⁻¹ * p₁.1) := by group
      _ = p₂.1 := by rw [h1, mul_one])
  have hy : y₁ = y₂ := Subtype.ext (by
    rw [hp] at h
    exact mul_left_cancel h)
  exact ⟨hp, hy⟩

def lduY {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ lduSet d hd) : oppNPsub d hd :=
  ⟨((Matrix.isUnit_iff_isUnit_det (lduYMat d hd (g : MatG n))).mpr
      (by rw [lduYMat_det hg]; exact isUnit_one)).unit,
    lduYMat_mem_oppNP hg⟩

def lduP {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ lduSet d hd) : Psub d hd :=
  ⟨g * (lduY hg).1⁻¹, by
    have hQdet : IsUnit (lduQMat d hd (g : MatG n)).det := by
      have hmul : (lduQMat d hd (g : MatG n)).det * (g : MatG n).det = 1 := by
        rw [← Matrix.det_mul]; exact lduYMat_det hg
      exact (left_ne_zero_of_mul_eq_one hmul).isUnit
    let Qgl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det _).mpr hQdet).unit
    have hQmem : Qgl ∈ Psub d hd := lduQMat_tri d hd _
    have hQG : Qgl * g = (lduY hg).1 := Units.ext rfl
    have heq : g * (lduY hg).1⁻¹ = Qgl⁻¹ := by rw [← hQG]; group
    rw [heq]
    exact (Psub d hd).inv_mem hQmem⟩

theorem lduP_val_eq_inv_lduQMat {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ lduSet d hd) :
    ((lduP hg : GL (Fin n) ℝ) : MatG n) = (lduQMat d hd (g : MatG n))⁻¹ := by
  have hQdet : IsUnit (lduQMat d hd (g : MatG n)).det := by
    have hmul : (lduQMat d hd (g : MatG n)).det * (g : MatG n).det = 1 := by
      rw [← Matrix.det_mul]; exact lduYMat_det hg
    exact (left_ne_zero_of_mul_eq_one hmul).isUnit
  have hmul : lduQMat d hd (g : MatG n) * ((lduP hg : GL (Fin n) ℝ) : MatG n) = 1 := by
    change lduQMat d hd (g : MatG n) * ((g : MatG n) * (((lduY hg).1⁻¹ : GL (Fin n) ℝ) : MatG n)) = 1
    rw [← Matrix.mul_assoc]
    change ((lduY hg).1 : MatG n) * (((lduY hg).1⁻¹ : GL (Fin n) ℝ) : MatG n) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc ((lduP hg : GL (Fin n) ℝ) : MatG n)
      = ((lduQMat d hd (g : MatG n))⁻¹ * lduQMat d hd (g : MatG n)) *
          ((lduP hg : GL (Fin n) ℝ) : MatG n) := by rw [Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul]
    _ = (lduQMat d hd (g : MatG n))⁻¹ *
          (lduQMat d hd (g : MatG n) * ((lduP hg : GL (Fin n) ℝ) : MatG n)) := by rw [Matrix.mul_assoc]
    _ = (lduQMat d hd (g : MatG n))⁻¹ := by rw [hmul, Matrix.mul_one]

theorem lduP_mul_lduY {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ lduSet d hd) :
    (lduP hg).1 * (lduY hg).1 = g := by
  change g * (lduY hg).1⁻¹ * (lduY hg).1 = g
  group

def openCell {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Set (GL (Fin n) ℝ) :=
  {g | g * (wP d hd)⁻¹ ∈ lduSet d hd}

theorem mem_openCell_iff_oppNP {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (g : GL (Fin n) ℝ) :
    g ∈ openCell d hd ↔ ∃ (p : Psub d hd) (y : oppNPsub d hd), g = p.1 * y.1 * wP d hd := by
  change g * (wP d hd)⁻¹ ∈ lduSet d hd ↔ _
  rw [mem_lduSet_iff]
  constructor
  · rintro ⟨p, y, h⟩
    refine ⟨p, y, ?_⟩
    calc g = (g * (wP d hd)⁻¹) * wP d hd := by group
      _ = p.1 * y.1 * wP d hd := by rw [h]
  · rintro ⟨p, y, rfl⟩
    exact ⟨p, y, by group⟩

theorem mem_openCell_iff {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (g : GL (Fin n) ℝ) :
    g ∈ openCell d hd ↔ ∃ (p : Psub d hd) (u : NOpen d hd), g = p.1 * wP d hd * u.1 := by
  rw [mem_openCell_iff_oppNP]
  constructor
  · rintro ⟨p, y, rfl⟩
    have hu : (wP d hd)⁻¹ * y.1 * wP d hd ∈ NOpen d hd := by
      rw [← conj_wP_mem_oppNPsub_iff d hd]
      have : wP d hd * ((wP d hd)⁻¹ * y.1 * wP d hd) * (wP d hd)⁻¹ = y.1 := by group
      rw [this]; exact y.2
    exact ⟨p, ⟨(wP d hd)⁻¹ * y.1 * wP d hd, hu⟩, by group⟩
  · rintro ⟨p, u, rfl⟩
    have hy : wP d hd * u.1 * (wP d hd)⁻¹ ∈ oppNPsub d hd :=
      (conj_wP_mem_oppNPsub_iff d hd u.1).mpr u.2
    exact ⟨p, ⟨wP d hd * u.1 * (wP d hd)⁻¹, hy⟩, by group⟩

theorem openCell_unique {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    {p₁ p₂ : Psub d hd} {u₁ u₂ : NOpen d hd}
    (h : p₁.1 * wP d hd * u₁.1 = p₂.1 * wP d hd * u₂.1) : p₁ = p₂ ∧ u₁ = u₂ := by
  let y₁ : oppNPsub d hd := ⟨wP d hd * u₁.1 * (wP d hd)⁻¹,
    (conj_wP_mem_oppNPsub_iff d hd u₁.1).mpr u₁.2⟩
  let y₂ : oppNPsub d hd := ⟨wP d hd * u₂.1 * (wP d hd)⁻¹,
    (conj_wP_mem_oppNPsub_iff d hd u₂.1).mpr u₂.2⟩
  have hpy : p₁.1 * y₁.1 = p₂.1 * y₂.1 := by
    calc p₁.1 * y₁.1 = (p₁.1 * wP d hd * u₁.1) * (wP d hd)⁻¹ := by simp only [y₁]; group
      _ = (p₂.1 * wP d hd * u₂.1) * (wP d hd)⁻¹ := by rw [h]
      _ = p₂.1 * y₂.1 := by simp only [y₂]; group
  obtain ⟨hp, hy⟩ := ldu_unique d hd hpy
  refine ⟨hp, Subtype.ext ?_⟩
  have hy' : wP d hd * u₁.1 * (wP d hd)⁻¹ = wP d hd * u₂.1 * (wP d hd)⁻¹ := congrArg Subtype.val hy
  calc u₁.1 = (wP d hd)⁻¹ * (wP d hd * u₁.1 * (wP d hd)⁻¹) * wP d hd := by group
    _ = (wP d hd)⁻¹ * (wP d hd * u₂.1 * (wP d hd)⁻¹) * wP d hd := by rw [hy']
    _ = u₂.1 := by group

def openCellP {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ openCell d hd) : Psub d hd :=
  lduP hg

def openCellU {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ openCell d hd) : NOpen d hd :=
  ⟨(wP d hd)⁻¹ * (lduY hg).1 * wP d hd, by
    rw [← conj_wP_mem_oppNPsub_iff d hd]
    have : wP d hd * ((wP d hd)⁻¹ * (lduY hg).1 * wP d hd) * (wP d hd)⁻¹ = (lduY hg).1 := by group
    rw [this]; exact (lduY hg).2⟩

theorem openCellP_mul_wP_mul_openCellU {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {g : GL (Fin n) ℝ} (hg : g ∈ openCell d hd) :
    (openCellP hg).1 * wP d hd * (openCellU hg).1 = g := by
  change (lduP hg).1 * wP d hd * ((wP d hd)⁻¹ * (lduY hg).1 * wP d hd) = g
  calc (lduP hg).1 * wP d hd * ((wP d hd)⁻¹ * (lduY hg).1 * wP d hd)
      = ((lduP hg).1 * (lduY hg).1) * wP d hd := by group
    _ = (g * (wP d hd)⁻¹) * wP d hd := by rw [lduP_mul_lduY hg]
    _ = g := by group

theorem openCell_mul_left_P {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (p : Psub d hd) {g : GL (Fin n) ℝ} (hg : g ∈ openCell d hd) :
    p.1 * g ∈ openCell d hd := by
  rw [mem_openCell_iff] at hg ⊢
  obtain ⟨p', u, rfl⟩ := hg
  exact ⟨p * p', u, by change p.1 * (p'.1 * wP d hd * u.1) = p.1 * p'.1 * wP d hd * u.1; group⟩

theorem openCell_mul_left_P_iff {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (p : Psub d hd) (g : GL (Fin n) ℝ) :
    p.1 * g ∈ openCell d hd ↔ g ∈ openCell d hd := by
  constructor
  · intro h
    have := openCell_mul_left_P p⁻¹ h
    simpa [← mul_assoc] using this
  · exact openCell_mul_left_P p

theorem openCellP_mul_left_P {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (p : Psub d hd) {g : GL (Fin n) ℝ} (hg : g ∈ openCell d hd) :
    openCellP (openCell_mul_left_P p hg) = p * openCellP hg ∧
    openCellU (openCell_mul_left_P p hg) = openCellU hg := by
  refine openCell_unique d hd ?_
  rw [openCellP_mul_wP_mul_openCellU]
  change p.1 * g = (p.1 * (openCellP hg).1) * wP d hd * (openCellU hg).1
  rw [mul_assoc, mul_assoc, ← mul_assoc (openCellP hg).1, openCellP_mul_wP_mul_openCellU]

theorem openCell_p_wP_u {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (p : Psub d hd) (u : NOpen d hd) :
    p.1 * wP d hd * u.1 ∈ openCell d hd :=
  (mem_openCell_iff d hd _).mpr ⟨p, u, rfl⟩

theorem openCellP_openCellU_p_wP_u {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    (p : Psub d hd) (u : NOpen d hd) :
    openCellP (openCell_p_wP_u p u) = p ∧ openCellU (openCell_p_wP_u p u) = u :=
  openCell_unique d hd (openCellP_mul_wP_mul_openCellU (openCell_p_wP_u p u))

theorem isOpen_inter_preimage_of_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} {t : Set Y} (hf : ContinuousOn f s) (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (s ∩ f ⁻¹' t) := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hxs, hxt⟩
  have h1 : f ⁻¹' t ∈ 𝓝[s] x := hf x hxs (ht.mem_nhds hxt)
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hxs)] at h1
  exact Filter.inter_mem (hs.mem_nhds hxs) h1

theorem contDiff_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ (fun M : ι → ι → ℝ => (Matrix.of M).det) := by
  have h : (fun M : ι → ι → ℝ => (Matrix.of M).det) =
      fun M => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i := by
    funext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact ContDiff.sum fun σ _ =>
    contDiff_const.mul (contDiff_prod fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) (σ i))).contDiff)

theorem contDiffOn_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ContDiffOn ℝ ∞ (fun M : ι → ι → ℝ => (Matrix.of M)⁻¹ i j) {M | IsUnit (Matrix.of M).det} := by
  have hadj : ContDiff ℝ ∞ fun M : ι → ι → ℝ => (Matrix.of M).adjugate i j := by
    have h : (fun M : ι → ι → ℝ => (Matrix.of M).adjugate i j) =
        fun M => (Matrix.of fun a b => if a = j then (Pi.single i (1 : ℝ) : ι → ℝ) b else M a b).det := by
      funext M
      rw [Matrix.adjugate_apply]
      congr 1
      ext a b
      by_cases ha : a = j
      · subst ha; simp
      · simp [ha]
    rw [h]
    refine contDiff_matrix_det.comp (contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_)
    by_cases ha : a = j
    · simp only [ha, ↓reduceIte]; exact contDiff_const
    · simp only [ha, ↓reduceIte]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) a)).contDiff
  have heq : Set.EqOn (fun M : ι → ι → ℝ => (Matrix.of M)⁻¹ i j)
      (fun M => ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate i j) {M | IsUnit (Matrix.of M).det} := by
    intro M _
    change (Matrix.of M)⁻¹ i j = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ((contDiff_matrix_det.contDiffOn.inv fun M hM => hM.ne_zero).mul
    hadj.contDiffOn).congr heq

def lduFunSet {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Set (MatFun n) :=
  {M | Matrix.of M ∈ lduMatSet d hd}

theorem contDiffOn_lduQMat_entry {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (i k : Fin n) :
    ContDiffOn ℝ ∞ (fun M : MatFun n => lduQMat d hd (Matrix.of M) i k) (lduFunSet d hd) := by
  unfold lduQMat
  by_cases h : blockIdx hd i ≤ blockIdx hd k
  · simp only [Matrix.of_apply, h, ↓reduceDIte]
    have htail : ContDiff ℝ ∞ (fun M : MatFun n =>
        fun (a b : {t : Fin n // blockIdx hd i ≤ blockIdx hd t}) => M a.1 b.1) :=
      contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b.1).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) a.1)).contDiff
    exact (contDiffOn_matrix_inv_entry ⟨i, le_rfl⟩ ⟨k, h⟩).comp htail.contDiffOn
      fun M (hM : M ∈ lduFunSet d hd) => hM (blockIdx hd i)
  · simp only [Matrix.of_apply, h, ↓reduceDIte]
    exact contDiffOn_const

theorem contDiffOn_lduYMat_entry {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun M : MatFun n => lduYMat d hd (Matrix.of M) i j) (lduFunSet d hd) := by
  have heq : (fun M : MatFun n => lduYMat d hd (Matrix.of M) i j) =
      fun M => ∑ k : Fin n, lduQMat d hd (Matrix.of M) i k * M k j := by
    funext M; exact Matrix.mul_apply
  rw [heq]
  exact ContDiffOn.sum fun k _ => (contDiffOn_lduQMat_entry d hd i k).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) k)).contDiff.contDiffOn)

def openCellFun {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Set (MatFun n) :=
  Selberg.Automorphic.Arch.unitSet n ∩
    {M : MatFun n | Matrix.of M * permMat (wPPerm d hd)⁻¹ ∈ lduMatSet d hd}

theorem isOpen_openCellFun {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    IsOpen (openCellFun d hd) := by
  refine Selberg.Automorphic.Arch.isOpen_unitSet.inter ?_
  have hof : Continuous fun M : MatFun n => (Matrix.of M : MatG n) := continuous_id
  have hc : Continuous fun M : MatFun n => (Matrix.of M : MatG n) * permMat (wPPerm d hd)⁻¹ :=
    hof.mul continuous_const
  exact (isOpen_lduMatSet d hd).preimage hc

theorem mem_openCell_of_mem_openCellFun {m : ℕ} {d : Fin m → ℕ} {hd : ∑ r : Fin m, d r = n}
    {M : MatFun n} (hM : M ∈ openCellFun d hd) :
    (show IsUnit (Matrix.of M) from hM.1).unit ∈ openCell d hd := by
  change (((show IsUnit (Matrix.of M) from hM.1).unit * (wP d hd)⁻¹ : GL (Fin n) ℝ) : MatG n) ∈
    lduMatSet d hd
  rw [Units.val_mul]
  exact hM.2

def openCellPFun {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (M : MatFun n) :
    Psub d hd := by
  classical
  exact if h : M ∈ openCellFun d hd then openCellP (mem_openCell_of_mem_openCellFun h) else 1

def openCellUFun {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) (M : MatFun n) :
    NOpen d hd := by
  classical
  exact if h : M ∈ openCellFun d hd then openCellU (mem_openCell_of_mem_openCellFun h) else 1

theorem contDiffOn_openCellPFun_entry {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun M : MatFun n => ((openCellPFun d hd M : GL (Fin n) ℝ) : MatG n) i j)
      (openCellFun d hd) := by
  let mulW : MatFun n → MatFun n := fun M => toMat (Matrix.of M * permMat (wPPerm d hd)⁻¹)
  have hmulW : ContDiff ℝ ∞ mulW := contDiff_mulRight (permMat (wPPerm d hd)⁻¹)
  let QFun : MatFun n → MatFun n := fun M a b => lduQMat d hd (Matrix.of (mulW M)) a b
  have hQFun : ContDiffOn ℝ ∞ QFun (openCellFun d hd) := by
    refine contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => ?_
    exact (contDiffOn_lduQMat_entry d hd a b).comp hmulW.contDiffOn fun M hM => hM.2
  have hQMaps : MapsTo QFun (openCellFun d hd) {N : MatFun n | IsUnit (Matrix.of N).det} := by
    intro M hM
    have hdet1 : (lduQMat d hd (Matrix.of M * permMat (wPPerm d hd)⁻¹)).det *
        (Matrix.of M * permMat (wPPerm d hd)⁻¹).det = 1 := by
      rw [← Matrix.det_mul]; exact lduYMat_det hM.2
    exact (left_ne_zero_of_mul_eq_one hdet1).isUnit
  have hinv : ContDiffOn ℝ ∞ (fun M : MatFun n => (Matrix.of (QFun M))⁻¹ i j) (openCellFun d hd) :=
    (contDiffOn_matrix_inv_entry i j).comp hQFun hQMaps
  refine hinv.congr fun M hM => ?_
  have hPeq : openCellPFun d hd M = openCellP (mem_openCell_of_mem_openCellFun hM) := by
    classical exact dite_eq_left hM
  rw [hPeq]
  have hval := lduP_val_eq_inv_lduQMat (mem_openCell_of_mem_openCellFun hM)
  have hmat : (((show IsUnit (Matrix.of M) from hM.1).unit * (wP d hd)⁻¹ : GL (Fin n) ℝ) : MatG n) =
      Matrix.of (mulW M) := by
    rw [Units.val_mul]; rfl
  rw [hmat] at hval
  exact congrFun (congrFun hval i) j

theorem contDiffOn_openCellUFun_coord {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    ContDiffOn ℝ ∞ (fun M : MatFun n => openNCoord hd (openCellUFun d hd M)) (openCellFun d hd) := by
  let mulW : MatFun n → MatFun n := fun M => toMat (Matrix.of M * permMat (wPPerm d hd)⁻¹)
  have hmulW : ContDiff ℝ ∞ mulW := contDiff_mulRight (permMat (wPPerm d hd)⁻¹)
  refine contDiffOn_pi.mpr fun p : OpenNIdx d hd => ?_
  have hY : ContDiffOn ℝ ∞ (fun M : MatFun n =>
      lduYMat d hd (Matrix.of (mulW M)) (wPPerm d hd p.1.1) (wPPerm d hd p.1.2))
      (openCellFun d hd) :=
    (contDiffOn_lduYMat_entry d hd (wPPerm d hd p.1.1) (wPPerm d hd p.1.2)).comp
      hmulW.contDiffOn fun M hM => hM.2
  refine hY.congr fun M hM => ?_
  have hUeq : openCellUFun d hd M = openCellU (mem_openCell_of_mem_openCellFun hM) := by
    classical exact dite_eq_left hM
  rw [hUeq]
  have hmat : (((show IsUnit (Matrix.of M) from hM.1).unit * (wP d hd)⁻¹ : GL (Fin n) ℝ) : MatG n) =
      Matrix.of (mulW M) := by
    rw [Units.val_mul]; rfl
  change (permMat (wPPerm d hd)⁻¹ *
      lduYMat d hd (((show IsUnit (Matrix.of M) from hM.1).unit * (wP d hd)⁻¹ : GL (Fin n) ℝ) : MatG n) *
      permMat (wPPerm d hd)) p.1.1 p.1.2 = _
  rw [hmat, permMat_mul_right_apply, permMat_mul_left_apply, inv_inv]

theorem contDiffOn_abs_of_ne {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hne : ∀ x ∈ U, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => |f x|) U := by
  intro x₀ hx₀
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · let W := U ∩ f ⁻¹' Set.Iio 0
    have hWo : IsOpen W := isOpen_inter_preimage_of_continuousOn hf.continuousOn hU isOpen_Iio
    have hxW : x₀ ∈ W := ⟨hx₀, hneg⟩
    have hev : (fun x => |f x|) =ᶠ[𝓝 x₀] (fun x => -f x) :=
      Filter.mem_of_superset (hWo.mem_nhds hxW) fun x hx => abs_of_neg hx.2
    exact ((hf.contDiffAt (hU.mem_nhds hx₀)).neg.congr_of_eventuallyEq hev).contDiffWithinAt
  · let W := U ∩ f ⁻¹' Set.Ioi 0
    have hWo : IsOpen W := isOpen_inter_preimage_of_continuousOn hf.continuousOn hU isOpen_Ioi
    have hxW : x₀ ∈ W := ⟨hx₀, hpos⟩
    have hev : (fun x => |f x|) =ᶠ[𝓝 x₀] f :=
      Filter.mem_of_superset (hWo.mem_nhds hxW) fun x hx => abs_of_pos hx.2
    exact ((hf.contDiffAt (hU.mem_nhds hx₀)).congr_of_eventuallyEq hev).contDiffWithinAt

theorem contDiffOn_rpow_const_of_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hpos : ∀ x ∈ U, 0 < f x) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun x => (f x) ^ c) U := by
  intro x₀ hx₀
  exact ((Real.contDiffAt_rpow_const_of_ne (hpos x₀ hx₀).ne').comp x₀
    (hf.contDiffAt (hU.mem_nhds hx₀))).contDiffWithinAt

theorem contDiffOn_sqrt_of_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hpos : ∀ x ∈ U, 0 < f x) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (f x)) U := by
  intro x₀ hx₀
  exact ((Real.contDiffAt_sqrt (hpos x₀ hx₀).ne').comp x₀
    (hf.contDiffAt (hU.mem_nhds hx₀))).contDiffWithinAt

theorem contDiffOn_sqrt_modCharP_param {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) (P : H → Psub d hd)
    (hP_smooth : ∀ (r : Fin m) (a b : Fin (d r)),
      ContDiffOn ℝ ∞ (fun x => ((leviProj hd (P x) r : GL (Fin (d r)) ℝ) : MatG (d r)) a b) U) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (modCharP hd (P x))) U := by
  have hmod : ContDiffOn ℝ ∞ (fun x => modCharP hd (P x)) U := by
    unfold modCharP
    refine contDiffOn_prod fun r _ => ?_
    have hdet : ContDiffOn ℝ ∞ (fun x => ((leviProj hd (P x) r : GL (Fin (d r)) ℝ) : MatG (d r)).det) U :=
      contDiff_matrix_det.comp_contDiffOn (contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
        hP_smooth r a b)
    have hne : ∀ x ∈ U, ((leviProj hd (P x) r : GL (Fin (d r)) ℝ) : MatG (d r)).det ≠ 0 :=
      fun x _ => (Matrix.isUnits_det_units (leviProj hd (P x) r)).ne_zero
    have habs : ContDiffOn ℝ ∞ (fun x => |((leviProj hd (P x) r : GL (Fin (d r)) ℝ) : MatG (d r)).det|) U :=
      contDiffOn_abs_of_ne hU hdet hne
    exact contDiffOn_rpow_const_of_pos hU habs (fun x hx => abs_pos.mpr (hne x hx)) _
  exact contDiffOn_sqrt_of_pos hU hmod fun x _ => modCharP_pos hd (P x)

theorem contDiffOn_sigmaM_param {A : List WeilBlock} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) (M : H → LeviG (blockDim A))
    (hM_smooth : ∀ (r : Fin A.length) (a b : Fin (blockDim A r)),
      ContDiffOn ℝ ∞ (fun x => ((M x r : GL (Fin (blockDim A r)) ℝ) : MatG (blockDim A r)) a b) U)
    (v₀ : SmoothLevi A) (s : SignChoice A) :
    ContDiffOn ℝ ∞ (fun p : H × PolyVar A => (sigmaM A (M p.1) v₀).toFun s p.2)
      (U ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
  have h1_smooth : ∀ r : OneIdx A, ContDiffOn ℝ ∞ (fun x => leviOne (M x) r) U := fun r => by
    have heq : (fun x => leviOne (M x) r) =
        fun x => ((M x r.1 : GL (Fin (blockDim A r.1)) ℝ) : MatG (blockDim A r.1))
          (Fin.cast r.2.symm 0) (Fin.cast r.2.symm 0) := by
      funext x; unfold leviOne; rw [castGL_entry]
    rw [heq]; exact hM_smooth r.1 _ _
  have h2_smooth : ∀ (i : TwoIdx A) (a b : Fin 2),
      ContDiffOn ℝ ∞ (fun x => ((leviTwo (M x) i : RealG 2) : RM 2) a b) U := fun i a b => by
    have heq : (fun x => ((leviTwo (M x) i : RealG 2) : RM 2) a b) =
        fun x => ((M x i.1 : GL (Fin (blockDim A i.1)) ℝ) : MatG (blockDim A i.1))
          (Fin.cast i.2.symm a) (Fin.cast i.2.symm b) := by
      funext x; unfold leviTwo; rw [castGL_entry]
    rw [heq]; exact hM_smooth i.1 _ _
  have hdet_smooth : ∀ i : TwoIdx A, ContDiffOn ℝ ∞ (fun x => matDet (leviTwo (M x) i)) U := fun i => by
    have heq : (fun x => matDet (leviTwo (M x) i)) =
        fun x => ((leviTwo (M x) i : RealG 2) : RM 2) 0 0 * ((leviTwo (M x) i : RealG 2) : RM 2) 1 1 -
          ((leviTwo (M x) i : RealG 2) : RM 2) 0 1 * ((leviTwo (M x) i : RealG 2) : RM 2) 1 0 :=
      funext fun x => matDet_eq _
    rw [heq]
    exact ((h2_smooth i 0 0).mul (h2_smooth i 1 1)).sub ((h2_smooth i 0 1).mul (h2_smooth i 1 0))
  rintro ⟨x₀, w₀⟩ ⟨hx₀, hw₀⟩
  let W1 : OneIdx A → Set H := fun r =>
    if 0 < leviOne (M x₀) r then U ∩ (fun x => leviOne (M x) r) ⁻¹' Set.Ioi 0
    else U ∩ (fun x => leviOne (M x) r) ⁻¹' Set.Iio 0
  have hW1_open : ∀ r : OneIdx A, IsOpen (W1 r) := fun r => by
    unfold W1; split_ifs
    · exact isOpen_inter_preimage_of_continuousOn (h1_smooth r).continuousOn hU isOpen_Ioi
    · exact isOpen_inter_preimage_of_continuousOn (h1_smooth r).continuousOn hU isOpen_Iio
  have hW1_mem : ∀ r : OneIdx A, x₀ ∈ W1 r := fun r => by
    unfold W1; split_ifs with h
    · exact ⟨hx₀, h⟩
    · exact ⟨hx₀, lt_of_le_of_ne (not_lt.mp h) (leviOne_ne_zero (M x₀) r)⟩
  let W2 : TwoIdx A → Set H := fun i =>
    if 0 < matDet (leviTwo (M x₀) i) then U ∩ (fun x => matDet (leviTwo (M x) i)) ⁻¹' Set.Ioi 0
    else U ∩ (fun x => matDet (leviTwo (M x) i)) ⁻¹' Set.Iio 0
  have hW2_open : ∀ i : TwoIdx A, IsOpen (W2 i) := fun i => by
    unfold W2; split_ifs
    · exact isOpen_inter_preimage_of_continuousOn (hdet_smooth i).continuousOn hU isOpen_Ioi
    · exact isOpen_inter_preimage_of_continuousOn (hdet_smooth i).continuousOn hU isOpen_Iio
  have hW2_mem : ∀ i : TwoIdx A, x₀ ∈ W2 i := fun i => by
    unfold W2; split_ifs with h
    · exact ⟨hx₀, h⟩
    · exact ⟨hx₀, lt_of_le_of_ne (not_lt.mp h) (matDet_ne_zero (leviTwo (M x₀) i))⟩
  let W : Set H := U ∩ (⋂ r : OneIdx A, W1 r) ∩ (⋂ i : TwoIdx A, W2 i)
  have hW_open : IsOpen W :=
    (hU.inter (isOpen_iInter_of_finite hW1_open)).inter (isOpen_iInter_of_finite hW2_open)
  have hx₀W : x₀ ∈ W :=
    ⟨⟨hx₀, Set.mem_iInter.mpr hW1_mem⟩, Set.mem_iInter.mpr hW2_mem⟩
  have hW_sub : W ⊆ U := fun x hx => hx.1.1
  have hone_const : ∀ x ∈ W, oneChar A (M x) = oneChar A (M x₀) := by
    intro x hx
    unfold oneChar
    refine Finset.prod_congr rfl fun r _ => ?_
    have hxr : x ∈ W1 r := Set.mem_iInter.mp hx.1.2 r
    congr 2
    by_cases hp : 0 < leviOne (M x₀) r
    · simp only [W1, hp, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi] at hxr
      simp [sgnR, hp, hxr.2]
    · simp only [W1, hp, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio] at hxr
      have hnx : ¬ 0 < leviOne (M x) r := not_lt.mpr hxr.2.le
      have hx0lt : leviOne (M x₀) r < 0 := lt_of_le_of_ne (not_lt.mp hp) (leviOne_ne_zero (M x₀) r)
      simp [sgnR, hp, hnx, hxr.2, hx0lt]
  have hsign2 : ∀ x ∈ W, ∀ i : TwoIdx A,
      (0 < matDet (leviTwo (M x) i) ↔ 0 < matDet (leviTwo (M x₀) i)) := by
    intro x hx i
    have hxi : x ∈ W2 i := Set.mem_iInter.mp hx.2 i
    by_cases hp : 0 < matDet (leviTwo (M x₀) i)
    · simp only [W2, hp, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi] at hxi
      simp [hp, hxi.2]
    · simp only [W2, hp, ↓reduceIte, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio] at hxi
      have hnx : ¬ 0 < matDet (leviTwo (M x) i) := not_lt.mpr hxi.2.le
      simp [hp, hnx]
  have hpos_entry : ∀ (i : TwoIdx A) (a b : Fin 2),
      ContDiffOn ℝ ∞ (fun x => ((posify2 (leviTwo (M x) i) : RealG 2) : RM 2) a b) W := by
    intro i a b
    by_cases hp : 0 < matDet (leviTwo (M x₀) i)
    · refine ((h2_smooth i a b).mono hW_sub).congr fun x hx => ?_
      have hpx : 0 < matDet (leviTwo (M x) i) := (hsign2 x hx i).mpr hp
      rw [show posify2 (leviTwo (M x) i) = leviTwo (M x) i from ite_eq_left hpx]
    · have hmul : ContDiffOn ℝ ∞ (fun x => ((leviTwo (M x) i * epsGL : RealG 2) : RM 2) a b) W := by
        have heq : (fun x => ((leviTwo (M x) i * epsGL : RealG 2) : RM 2) a b) =
            fun x => ∑ k : Fin 2, ((leviTwo (M x) i : RealG 2) : RM 2) a k * epsMat k b :=
          funext fun x => Matrix.mul_apply
        rw [heq]
        exact ContDiffOn.sum fun k _ => ((h2_smooth i a k).mono hW_sub).mul contDiffOn_const
      refine hmul.congr fun x hx => ?_
      have hnx : ¬ 0 < matDet (leviTwo (M x) i) := fun h => hp ((hsign2 x hx i).mp h)
      rw [show posify2 (leviTwo (M x) i) = leviTwo (M x) i * epsGL from ite_eq_right hnx]
  have hα_smooth : ∀ i : TwoIdx A,
      ContDiffOn ℝ ∞ (fun x => alphaG (posify2 (leviTwo (M x) i))) W := fun i => by
    unfold alphaG
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hpos_entry i 0 0).add (hpos_entry i 1 1)).div_const 2)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hpos_entry i 1 0).sub (hpos_entry i 0 1)).div_const 2)).mul contDiffOn_const)
  have hβ_smooth : ∀ i : TwoIdx A,
      ContDiffOn ℝ ∞ (fun x => betaG (posify2 (leviTwo (M x) i))) W := fun i => by
    unfold betaG
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hpos_entry i 1 1).sub (hpos_entry i 0 0)).div_const 2)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hpos_entry i 0 1).add (hpos_entry i 1 0)).div_const 2)).mul contDiffOn_const)
  have hden_smooth : ∀ i : TwoIdx A,
      ContDiffOn ℝ ∞ (fun p : H × PolyVar A => diskDenB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
    intro i
    have hα : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => alphaG (posify2 (leviTwo (M p.1) i)))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (hα_smooth i).comp contDiffOn_fst fun p hp => hp.1
    have hβ : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => betaG (posify2 (leviTwo (M p.1) i)))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (hβ_smooth i).comp contDiffOn_fst fun p hp => hp.1
    have hw : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => p.2 i)
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff.comp
        contDiff_snd).contDiffOn
    cases hsi : s i
    · simp only [diskDenB, Bool.false_eq_true, ↓reduceIte, diskDenM]
      exact (hβ.mul hw).add hα
    · simp only [diskDenB, ↓reduceIte, diskDenP]
      exact ((Complex.conjCLE.contDiff.comp_contDiffOn hβ).mul hw).add
        (Complex.conjCLE.contDiff.comp_contDiffOn hα)
  have hden_ne : ∀ i : TwoIdx A, ∀ p ∈ W ×ˢ Metric.closedBall (0 : PolyVar A) 1,
      diskDenB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i) ≠ 0 := fun i p hp =>
    diskDenB_ne_zero (s i) (matDet_posify2_pos (leviTwo (M p.1) i)) (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hp.2 i)
  have hmob_smooth : ContDiffOn ℝ ∞
      (fun p : H × PolyVar A => fun i : TwoIdx A =>
        diskMobB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i))
      (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
    refine contDiffOn_pi.mpr fun i => ?_
    have hα : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => alphaG (posify2 (leviTwo (M p.1) i)))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (hα_smooth i).comp contDiffOn_fst fun p hp => hp.1
    have hβ : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => betaG (posify2 (leviTwo (M p.1) i)))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (hβ_smooth i).comp contDiffOn_fst fun p hp => hp.1
    have hw : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => p.2 i)
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoIdx A => ℂ) i).contDiff.comp
        contDiff_snd).contDiffOn
    have hinv : ContDiffOn ℝ ∞ (fun p : H × PolyVar A =>
        (diskDenB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i))⁻¹)
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (hden_smooth i).inv fun p hp => hden_ne i p hp
    cases hsi : s i
    · have hnum : ContDiffOn ℝ ∞ (fun p : H × PolyVar A =>
          starRingEnd ℂ (alphaG (posify2 (leviTwo (M p.1) i))) * p.2 i +
            starRingEnd ℂ (betaG (posify2 (leviTwo (M p.1) i))))
          (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
        ((Complex.conjCLE.contDiff.comp_contDiffOn hα).mul hw).add
          (Complex.conjCLE.contDiff.comp_contDiffOn hβ)
      refine (hnum.mul hinv).congr fun p _ => ?_
      simp [diskMobB, diskDenB, diskMobM, hsi, div_eq_mul_inv]
    · have hnum : ContDiffOn ℝ ∞ (fun p : H × PolyVar A =>
          alphaG (posify2 (leviTwo (M p.1) i)) * p.2 i + betaG (posify2 (leviTwo (M p.1) i)))
          (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
        (hα.mul hw).add hβ
      refine (hnum.mul hinv).congr fun p _ => ?_
      simp [diskMobB, diskDenB, diskMobP, hsi, div_eq_mul_inv]
  let s' : SignChoice A := fun i => flip2 (leviTwo (M x₀) i) (s i)
  have hmaps : MapsTo (fun p : H × PolyVar A => fun i : TwoIdx A =>
      diskMobB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i))
      (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) (Metric.closedBall (0 : PolyVar A) 1) := by
    intro p hp
    rw [mem_closedBall_polyVar_iff]
    intro i
    have hwi : p.2 i ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact mem_closedBall_polyVar_iff.mp hp.2 i
    have := diskMobB_mem_closedBall (s i) (matDet_posify2_pos (leviTwo (M p.1) i)) hwi
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hprod_smooth : ContDiffOn ℝ ∞ (fun p : H × PolyVar A =>
      ∏ i : TwoIdx A,
        ((|matDet (leviTwo (M p.1) i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
        epsSign2 (twoWeight A i) (leviTwo (M x₀) i) *
        ((diskDenB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i)) ^ (twoWeight A i))⁻¹)
      (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
    refine contDiffOn_prod fun i _ => ?_
    have habs : ContDiffOn ℝ ∞ (fun x => |matDet (leviTwo (M x) i)|) W :=
      contDiffOn_abs_of_ne hW_open ((hdet_smooth i).mono hW_sub)
        fun x _ => matDet_ne_zero (leviTwo (M x) i)
    have hrpow : ContDiffOn ℝ ∞ (fun x => |matDet (leviTwo (M x) i)| ^ ((twoWeight A i : ℝ) / 2)) W :=
      contDiffOn_rpow_const_of_pos hW_open habs
        (fun x _ => abs_pos.mpr (matDet_ne_zero (leviTwo (M x) i))) _
    have hfac1 : ContDiffOn ℝ ∞
        (fun p : H × PolyVar A => ((|matDet (leviTwo (M p.1) i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hrpow).comp contDiffOn_fst fun p hp => hp.1
    have hfac3 : ContDiffOn ℝ ∞
        (fun p : H × PolyVar A => ((diskDenB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i)) ^ (twoWeight A i))⁻¹)
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      ((hden_smooth i).pow (twoWeight A i)).inv fun p hp => pow_ne_zero _ (hden_ne i p hp)
    exact (hfac1.mul contDiffOn_const).mul hfac3
  have hloc : ContDiffOn ℝ ∞ (fun p : H × PolyVar A => (sigmaM A (M p.1) v₀).toFun s p.2)
      (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
    have hcomp : ContDiffOn ℝ ∞ (fun p : H × PolyVar A =>
        oneChar A (M x₀) *
          (∏ i : TwoIdx A,
            ((|matDet (leviTwo (M p.1) i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
            epsSign2 (twoWeight A i) (leviTwo (M x₀) i) *
            ((diskDenB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i)) ^ (twoWeight A i))⁻¹) *
          v₀.toFun s' (fun i => diskMobB (s i) (posify2 (leviTwo (M p.1) i)) (p.2 i)))
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      ((contDiffOn_const.mul hprod_smooth).mul ((v₀.smooth s').comp hmob_smooth hmaps))
    refine hcomp.congr fun p hp => ?_
    have hwn : ‖p.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
    simp only [sigmaM, ite_eq_left hwn, hone_const p.1 hp.1]
    have hflip : (fun i : TwoIdx A => flip2 (leviTwo (M p.1) i) (s i)) = s' :=
      funext fun i => by dsimp only [s']; unfold flip2; simp only [hsign2 p.1 hp.1 i]
    have heps : ∀ i : TwoIdx A, epsSign2 (twoWeight A i) (leviTwo (M p.1) i) =
        epsSign2 (twoWeight A i) (leviTwo (M x₀) i) := fun i => by
      unfold epsSign2; simp only [hsign2 p.1 hp.1 i]
    rw [hflip]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [heps i]
  have hnhds : W ×ˢ Metric.closedBall (0 : PolyVar A) 1 ∈
      𝓝[U ×ˢ Metric.closedBall (0 : PolyVar A) 1] (x₀, w₀) := by
    rw [mem_nhdsWithin]
    refine ⟨W ×ˢ Set.univ, hW_open.prod isOpen_univ, ⟨hx₀W, Set.mem_univ w₀⟩, ?_⟩
    rintro ⟨x, w⟩ ⟨⟨hxW, _⟩, ⟨_, hwcb⟩⟩
    exact ⟨hxW, hwcb⟩
  exact (hloc.contDiffWithinAt ⟨hx₀W, hw₀⟩).mono_of_mem_nhdsWithin hnhds

theorem isClosed_Psub {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    IsClosed (Psub d hd : Set (GL (Fin n) ℝ)) := by
  have heq : (Psub d hd : Set (GL (Fin n) ℝ)) =
      ⋂ p : {p : Fin n × Fin n // blockIdx hd p.2 < blockIdx hd p.1},
        {g : GL (Fin n) ℝ | (g : MatG n) p.1.1 p.1.2 = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    constructor
    · intro hg ⟨i, j⟩ hij; exact hg hij
    · intro hg i j hij; exact hg (i, j) hij
  rw [heq]
  exact isClosed_iInter fun p => isClosed_eq (continuous_entry p.1.1 p.1.2) continuous_const

theorem isClosed_mul_of_isClosed_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H K : Set G} (hH : IsClosed H) (hK : IsCompact K) :
    IsClosed (Set.image2 (· * ·) H K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hdisj : ∀ k ∈ K, g * k⁻¹ ∈ Hᶜ := fun k hk hmem => hg ⟨g * k⁻¹, hmem, k, hk, by group⟩
  have hopen : IsOpen {p : G × G | p.1 * p.2⁻¹ ∈ Hᶜ} :=
    hH.isOpen_compl.preimage (continuous_fst.mul continuous_snd.inv)
  have hsub : ({g} : Set G) ×ˢ K ⊆ {p : G × G | p.1 * p.2⁻¹ ∈ Hᶜ} := by
    rintro ⟨g', k⟩ ⟨hg', hk⟩
    dsimp only at hg' hk
    change g' * k⁻¹ ∈ Hᶜ
    rw [Set.mem_singleton_iff.mp hg']
    exact hdisj k hk
  obtain ⟨U, V, hUo, _, hgU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hopen hsub
  refine Filter.mem_of_superset (hUo.mem_nhds (Set.singleton_subset_iff.mp hgU)) fun x hx => ?_
  rintro ⟨h, hh, k, hk, rfl⟩
  have hmem : (h * k, k) ∈ {p : G × G | p.1 * p.2⁻¹ ∈ Hᶜ} := hUV (Set.mk_mem_prod hx (hKV hk))
  change (h * k) * k⁻¹ ∈ Hᶜ at hmem
  exact hmem (by simpa using hh)

def bruhatSupportSet {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    (φ : (OpenNIdx d hd → ℝ) → ℂ) : Set (GL (Fin n) ℝ) :=
  {g | ∃ hg : g ∈ openCell d hd, openNCoord hd (openCellU hg) ∈ tsupport φ}

theorem isClosed_bruhatSupportSet {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    {φ : (OpenNIdx d hd → ℝ) → ℂ} (hφ_comp : HasCompactSupport φ) :
    IsClosed (bruhatSupportSet d hd φ) := by
  let K : Set (GL (Fin n) ℝ) := (fun x => wP d hd * (openNGL hd x).1) '' tsupport φ
  have hK : IsCompact K :=
    hφ_comp.image (continuous_const.mul (continuous_openNGL_val hd))
  have heq : bruhatSupportSet d hd φ = Set.image2 (· * ·) (Psub d hd : Set (GL (Fin n) ℝ)) K := by
    ext g
    constructor
    · rintro ⟨hg, hx⟩
      refine ⟨(openCellP hg).1, (openCellP hg).2, wP d hd * (openCellU hg).1,
        ⟨openNCoord hd (openCellU hg), hx, by dsimp only; rw [openNGL_openNCoord]⟩, ?_⟩
      dsimp only
      rw [← mul_assoc, openCellP_mul_wP_mul_openCellU]
    · rintro ⟨p, hp, _, ⟨x, hx, rfl⟩, rfl⟩
      have hg : p * (wP d hd * (openNGL hd x).1) ∈ openCell d hd := by
        rw [← mul_assoc]; exact openCell_p_wP_u ⟨p, hp⟩ (openNGL hd x)
      refine ⟨hg, ?_⟩
      have hu : openCellU hg = openNGL hd x := by
        have h := (openCellP_openCellU_p_wP_u ⟨p, hp⟩ (openNGL hd x)).2
        have heq_g : (⟨p, hp⟩ : Psub d hd).1 * wP d hd * (openNGL hd x).1 =
            p * (wP d hd * (openNGL hd x).1) := mul_assoc _ _ _
        simpa [heq_g] using h
      rw [hu, openNCoord_openNGL]
      exact hx
  rw [heq]
  exact isClosed_mul_of_isClosed_isCompact (isClosed_Psub d hd) hK

def bruhatSectionFun (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ) (v₀ : SmoothLevi A)
    (g : GL (Fin n) ℝ) : SmoothLevi A := by
  classical
  exact if hg : g ∈ openCell (blockDim A) (sum_blockDim hdim) then
    ((Real.sqrt (modCharP (sum_blockDim hdim) (openCellP hg)) : ℝ) : ℂ) •
      (φ (openNCoord (sum_blockDim hdim) (openCellU hg)) •
        sigmaM A (leviProj (sum_blockDim hdim) (openCellP hg)) v₀)
  else 0

theorem bruhatSectionFun_eq_zero_of_notMem_support (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ) (v₀ : SmoothLevi A)
    {g : GL (Fin n) ℝ} (hg : g ∉ bruhatSupportSet (blockDim A) (sum_blockDim hdim) φ) :
    bruhatSectionFun A hdim φ v₀ g = 0 := by
  classical
  unfold bruhatSectionFun
  by_cases hc : g ∈ openCell (blockDim A) (sum_blockDim hdim)
  · rw [dite_eq_left hc]
    have hnot : openNCoord (sum_blockDim hdim) (openCellU hc) ∉ tsupport φ :=
      fun h => hg ⟨hc, h⟩
    have hφ0 : φ (openNCoord (sum_blockDim hdim) (openCellU hc)) = 0 :=
      not_not.mp fun hne => hnot (subset_tsupport φ hne)
    rw [hφ0, zero_smul, smul_zero]
  · exact dite_eq_right hc

theorem bruhatSectionFun_equiv (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ) (v₀ : SmoothLevi A) :
    IsParabolicEquiv hdim (bruhatSectionFun A hdim φ v₀) := by
  classical
  intro p g
  by_cases hg : g ∈ openCell (blockDim A) (sum_blockDim hdim)
  · have hpg : (p : GL (Fin n) ℝ) * g ∈ openCell (blockDim A) (sum_blockDim hdim) :=
      openCell_mul_left_P p hg
    have hPU := openCellP_mul_left_P p hg
    simp only [bruhatSectionFun, hg, hpg, ↓reduceDIte, hPU.1, hPU.2]
    rw [modCharP_mul, Real.sqrt_mul (modCharP_pos _ p).le, Complex.ofReal_mul,
      map_mul, sigmaM_mul A, sigmaM_smul, sigmaM_smul, smul_smul, smul_smul, smul_smul]
  · have hpg : (p : GL (Fin n) ℝ) * g ∉ openCell (blockDim A) (sum_blockDim hdim) := by
      rw [openCell_mul_left_P_iff]; exact hg
    simp only [bruhatSectionFun, hg, hpg, ↓reduceDIte, sigmaM_zero, smul_zero]

theorem bruhatSectionFun_smooth (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ) (v₀ : SmoothLevi A) :
    IsSmoothInd A (bruhatSectionFun A hdim φ v₀) := by
  classical
  intro s
  rintro ⟨M₀, w₀⟩ ⟨hM₀, hw₀⟩
  let g₀ : GL (Fin n) ℝ := (show IsUnit (Matrix.of M₀) from hM₀).unit
  by_cases hg₀ : g₀ ∈ openCell (blockDim A) (sum_blockDim hdim)
  · let U := openCellFun (blockDim A) (sum_blockDim hdim)
    have hUo : IsOpen U := isOpen_openCellFun (blockDim A) (sum_blockDim hdim)
    have hM₀U : M₀ ∈ U := by
      refine ⟨hM₀, ?_⟩
      have h' : ((g₀ * (wP (blockDim A) (sum_blockDim hdim))⁻¹ : GL (Fin n) ℝ) : MatG n) ∈
          lduMatSet (blockDim A) (sum_blockDim hdim) := hg₀
      rw [Units.val_mul] at h'
      exact h'
    have hP_smooth : ∀ (r : Fin A.length) (a b : Fin (blockDim A r)),
        ContDiffOn ℝ ∞ (fun M : MatFun n =>
          ((leviProj (sum_blockDim hdim) (openCellPFun (blockDim A) (sum_blockDim hdim) M) r :
            GL (Fin (blockDim A r)) ℝ) : MatG (blockDim A r)) a b) U := by
      intro r a b
      exact contDiffOn_openCellPFun_entry (blockDim A) (sum_blockDim hdim)
        (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, a⟩)
        (blockEquiv (blockDim A) (sum_blockDim hdim) ⟨r, b⟩)
    have hsqrt_smooth : ContDiffOn ℝ ∞ (fun p : MatFun n × PolyVar A =>
        ((Real.sqrt (modCharP (sum_blockDim hdim)
          (openCellPFun (blockDim A) (sum_blockDim hdim) p.1)) : ℝ) : ℂ))
        (U ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_sqrt_modCharP_param (sum_blockDim hdim) hUo
          (openCellPFun (blockDim A) (sum_blockDim hdim)) hP_smooth)).comp
        contDiffOn_fst fun p hp => hp.1
    have hφ_comp_smooth : ContDiffOn ℝ ∞ (fun p : MatFun n × PolyVar A =>
        φ (openNCoord (sum_blockDim hdim) (openCellUFun (blockDim A) (sum_blockDim hdim) p.1)))
        (U ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      (hφ_smooth.comp_contDiffOn (contDiffOn_openCellUFun_coord (blockDim A) (sum_blockDim hdim))).comp
        contDiffOn_fst fun p hp => hp.1
    have hsig_smooth : ContDiffOn ℝ ∞ (fun p : MatFun n × PolyVar A =>
        (sigmaM A (leviProj (sum_blockDim hdim)
          (openCellPFun (blockDim A) (sum_blockDim hdim) p.1)) v₀).toFun s p.2)
        (U ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      contDiffOn_sigmaM_param hUo
        (fun M => leviProj (sum_blockDim hdim) (openCellPFun (blockDim A) (sum_blockDim hdim) M))
        hP_smooth v₀ s
    have hloc : ContDiffOn ℝ ∞ (extInd A (bruhatSectionFun A hdim φ v₀) s)
        (U ×ˢ Metric.closedBall (0 : PolyVar A) 1) := by
      refine (hsqrt_smooth.mul (hφ_comp_smooth.mul hsig_smooth)).congr fun p hp => ?_
      rcases p with ⟨M, w⟩
      have hMU : M ∈ openCellFun (blockDim A) (sum_blockDim hdim) := hp.1
      have hM : IsUnit (Matrix.of M) := hMU.1
      have hg : hM.unit ∈ openCell (blockDim A) (sum_blockDim hdim) :=
        mem_openCell_of_mem_openCellFun hMU
      have hPeq : openCellPFun (blockDim A) (sum_blockDim hdim) M = openCellP hg :=
        dite_eq_left hMU
      have hUeq : openCellUFun (blockDim A) (sum_blockDim hdim) M = openCellU hg :=
        dite_eq_left hMU
      simp only [extInd, hM, ↓reduceDIte, bruhatSectionFun, hg, SmoothLevi.smul_toFun, hPeq, hUeq]
    have hnhds : U ×ˢ Metric.closedBall (0 : PolyVar A) 1 ∈
        𝓝[Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1] (M₀, w₀) := by
      rw [mem_nhdsWithin]
      refine ⟨U ×ˢ Set.univ, hUo.prod isOpen_univ, ⟨hM₀U, Set.mem_univ w₀⟩, ?_⟩
      rintro ⟨M, w⟩ ⟨⟨hMU, _⟩, ⟨_, hwcb⟩⟩
      exact ⟨hMU, hwcb⟩
    exact (hloc.contDiffWithinAt ⟨hM₀U, hw₀⟩).mono_of_mem_nhdsWithin hnhds
  · let S := bruhatSupportSet (blockDim A) (sum_blockDim hdim) φ
    have hSo : IsOpen Sᶜ := (isClosed_bruhatSupportSet (blockDim A) (sum_blockDim hdim) hφ_comp).isOpen_compl
    have hg₀S : g₀ ∈ Sᶜ := fun h => hg₀ h.1
    rw [Units.isInducing_embedProduct.isOpen_iff] at hSo
    obtain ⟨O, hOo, hOS⟩ := hSo
    let toProd : MatFun n → MatG n × (MatG n)ᵐᵒᵖ :=
      fun M => (Matrix.of M, MulOpposite.op (Matrix.of M)⁻¹)
    have htoProd_cont : ContinuousOn toProd (Selberg.Automorphic.Arch.unitSet n) := by
      have h1 : Continuous fun M : MatFun n => (Matrix.of M : MatG n) := continuous_id
      have h2 : ContinuousOn (fun M : MatFun n => ((Matrix.of M)⁻¹ : MatG n))
          (Selberg.Automorphic.Arch.unitSet n) := by
        change ContinuousOn (fun M : MatFun n => fun i j => (Matrix.of M)⁻¹ i j)
          (Selberg.Automorphic.Arch.unitSet n)
        rw [continuousOn_pi]
        intro i
        rw [continuousOn_pi]
        intro j
        exact (contDiffOn_matrix_inv_entry i j).continuousOn.mono fun M hM =>
          (Matrix.isUnit_iff_isUnit_det (Matrix.of M)).mp hM
      exact h1.continuousOn.prodMk (MulOpposite.continuous_op.comp_continuousOn h2)
    let W : Set (MatFun n) := Selberg.Automorphic.Arch.unitSet n ∩ toProd ⁻¹' O
    have hWo : IsOpen W :=
      isOpen_inter_preimage_of_continuousOn htoProd_cont Selberg.Automorphic.Arch.isOpen_unitSet hOo
    have htoProd_eq : ∀ (M : MatFun n) (hM : IsUnit (Matrix.of M)),
        toProd M = Units.embedProduct (MatG n) hM.unit := by
      intro M hM
      apply Prod.ext
      · rfl
      · apply MulOpposite.unop_injective
        change (Matrix.of M)⁻¹ = ((hM.unit⁻¹ : GL (Fin n) ℝ) : MatG n)
        let _ := Units.invertible hM.unit
        rw [Matrix.coe_units_inv]
        rfl
    have hM₀W : M₀ ∈ W := by
      refine ⟨hM₀, ?_⟩
      change toProd M₀ ∈ O
      rw [htoProd_eq M₀ hM₀]
      have : g₀ ∈ Units.embedProduct (MatG n) ⁻¹' O := hOS.symm ▸ hg₀S
      exact this
    have hzero : ∀ p ∈ W ×ˢ Metric.closedBall (0 : PolyVar A) 1,
        extInd A (bruhatSectionFun A hdim φ v₀) s p = 0 := by
      rintro ⟨M, w⟩ ⟨⟨hM, hMO⟩, _⟩
      have hM' : IsUnit (Matrix.of M) := hM
      have hgS : hM'.unit ∉ S := by
        have h1 : hM'.unit ∈ Units.embedProduct (MatG n) ⁻¹' O := by
          change Units.embedProduct (MatG n) hM'.unit ∈ O
          rw [← htoProd_eq M hM']
          exact hMO
        have h2 : hM'.unit ∈ Sᶜ := hOS ▸ h1
        exact h2
      simp only [extInd, hM', ↓reduceDIte,
        bruhatSectionFun_eq_zero_of_notMem_support A hdim φ v₀ hgS]
      rfl
    have hloc : ContDiffOn ℝ ∞ (extInd A (bruhatSectionFun A hdim φ v₀) s)
        (W ×ˢ Metric.closedBall (0 : PolyVar A) 1) :=
      contDiffOn_const.congr hzero
    have hnhds : W ×ˢ Metric.closedBall (0 : PolyVar A) 1 ∈
        𝓝[Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1] (M₀, w₀) := by
      rw [mem_nhdsWithin]
      refine ⟨W ×ˢ Set.univ, hWo.prod isOpen_univ, ⟨hM₀W, Set.mem_univ w₀⟩, ?_⟩
      rintro ⟨M, w⟩ ⟨⟨hMW, _⟩, ⟨_, hwcb⟩⟩
      exact ⟨hMW, hwcb⟩
    exact (hloc.contDiffWithinAt ⟨hM₀W, hw₀⟩).mono_of_mem_nhdsWithin hnhds

def bruhatSection (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v₀ : SmoothLevi A) : IndSmooth n A hdim where
  toFun := bruhatSectionFun A hdim φ v₀
  smooth := bruhatSectionFun_smooth A hdim φ hφ_smooth hφ_comp v₀
  equiv := bruhatSectionFun_equiv A hdim φ v₀

theorem bruhatSection_apply_openCell (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v₀ : SmoothLevi A) {g : GL (Fin n) ℝ}
    (hg : g ∈ openCell (blockDim A) (sum_blockDim hdim)) :
    bruhatSection A hdim φ hφ_smooth hφ_comp v₀ g =
      ((Real.sqrt (modCharP (sum_blockDim hdim) (openCellP hg)) : ℝ) : ℂ) •
        (φ (openNCoord (sum_blockDim hdim) (openCellU hg)) •
          sigmaM A (leviProj (sum_blockDim hdim) (openCellP hg)) v₀) := by
  classical
  change bruhatSectionFun A hdim φ v₀ g = _
  unfold bruhatSectionFun
  exact dite_eq_left hg

theorem bruhatSection_apply_p_wP_u (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v₀ : SmoothLevi A)
    (p : Psub (blockDim A) (sum_blockDim hdim))
    (u : NOpen (blockDim A) (sum_blockDim hdim)) :
    bruhatSection A hdim φ hφ_smooth hφ_comp v₀
      (p.1 * wP (blockDim A) (sum_blockDim hdim) * u.1) =
      ((Real.sqrt (modCharP (sum_blockDim hdim) p) : ℝ) : ℂ) •
        (φ (openNCoord (sum_blockDim hdim) u) •
          sigmaM A (leviProj (sum_blockDim hdim) p) v₀) := by
  have hg := openCell_p_wP_u p u
  have hPU := openCellP_openCellU_p_wP_u p u
  rw [bruhatSection_apply_openCell A hdim φ hφ_smooth hφ_comp v₀ hg, hPU.1, hPU.2]

theorem embedPS_bruhatSection_p_wP_u (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v₀ : SmoothLevi A)
    (p : Psub (blockDim A) (sum_blockDim hdim))
    (u : NOpen (blockDim A) (sum_blockDim hdim)) :
    embedPS A hdim (bruhatSection A hdim φ hφ_smooth hφ_comp v₀)
      (p.1 * wP (blockDim A) (sum_blockDim hdim) * u.1) =
      ((Real.sqrt (modCharP (sum_blockDim hdim) p) : ℝ) : ℂ) *
        φ (openNCoord (sum_blockDim hdim) u) *
        evalOne A (sigmaM A (leviProj (sum_blockDim hdim) p) v₀) := by
  rw [embedPS_apply, bruhatSection_apply_p_wP_u, evalOne_smul, evalOne_smul, mul_assoc]

theorem embedPS_bruhatSection_pureTensor_p_wP_u (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (p : Psub (blockDim A) (sum_blockDim hdim))
    (u : NOpen (blockDim A) (sum_blockDim hdim)) :
    embedPS A hdim (bruhatSection A hdim φ hφ_smooth hφ_comp (pureTensor A v))
      (p.1 * wP (blockDim A) (sum_blockDim hdim) * u.1) =
      ((Real.sqrt (modCharP (sum_blockDim hdim) p) : ℝ) : ℂ) *
        φ (openNCoord (sum_blockDim hdim) u) *
        ((∏ r : OneIdx A,
          ((sgnR (leviOne (leviProj (sum_blockDim hdim) p) r) : ℂ) ^ (blockSign A r.1).toNat) *
            blockOneVal v r) *
        (∏ i : TwoIdx A,
          psiEmbed (twoWeight A i) (blockTwoVal v i)
            (leviTwo (leviProj (sum_blockDim hdim) p) i))) := by
  rw [embedPS_bruhatSection_p_wP_u, evalOne_sigmaM_pureTensor]

theorem embedPS_bruhatSection_w0_mul_with_levi (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (uM : NMOpen (blockDim A) (sum_blockDim hdim))
    (uU : NOpen (blockDim A) (sum_blockDim hdim)) :
    ∃ M : LeviG (blockDim A),
      wP (blockDim A) (sum_blockDim hdim) * uM.1 *
        (wP (blockDim A) (sum_blockDim hdim))⁻¹ = blockDiagGL (sum_blockDim hdim) M ∧
      (∀ r : Fin A.length, M r ∈ UnipN (blockDim A r)) ∧
      embedPS A hdim (bruhatSection A hdim φ hφ_smooth hφ_comp (pureTensor A v))
        (w0GL n * uM.1 * uU.1) =
        φ (openNCoord (sum_blockDim hdim) uU) *
          ((∏ r : OneIdx A, blockOneVal v r) *
          (∏ i : TwoIdx A,
            psiEmbed (twoWeight A i) (blockTwoVal v i)
              (permGL (Fin.revPerm (n := 2)) * leviTwo M i))) := by
  obtain ⟨M, hM_conj, hM_unip⟩ := conj_wP_NMOpen_eq_blockDiag (blockDim A) (sum_blockDim hdim) uM
  let wM_levi : LeviG (blockDim A) := fun r => permGL (Fin.revPerm (n := blockDim A r))
  let p_levi : LeviG (blockDim A) := fun r => wM_levi r * M r
  let p : Psub (blockDim A) (sum_blockDim hdim) :=
    ⟨blockDiagGL (sum_blockDim hdim) p_levi, blockDiagGL_mem_Psub (sum_blockDim hdim) p_levi⟩
  have hp_eq : w0GL n * uM.1 * uU.1 = p.1 * wP (blockDim A) (sum_blockDim hdim) * uU.1 := by
    have h1 : w0GL n = blockDiagGL (sum_blockDim hdim) wM_levi * wP (blockDim A) (sum_blockDim hdim) := by
      rw [← w0_mul_wP_inv_eq_blockDiag (blockDim A) (sum_blockDim hdim)]; group
    have h2 : wP (blockDim A) (sum_blockDim hdim) * uM.1 =
        blockDiagGL (sum_blockDim hdim) M * wP (blockDim A) (sum_blockDim hdim) := by
      rw [← hM_conj]; group
    have h3 : blockDiagGL (sum_blockDim hdim) wM_levi * blockDiagGL (sum_blockDim hdim) M = p.1 :=
      (map_mul (blockDiagGL (sum_blockDim hdim)) wM_levi M).symm
    calc w0GL n * uM.1 * uU.1
        = blockDiagGL (sum_blockDim hdim) wM_levi * (wP (blockDim A) (sum_blockDim hdim) * uM.1) * uU.1 := by
          rw [h1]; group
      _ = blockDiagGL (sum_blockDim hdim) wM_levi *
            (blockDiagGL (sum_blockDim hdim) M * wP (blockDim A) (sum_blockDim hdim)) * uU.1 := by
          rw [h2]
      _ = p.1 * wP (blockDim A) (sum_blockDim hdim) * uU.1 := by
          rw [← mul_assoc, h3]
  have hmod1 : modCharP (sum_blockDim hdim) p = 1 := by
    unfold modCharP
    refine Finset.prod_eq_one fun r _ => ?_
    rw [leviProj_blockDiagGL]
    have hdet_w : |(wM_levi r : MatG (blockDim A r)).det| = 1 := by
      have hK : wM_levi r ∈ Ksub (blockDim A r) := permGL_mem_Ksub _
      have hsq : ((wM_levi r : MatG (blockDim A r)).det) ^ 2 = 1 := by
        have h1 := congrArg Matrix.det (show (wM_levi r : MatG (blockDim A r))ᵀ *
            (wM_levi r : MatG (blockDim A r)) = 1 from hK)
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
        simpa [sq] using h1
      have := sq_abs (wM_levi r : MatG (blockDim A r)).det
      nlinarith [abs_nonneg (wM_levi r : MatG (blockDim A r)).det]
    have hdet_M : (M r : MatG (blockDim A r)).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (hM_unip r).1]
      exact Finset.prod_eq_one fun a _ => (hM_unip r).2 a
    change |((wM_levi r : MatG (blockDim A r)) * (M r : MatG (blockDim A r))).det| ^ _ = 1
    rw [Matrix.det_mul, hdet_M, mul_one, hdet_w, Real.one_rpow]
  refine ⟨M, hM_conj, hM_unip, ?_⟩
  rw [hp_eq, embedPS_bruhatSection_pureTensor_p_wP_u, hmod1, Real.sqrt_one, Complex.ofReal_one,
    one_mul, leviProj_blockDiagGL]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : leviOne p_levi r = 1 := by
      unfold leviOne
      rw [castGL_entry]
      change (permMat (Fin.revPerm (n := blockDim A r.1)) * (M r.1 : MatG (blockDim A r.1)))
        (Fin.cast r.2.symm 0) (Fin.cast r.2.symm 0) = 1
      rw [permMat_mul_left_apply]
      have hrev0 : (Fin.revPerm (n := blockDim A r.1))⁻¹ (Fin.cast r.2.symm 0) = Fin.cast r.2.symm 0 := by
        apply Fin.ext; simp only [Fin.val_cast, Fin.val_zero]; omega
      rw [hrev0]
      exact (hM_unip r.1).2 _
    rw [h1, sgnR_one, Complex.ofReal_one, one_pow, one_mul]
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    unfold leviTwo
    apply Units.ext
    ext a b
    rw [castGL_entry]
    change (permMat (Fin.revPerm (n := blockDim A i.1)) * (M i.1 : MatG (blockDim A i.1))) _ _ =
      (permMat (Fin.revPerm (n := 2)) * (leviTwo M i : RM 2)) a b
    rw [permMat_mul_left_apply, permMat_mul_left_apply]
    unfold leviTwo
    rw [castGL_entry]
    refine congrArg (fun x => (M i.1 : MatG (blockDim A i.1)) x (Fin.cast i.2.symm b)) ?_
    apply Fin.ext
    change ((Fin.cast i.2.symm a).rev : Fin (blockDim A i.1)).val = (Fin.cast i.2.symm a.rev).val
    simp only [Fin.val_rev, Fin.val_cast]
    have hi : blockDim A i.1 = 2 := i.2
    omega

theorem embedPS_bruhatSection_w0_mul (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (sum_blockDim hdim) → ℝ) → ℂ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_comp : HasCompactSupport φ)
    (v : ∀ r : Fin A.length, BlockVec (A.get r))
    (uM : NMOpen (blockDim A) (sum_blockDim hdim))
    (uU : NOpen (blockDim A) (sum_blockDim hdim)) :
    ∃ M : LeviG (blockDim A),
      (∀ r : Fin A.length, M r ∈ UnipN (blockDim A r)) ∧
      embedPS A hdim (bruhatSection A hdim φ hφ_smooth hφ_comp (pureTensor A v))
        (w0GL n * uM.1 * uU.1) =
        φ (openNCoord (sum_blockDim hdim) uU) *
          ((∏ r : OneIdx A, blockOneVal v r) *
          (∏ i : TwoIdx A,
            psiEmbed (twoWeight A i) (blockTwoVal v i)
              (permGL (Fin.revPerm (n := 2)) * leviTwo M i))) := by
  obtain ⟨M, _, hM, heq⟩ := embedPS_bruhatSection_w0_mul_with_levi A hdim φ hφ_smooth hφ_comp v uM uU
  exact ⟨M, hM, heq⟩

end OpenBruhatSection

section GlobalAssembleBridge

variable {n : ℕ}

theorem embedPS_B_exp {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (f : IndSmooth n A hdim)
    {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) (g : GL (Fin n) ℝ) :
    embedPS A hdim f (b * g) =
      (∏ i : Fin n, Complex.exp ((nuPaired A hdim i + ((n : ℝ) - 1 - 2 * i.val) / 2) *
        Real.log ((b : MatG n) i i))) * embedPS A hdim f g :=
  embedPS_B hexp f hb g

theorem casR_embedPS_hcScalar {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (f : IndSmooth n A hdim) {k : ℕ} (hk : 1 ≤ k) :
    casR k (embedPS A hdim f) =
      Selberg.Induction.ArchModel.hcScalar n k (A.flatMap WeilBlock.weights) •
        embedPS A hdim f :=
  casR_embedPS hexp f hk

theorem embedPS_rTr_scalar_trivial {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hcent : (A.map WeilBlock.detSign).sum % 2 = 0)
    (z : ℝˣ) (x : GL (Fin n) ℝ)
    (hx : (x : MatG n) = Matrix.scalar (Fin n) (z : ℝ))
    (f : IndSmooth n A hdim) :
    rTr x (embedPS A hdim f) = embedPS A hdim f := by
  have hx' : (x : MatG n) = (z : ℝ) • (1 : MatG n) := by
    rw [hx]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
  rw [← embedPS_R_inf A hdim x f, R_inf_scalar_trivial hcent z.ne_zero hx' f]

theorem expGL_add_smul_ind (a b : ℝ) (X : MatG n) :
    expGL ((a + b) • X) = expGL (a • X) * expGL (b • X) := by
  apply Units.ext
  change NormedSpace.exp ((a + b) • X) = NormedSpace.exp (a • X) * NormedSpace.exp (b • X)
  rw [add_smul]
  exact Matrix.exp_add_of_commute (a • X) (b • X) (((Commute.refl X).smul_left a).smul_right b)

theorem expGL_zero_ind (X : MatG n) : expGL ((0 : ℝ) • X) = 1 := by
  rw [zero_smul]
  exact Selberg.Automorphic.Arch.expGL_zero

theorem continuous_exp_smul_ind (X : MatG n) :
    Continuous fun t : ℝ => (NormedSpace.exp (t • X) : MatG n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rw [continuous_iff_continuousAt]
  intro t₀
  have hfun : (fun t : ℝ => (NormedSpace.exp (t • X) : MatG n) i j) =
      fun t => ∑ k : Fin n,
        (NormedSpace.exp (t₀ • X) : MatG n) i k *
          (NormedSpace.exp ((t - t₀) • X) : MatG n) k j := by
    funext t
    have hmul : (NormedSpace.exp (t • X) : MatG n) =
        NormedSpace.exp (t₀ • X) * NormedSpace.exp ((t - t₀) • X) := by
      have h1 := Matrix.exp_add_of_commute (t₀ • X) ((t - t₀) • X)
        (((Commute.refl X).smul_left t₀).smul_right (t - t₀))
      rw [← add_smul, add_sub_cancel] at h1
      exact h1
    rw [hmul, Matrix.mul_apply]
  rw [hfun]
  refine tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ?_
  have hd : HasDerivAt (fun h : ℝ => (NormedSpace.exp (h • X) : MatG n) k j) (X k j) 0 :=
    hasDerivAt_exp_entry X k j
  have hsub : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    simpa [sub_self] using (tendsto_id (x := 𝓝 t₀)).sub (tendsto_const_nhds (x := t₀))
  have hcomp := hd.continuousAt.tendsto.comp hsub
  simpa [Function.comp_def, sub_self] using hcomp

theorem continuous_expGL_ind (X : MatG n) :
    Continuous fun t : ℝ => expGL (t • X) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_exp_smul_ind X, ?_⟩
  have hinv : (fun t : ℝ => (((expGL (t • X))⁻¹ : GL (Fin n) ℝ) : MatG n)) =
      fun t => NormedSpace.exp ((-t) • X) := by
    funext t
    have hmul : expGL (t • X) * expGL ((-t) • X) = 1 := by
      rw [← expGL_add_smul_ind, add_neg_cancel, expGL_zero_ind]
    have hinv_eq : (expGL (t • X))⁻¹ = expGL ((-t) • X) :=
      inv_eq_of_mul_eq_one_right hmul
    rw [hinv_eq]
    rfl
  rw [hinv]
  exact (continuous_exp_smul_ind X).comp continuous_neg

theorem J_inf_lieInf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (X : MatG n) (f : IndSmooth n A hdim) :
    J_inf (lieInf X f) = lieInf X (J_inf f) := by
  ext g s w hw
  have hwcb : w ∈ Metric.closedBall (0 : PolyVar A) 1 := Metric.ball_subset_closedBall hw
  have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwcb
  have hwc_cb : (fun i => starRingEnd ℂ (w i)) ∈ Metric.closedBall (0 : PolyVar A) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_conj_polyVar]
    exact hwn
  rw [J_inf_apply, lieInf_toFun_eq_R X (J_inf f) g s hwcb]
  simp only [JM, R, J_inf_apply]
  rw [lieInf_toFun_eq_R X f g (fun i => !s i) hwc_cb]
  simp only [R]
  have hd : HasDerivAt
      (fun t : ℝ => (f (g * expGL (t • X))).toFun (fun i => !s i) (fun i => starRingEnd ℂ (w i)))
      (deriv (fun t : ℝ =>
        (f (g * expGL (t • X))).toFun (fun i => !s i) (fun i => starRingEnd ℂ (w i))) 0) 0 := by
    have h1 := hasDerivAt_ind_curve f X g (fun i => !s i) hwc_cb
    rwa [h1.deriv]
  have hdc : HasDerivAt
      (fun t : ℝ => starRingEnd ℂ
        ((f (g * expGL (t • X))).toFun (fun i => !s i) (fun i => starRingEnd ℂ (w i))))
      (starRingEnd ℂ
        (deriv (fun t : ℝ =>
          (f (g * expGL (t • X))).toFun (fun i => !s i) (fun i => starRingEnd ℂ (w i))) 0)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd
  exact hdc.deriv.symm

theorem innerM_self_re_le_constLevi {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (F : SmoothLevi A) :
    (innerM A F F).re ≤ constLevi A * supNormLevi F ^ 2 := by
  have h1 := matrixCoeff_levi_bound hwt 1 F F
  rw [sigmaM_one] at h1
  have hprod : (∏ r : Fin A.length, XiR (blockDim A r) ((1 : LeviG (blockDim A)) r)) = 1 :=
    Finset.prod_eq_one fun r _ => XiR_one
  rw [hprod, mul_one] at h1
  calc (innerM A F F).re ≤ ‖innerM A F F‖ := Complex.re_le_norm _
    _ ≤ constLevi A * supNormLevi F * supNormLevi F := h1
    _ = constLevi A * supNormLevi F ^ 2 := by ring

theorem innerInf_self_re_le_constLevi {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f : IndSmooth n A hdim) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ k : Ksub n, supNormLevi (f k) ≤ M) :
    (innerInf f f).re ≤ constLevi A * M ^ 2 := by
  have hint : Integrable (fun k : Ksub n => innerM A (f k) (f k)) (haarK n) :=
    ((continuous_innerM_ind hwt f f).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_int : Integrable (fun k : Ksub n => (innerM A (f k) (f k)).re) (haarK n) :=
    (Complex.continuous_re.comp ((continuous_innerM_ind hwt f f).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change RCLike.re (∫ k : Ksub n, innerM A (f k) (f k) ∂haarK n) ≤ constLevi A * M ^ 2
  rw [← integral_re hint]
  have hle : ∀ k : Ksub n, (innerM A (f k) (f k)).re ≤ constLevi A * M ^ 2 := fun k => by
    have h1 := innerM_self_re_le_constLevi hwt (f k)
    have h2 : supNormLevi (f k) ^ 2 ≤ M ^ 2 := by
      have hnn := supNormLevi_nonneg (f k)
      nlinarith [hfM k]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (constLevi_nonneg A))
  calc ∫ k : Ksub n, (innerM A (f k) (f k)).re ∂haarK n
      ≤ ∫ _ : Ksub n, constLevi A * M ^ 2 ∂haarK n :=
        integral_mono hre_int (integrable_const _) hle
    _ = constLevi A * M ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]

structure IndHilbert (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) where
  val : IndSmooth n A hdim

namespace IndHilbert

variable {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
  {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

instance : Zero (IndHilbert n A hdim hwt) := ⟨⟨0⟩⟩
instance : Add (IndHilbert n A hdim hwt) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg (IndHilbert n A hdim hwt) := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub (IndHilbert n A hdim hwt) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℂ (IndHilbert n A hdim hwt) := ⟨fun c u => ⟨c • u.val⟩⟩

instance : AddCommGroup (IndHilbert n A hdim hwt) where
  add_assoc u v w := by cases u; cases v; cases w; exact congrArg IndHilbert.mk (add_assoc _ _ _)
  zero_add u := by cases u; exact congrArg IndHilbert.mk (zero_add _)
  add_zero u := by cases u; exact congrArg IndHilbert.mk (add_zero _)
  neg_add_cancel u := by cases u; exact congrArg IndHilbert.mk (neg_add_cancel _)
  add_comm u v := by cases u; exact congrArg IndHilbert.mk (add_comm _ _)
  sub_eq_add_neg u v := by cases u; cases v; exact congrArg IndHilbert.mk (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (IndHilbert n A hdim hwt) where
  one_smul u := by cases u; exact congrArg IndHilbert.mk (one_smul ℂ _)
  mul_smul c₁ c₂ u := by cases u; exact congrArg IndHilbert.mk (mul_smul c₁ c₂ _)
  smul_zero c := congrArg IndHilbert.mk (smul_zero c)
  smul_add c u v := by cases u; cases v; exact congrArg IndHilbert.mk (smul_add c _ _)
  add_smul c₁ c₂ u := by cases u; exact congrArg IndHilbert.mk (add_smul c₁ c₂ _)
  zero_smul u := by cases u; exact congrArg IndHilbert.mk (zero_smul ℂ _)

@[instance_reducible]
def innerCore (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    InnerProductSpace.Core ℂ (IndHilbert n A hdim hwt) where
  inner u v := innerInf v.val u.val
  conj_inner_symm u v := innerInf_conj_symm u.val v.val
  re_inner_nonneg u := innerInf_self_nonneg hwt u.val
  definite u hu := by
    cases u with | mk f =>
    exact congrArg IndHilbert.mk ((innerInf_self_eq_zero_iff hwt f).mp hu)
  add_left u v w := innerInf_add_right hwt w.val u.val v.val
  smul_left u v c := innerInf_smul_right c v.val u.val

instance : NormedAddCommGroup (IndHilbert n A hdim hwt) :=
  (innerCore n A hdim hwt).toNormedAddCommGroup

instance : InnerProductSpace ℂ (IndHilbert n A hdim hwt) :=
  InnerProductSpace.ofCore (innerCore n A hdim hwt).toCore

theorem norm_sq_eq (u : IndHilbert n A hdim hwt) :
    ‖u‖ ^ 2 = (innerInf u.val u.val).re := by
  have h : RCLike.re (@inner ℂ (IndHilbert n A hdim hwt) _ u u) = ‖u‖ ^ 2 :=
    inner_self_eq_norm_sq u
  exact h.symm

theorem norm_le_sqrt_constLevi (u : IndHilbert n A hdim hwt) {M : ℝ} (hM : 0 ≤ M)
    (huM : ∀ k : Ksub n, supNormLevi (u.val k) ≤ M) :
    ‖u‖ ≤ Real.sqrt (constLevi A) * M := by
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (constLevi A) * M) ^ 2 := by
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt (constLevi_nonneg A)]
    exact innerInf_self_re_le_constLevi hwt u.val hM huM
  have hnn : 0 ≤ Real.sqrt (constLevi A) * M := mul_nonneg (Real.sqrt_nonneg _) hM
  nlinarith [norm_nonneg u]

def toLin : IndSmooth n A hdim →ₗ[ℂ] IndHilbert n A hdim hwt where
  toFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def R_infLin (g : GL (Fin n) ℝ) : IndHilbert n A hdim hwt →ₗ[ℂ] IndHilbert n A hdim hwt where
  toFun u := ⟨R_inf g u.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem R_infLin_one (u : IndHilbert n A hdim hwt) : R_infLin 1 u = u := by
  cases u; exact congrArg IndHilbert.mk (R_inf_one _)

theorem R_infLin_mul (g₁ g₂ : GL (Fin n) ℝ) (u : IndHilbert n A hdim hwt) :
    R_infLin (g₁ * g₂) u = R_infLin g₁ (R_infLin g₂ u) := by
  cases u; exact congrArg IndHilbert.mk (R_inf_mul g₁ g₂ _)

theorem inner_R_infLin (g : GL (Fin n) ℝ) (u v : IndHilbert n A hdim hwt) :
    @inner ℂ (IndHilbert n A hdim hwt) _ (R_infLin g u) (R_infLin g v) =
      @inner ℂ (IndHilbert n A hdim hwt) _ u v :=
  innerInf_R_inf hwt g v.val u.val

theorem norm_R_infLin (g : GL (Fin n) ℝ) (u : IndHilbert n A hdim hwt) :
    ‖R_infLin g u‖ = ‖u‖ := by
  have hsq : ‖R_infLin g u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact congrArg Complex.re (innerInf_R_inf hwt g u.val u.val)
  nlinarith [norm_nonneg (R_infLin g u), norm_nonneg u]

theorem continuous_eval_prod (f : IndSmooth n A hdim) (s : SignChoice A) :
    Continuous (fun p : GL (Fin n) ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1) =>
      (f ((p.2.1 : GL (Fin n) ℝ) * p.1)).toFun s p.2.2.1) := by
  have htoMat : Continuous fun g : GL (Fin n) ℝ => toMat (g : MatG n) :=
    continuous_pi fun i => continuous_pi fun j => continuous_entry i j
  have hmul : Continuous
      (fun p : GL (Fin n) ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1) =>
        (toMat (((p.2.1 : GL (Fin n) ℝ) * p.1 : GL (Fin n) ℝ) : MatG n), p.2.2.1)) :=
    (htoMat.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      continuous_fst)).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hmaps : ∀ p : GL (Fin n) ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1),
      (toMat (((p.2.1 : GL (Fin n) ℝ) * p.1 : GL (Fin n) ℝ) : MatG n), p.2.2.1) ∈
        Selberg.Automorphic.Arch.unitSet n ×ˢ Metric.closedBall (0 : PolyVar A) 1 :=
    fun p => ⟨toMat_mem ((p.2.1 : GL (Fin n) ℝ) * p.1), p.2.2.2⟩
  refine ((f.smooth s).continuousOn.comp_continuous hmul hmaps).congr fun p => ?_
  exact extInd_toMat A f s ((p.2.1 : GL (Fin n) ℝ) * p.1) p.2.2.1

theorem continuous_R_infLin (u : IndHilbert n A hdim hwt) :
    Continuous fun g : GL (Fin n) ℝ => R_infLin g u := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set ε₁ : ℝ := ε / (Real.sqrt (constLevi A) + 1)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by linarith [Real.sqrt_nonneg (constLevi A)])
  have hε₁_mul : Real.sqrt (constLevi A) * ε₁ < ε := by
    have hden : 0 < Real.sqrt (constLevi A) + 1 := by linarith [Real.sqrt_nonneg (constLevi A)]
    have hle : Real.sqrt (constLevi A) < Real.sqrt (constLevi A) + 1 := by linarith
    calc Real.sqrt (constLevi A) * ε₁
        = Real.sqrt (constLevi A) / (Real.sqrt (constLevi A) + 1) * ε := by
          unfold ε₁; ring
      _ < 1 * ε := by
          apply mul_lt_mul_of_pos_right _ hε
          rwa [div_lt_one hden]
      _ = ε := one_mul ε
  have hcompK : IsCompact (Set.univ : Set (Ksub n × Metric.closedBall (0 : PolyVar A) 1)) := by
    have : CompactSpace (Metric.closedBall (0 : PolyVar A) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : PolyVar A) 1)
    exact isCompact_univ
  have hnhds_s : ∀ s : SignChoice A,
      ∃ W : Set (GL (Fin n) ℝ), IsOpen W ∧ (1 : GL (Fin n) ℝ) ∈ W ∧
        ∀ g ∈ W, ∀ (k : Ksub n) (w : PolyVar A), w ∈ Metric.closedBall (0 : PolyVar A) 1 →
          ‖(u.val ((k : GL (Fin n) ℝ) * g)).toFun s w - (u.val k).toFun s w‖ < ε₁ := by
    intro s
    let Φ : GL (Fin n) ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1) → ℂ :=
      fun p => (u.val ((p.2.1 : GL (Fin n) ℝ) * p.1)).toFun s p.2.2.1
    let Φ₁ : GL (Fin n) ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1) → ℂ :=
      fun p => (u.val ((p.2.1 : GL (Fin n) ℝ) * 1)).toFun s p.2.2.1
    have hΦ : Continuous Φ := continuous_eval_prod u.val s
    have hΦ₁ : Continuous Φ₁ := hΦ.comp (continuous_const.prodMk continuous_snd)
    let U : Set (GL (Fin n) ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1)) :=
      {p | ‖Φ p - Φ₁ p‖ < ε₁}
    have hUo : IsOpen U := isOpen_lt (hΦ.sub hΦ₁).norm continuous_const
    have hsub : ({(1 : GL (Fin n) ℝ)} : Set (GL (Fin n) ℝ)) ×ˢ Set.univ ⊆ U := by
      rintro ⟨g, kw⟩ ⟨hg, _⟩
      have hg1 : g = 1 := Set.mem_singleton_iff.mp hg
      subst hg1
      change ‖Φ (1, kw) - Φ₁ (1, kw)‖ < ε₁
      simpa [Φ, Φ₁] using hε₁_pos
    obtain ⟨W, V, hWo, _, h1W, hV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton hcompK hUo hsub
    refine ⟨W, hWo, h1W rfl, fun g hg k w hw => ?_⟩
    have hmem : (g, (k, ⟨w, hw⟩)) ∈ U := hWV ⟨hg, hV (Set.mem_univ _)⟩
    simpa [U, Φ, Φ₁, mul_one] using hmem
  choose W hWo h1W hWbound using hnhds_s
  let Wall : Set (GL (Fin n) ℝ) := ⋂ s : SignChoice A, W s
  have hWall_open : IsOpen Wall := isOpen_iInter_of_finite hWo
  have h1Wall : (1 : GL (Fin n) ℝ) ∈ Wall := Set.mem_iInter.mpr h1W
  have hpre : (fun g : GL (Fin n) ℝ => g₀⁻¹ * g) ⁻¹' Wall ∈ 𝓝 g₀ := by
    have hcont : Continuous fun g : GL (Fin n) ℝ => g₀⁻¹ * g := continuous_const.mul continuous_id
    refine (hWall_open.preimage hcont).mem_nhds ?_
    change g₀⁻¹ * g₀ ∈ Wall
    rwa [inv_mul_cancel]
  refine Filter.mem_of_superset hpre fun g hmem => ?_
  change dist (R_infLin g u) (R_infLin g₀ u) < ε
  rw [dist_eq_norm]
  have hdiff : R_infLin g u - R_infLin g₀ u = R_infLin g₀ (R_infLin (g₀⁻¹ * g) u - u) := by
    rw [map_sub, ← R_infLin_mul, mul_inv_cancel_left]
  rw [hdiff, norm_R_infLin]
  have hsup : ∀ k : Ksub n, supNormLevi ((R_infLin (g₀⁻¹ * g) u - u).val k) ≤ ε₁ := fun k => by
    refine supNormLevi_le _ fun s w hw => ?_
    exact (hWbound s (g₀⁻¹ * g) (Set.mem_iInter.mp hmem s) k w hw).le
  exact (norm_le_sqrt_constLevi (R_infLin (g₀⁻¹ * g) u - u) hε₁_pos.le hsup).trans_lt hε₁_mul

theorem exists_nhds_expGL_bound (v : IndSmooth n A hdim) (X : MatG n) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, |τ| < δ → ∀ (k : Ksub n) (s : SignChoice A) (w : PolyVar A),
      w ∈ Metric.closedBall (0 : PolyVar A) 1 →
      ‖(v ((k : GL (Fin n) ℝ) * expGL (τ • X))).toFun s w - (v k).toFun s w‖ < ε₁ := by
  have hcompK : IsCompact (Set.univ : Set (Ksub n × Metric.closedBall (0 : PolyVar A) 1)) := by
    have : CompactSpace (Metric.closedBall (0 : PolyVar A) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : PolyVar A) 1)
    exact isCompact_univ
  have hexp_cont : Continuous fun t : ℝ => expGL (t • X) := continuous_expGL_ind X
  have hnhds_s : ∀ s : SignChoice A,
      ∃ W : Set ℝ, IsOpen W ∧ (0 : ℝ) ∈ W ∧
        ∀ τ ∈ W, ∀ (k : Ksub n) (w : PolyVar A), w ∈ Metric.closedBall (0 : PolyVar A) 1 →
          ‖(v ((k : GL (Fin n) ℝ) * expGL (τ • X))).toFun s w - (v k).toFun s w‖ < ε₁ := by
    intro s
    let Ψ : ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1) → ℂ :=
      fun p => (v ((p.2.1 : GL (Fin n) ℝ) * expGL (p.1 • X))).toFun s p.2.2.1
    let Ψ₀ : ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1) → ℂ :=
      fun p => (v ((p.2.1 : GL (Fin n) ℝ) * expGL ((0 : ℝ) • X))).toFun s p.2.2.1
    have hΨ : Continuous Ψ :=
      (continuous_eval_prod v s).comp
        ((hexp_cont.comp continuous_fst).prodMk continuous_snd)
    have hΨ₀ : Continuous Ψ₀ := hΨ.comp (continuous_const.prodMk continuous_snd)
    let U : Set (ℝ × (Ksub n × Metric.closedBall (0 : PolyVar A) 1)) := {p | ‖Ψ p - Ψ₀ p‖ < ε₁}
    have hUo : IsOpen U := isOpen_lt (hΨ.sub hΨ₀).norm continuous_const
    have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ ⊆ U := by
      rintro ⟨τ, kw⟩ ⟨hτ, _⟩
      have hτ0 : τ = 0 := Set.mem_singleton_iff.mp hτ
      subst hτ0
      change ‖Ψ (0, kw) - Ψ₀ (0, kw)‖ < ε₁
      simpa [Ψ, Ψ₀] using hε₁
    obtain ⟨W, V, hWo, _, h0W, hV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton hcompK hUo hsub
    refine ⟨W, hWo, h0W rfl, fun τ hτ k w hw => ?_⟩
    have hmem : (τ, (k, ⟨w, hw⟩)) ∈ U := hWV ⟨hτ, hV (Set.mem_univ _)⟩
    simpa [U, Ψ, Ψ₀, Selberg.Automorphic.Arch.expGL_zero, mul_one] using hmem
  choose W hWo h0W hWbound using hnhds_s
  let Wall : Set ℝ := ⋂ s : SignChoice A, W s
  have hWall_open : IsOpen Wall := isOpen_iInter_of_finite hWo
  have h0Wall : (0 : ℝ) ∈ Wall := Set.mem_iInter.mpr h0W
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWall_open 0 h0Wall
  refine ⟨δ, hδ, fun τ hτ k s w hw => ?_⟩
  have hτ_mem : τ ∈ Wall := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hτ)
  exact hWbound s τ (Set.mem_iInter.mp hτ_mem s) k w hw

theorem hasDerivAt_R_infLin (X : MatG n) (u : IndHilbert n A hdim hwt) :
    HasDerivAt (fun t : ℝ => R_infLin (expGL (t • X)) u) ⟨lieInf X u.val⟩ 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero,
    Metric.tendsto_nhds]
  intro ε hε
  set ε₁ : ℝ := ε / (Real.sqrt (constLevi A) + 1)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by linarith [Real.sqrt_nonneg (constLevi A)])
  have hε₁_mul : Real.sqrt (constLevi A) * ε₁ < ε := by
    have hden : 0 < Real.sqrt (constLevi A) + 1 := by linarith [Real.sqrt_nonneg (constLevi A)]
    have hle : Real.sqrt (constLevi A) < Real.sqrt (constLevi A) + 1 := by linarith
    calc Real.sqrt (constLevi A) * ε₁
        = Real.sqrt (constLevi A) / (Real.sqrt (constLevi A) + 1) * ε := by
          unfold ε₁; ring
      _ < 1 * ε := by
          apply mul_lt_mul_of_pos_right _ hε
          rwa [div_lt_one hden]
      _ = ε := one_mul ε
  obtain ⟨δ, hδ, hbound⟩ := exists_nhds_expGL_bound (lieInf X u.val) X hε₁_pos
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with t ht ht0
  have ht_ne : t ≠ 0 := ht0
  have ht_abs : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), zero_add, expGL_zero_ind, R_infLin_one]
  have heq : t⁻¹ • (R_infLin (expGL (t • X)) u - u) - (⟨lieInf X u.val⟩ : IndHilbert n A hdim hwt) =
      t⁻¹ • ((R_infLin (expGL (t • X)) u - u) - t • (⟨lieInf X u.val⟩ : IndHilbert n A hdim hwt)) := by
    symm
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
  set r : IndHilbert n A hdim hwt :=
    (R_infLin (expGL (t • X)) u - u) - ((t : ℂ) • (⟨lieInf X u.val⟩ : IndHilbert n A hdim hwt))
  have hr_eq : (R_infLin (expGL (t • X)) u - u) - t • (⟨lieInf X u.val⟩ : IndHilbert n A hdim hwt) = r :=
    congrArg ((R_infLin (expGL (t • X)) u - u) - ·)
      (algebraMap_smul ℂ t (⟨lieInf X u.val⟩ : IndHilbert n A hdim hwt)).symm
  rw [hr_eq]
  have hsup : ∀ k : Ksub n, supNormLevi (r.val k) ≤ ε₁ * |t| := fun k => by
    refine supNormLevi_le _ fun s w hw => ?_
    let φ : ℝ → ℂ := fun τ =>
      (u.val ((k : GL (Fin n) ℝ) * expGL (τ • X))).toFun s w -
        (τ : ℂ) * (lieInf X u.val k).toFun s w
    let φ' : ℝ → ℂ := fun τ =>
      (lieInf X u.val ((k : GL (Fin n) ℝ) * expGL (τ • X))).toFun s w -
        (lieInf X u.val k).toFun s w
    have hderiv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ => by
      have h1 := hasDerivAt_ind_curve u.val X ((k : GL (Fin n) ℝ) * expGL (τ • X)) s hw
      have h1' : HasDerivAt
          (fun h : ℝ => (u.val (((k : GL (Fin n) ℝ) * expGL (τ • X)) * expGL (h • X))).toFun s w)
          ((lieInf X u.val ((k : GL (Fin n) ℝ) * expGL (τ • X))).toFun s w) 0 := by
        rw [lieInf_toFun_eq_R X u.val _ s hw]
        change HasDerivAt _ (deriv _ 0) 0
        rwa [h1.deriv]
      have h1'' : HasDerivAt
          (fun h : ℝ => (u.val (((k : GL (Fin n) ℝ) * expGL (τ • X)) * expGL (h • X))).toFun s w)
          ((lieInf X u.val ((k : GL (Fin n) ℝ) * expGL (τ • X))).toFun s w) (τ - τ) := by
        rwa [sub_self]
      have hsub : HasDerivAt (fun y : ℝ => y - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
      have hcomp := HasDerivAt.scomp (h := fun y : ℝ => y - τ) τ h1'' hsub
      have hfun : (fun h : ℝ => (u.val (((k : GL (Fin n) ℝ) * expGL (τ • X)) * expGL (h • X))).toFun s w) ∘
          (fun y : ℝ => y - τ) = fun y : ℝ => (u.val ((k : GL (Fin n) ℝ) * expGL (y • X))).toFun s w := by
        funext y
        simp only [Function.comp_apply, mul_assoc, ← expGL_add_smul_ind, add_sub_cancel]
      rw [hfun, one_smul] at hcomp
      have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) * (lieInf X u.val k).toFun s w)
          ((lieInf X u.val k).toFun s w) τ := by
        simpa using ((hasDerivAt_id τ).ofReal_comp).mul_const ((lieInf X u.val k).toFun s w)
      exact hcomp.sub hlin
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ')
      (s := Set.uIcc 0 t)
      (fun τ _ => (hderiv τ).hasDerivWithinAt)
      (fun τ hτ => by
        have hτ_abs : |τ| < δ := by
          rcases le_total 0 t with h0t | ht0'
          · rw [Set.uIcc_of_le h0t] at hτ
            rw [abs_of_nonneg hτ.1]
            exact hτ.2.trans_lt (by rwa [abs_of_nonneg h0t] at ht_abs)
          · rw [Set.uIcc_of_ge ht0'] at hτ
            rw [abs_of_nonpos hτ.2]
            have : -τ ≤ -t := neg_le_neg hτ.1
            exact this.trans_lt (by rwa [abs_of_nonpos ht0'] at ht_abs)
        exact (hbound τ hτ_abs k s w hw).le)
      (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    have hφ0 : φ 0 = (u.val k).toFun s w := by
      simp [φ, Selberg.Automorphic.Arch.expGL_zero]
    have hdiff_val : (r.val k).toFun s w = φ t - φ 0 := by
      rw [hφ0]
      change (u.val ((k : GL (Fin n) ℝ) * expGL (t • X))).toFun s w - (u.val k).toFun s w -
          (t : ℂ) * (lieInf X u.val k).toFun s w =
        ((u.val ((k : GL (Fin n) ℝ) * expGL (t • X))).toFun s w -
          (t : ℂ) * (lieInf X u.val k).toFun s w) - (u.val k).toFun s w
      ring
    rw [hdiff_val]
    simpa [sub_zero, Real.norm_eq_abs] using hmvt
  have hnorm_r := norm_le_sqrt_constLevi r (mul_nonneg hε₁_pos.le (abs_nonneg t)) hsup
  calc |t|⁻¹ * ‖r‖
      ≤ |t|⁻¹ * (Real.sqrt (constLevi A) * (ε₁ * |t|)) :=
        mul_le_mul_of_nonneg_left hnorm_r (inv_nonneg.mpr (abs_nonneg t))
    _ = Real.sqrt (constLevi A) * ε₁ := by
        have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        field_simp [habs_ne]
    _ < ε := hε₁_mul

theorem norm_inner_R_infLin_bound (u v : IndHilbert n A hdim hwt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : GL (Fin n) ℝ,
      ‖@inner ℂ (IndHilbert n A hdim hwt) _ v (R_infLin g u)‖ ≤ C * XiR n g :=
  matrixCoeff_ind_tempered_bound hwt u.val v.val

end IndHilbert

theorem innerInf_lieInf_skew {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (X : MatG n) (f₁ f₂ : IndSmooth n A hdim) :
    innerInf (lieInf X f₁) f₂ + innerInf f₁ (lieInf X f₂) = 0 := by
  let u₁ : IndHilbert n A hdim hwt := ⟨f₁⟩
  let u₂ : IndHilbert n A hdim hwt := ⟨f₂⟩
  have hconst : (fun t : ℝ =>
      @inner ℂ (IndHilbert n A hdim hwt) _
        (IndHilbert.R_infLin (expGL (t • X)) u₂)
        (IndHilbert.R_infLin (expGL (t • X)) u₁)) =
      fun _ => @inner ℂ (IndHilbert n A hdim hwt) _ u₂ u₁ :=
    funext fun t => IndHilbert.inner_R_infLin (expGL (t • X)) u₂ u₁
  have hd1 : HasDerivAt (fun t : ℝ =>
      @inner ℂ (IndHilbert n A hdim hwt) _
        (IndHilbert.R_infLin (expGL (t • X)) u₂)
        (IndHilbert.R_infLin (expGL (t • X)) u₁)) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 _
  have hd2 := (IndHilbert.hasDerivAt_R_infLin X u₂).inner ℂ (IndHilbert.hasDerivAt_R_infLin X u₁)
  rw [zero_smul, Selberg.Automorphic.Arch.expGL_zero,
    IndHilbert.R_infLin_one, IndHilbert.R_infLin_one] at hd2
  have heq := hd2.unique hd1
  exact heq

theorem B_inf_lieInf_inv {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (X : MatG n) (f₁ f₂ : IndSmooth n A hdim) :
    B_inf (lieInf X f₁) f₂ + B_inf f₁ (lieInf X f₂) = 0 := by
  unfold B_inf
  rw [J_inf_lieInf X f₂]
  exact innerInf_lieInf_skew hwt X f₁ (J_inf f₂)

end GlobalAssembleBridge

end Selberg.Induction.ArchInduced
