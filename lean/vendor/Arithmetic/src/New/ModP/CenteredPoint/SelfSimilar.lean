module

public import New.Model.Gaussian.Model.Rotation
public import New.ModP.ParabolicBundle.HNFiltration.FullContact
public import New.ModP.Family.EntropyCone
public import New.ModP.Plane.Superadditivity
public import Lib.Analysis.TensorPowerTrick

@[expose] public section

open Filter Topology Function Discrete Discrete.PartitionProfile CatZeroCone
  ParabolicBundle ValuedModule GaussianModel OnePoint
open scoped NNReal RealInnerProductSpace

namespace ModP

section Generated

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {F : PartitionProfile → X} {x y : ℝ≥0 → X}

variable (F) in

inductive IsGeneratedPath : (ℝ≥0 → X) → Prop

  | ray i : IsGeneratedPath (· • F i)
  | smul (b : ℝ≥0) {x} : IsGeneratedPath x → IsGeneratedPath (b • x)
  | fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s} {z : ι → ℝ≥0 → X} :
    s ∉ Set.range ν → (∀ v, IsGeneratedPath (z v)) →
      IsGeneratedPath fun c => (hnFiltration ν (z · c)).fibre s

theorem IsGeneratedPath.coneAdd (hx : IsGeneratedPath F x) (hy : IsGeneratedPath F y) :
    IsGeneratedPath F fun c => x c ∔ y c := by
  let ν : Fin 2 ↪ OnePoint K := ⟨![(0 : K), ∞], by simp⟩
  have off : ↑(1 : K) ∉ Set.range ν := by simp [ν]
  simpa [hnFiltration_fin_two] using fibre off (z := ![x, y]) (by simp [hx, hy])

variable (F) in

def centeredPoints : Set X := closure ((· 1) '' {x | IsGeneratedPath F x})

theorem fibre_hnFiltration_mem_centeredPoints_of_notMem {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s} (off : s ∉ Set.range ν) {z : ι → X} (pure : ∀ v, z v ∈ centeredPoints F) :
    (hnFiltration ν z).fibre s ∈ centeredPoints F := by
  refine map_mem_closure (x := z) ((continuous_hnFiltration ν).fibre s)
    ((mem_closure_pi (I := .univ)).2 fun v _ => pure v) fun w mem => ?_
  choose x hx eq using Set.mem_univ_pi.1 mem
  exact ⟨_, IsGeneratedPath.fibre off hx, by simp only [eq]⟩

theorem isSubcone_centeredPoints : IsSubcone (centeredPoints F) where
  isClosed := isClosed_closure
  zero_mem := subset_closure ⟨_, .smul 0 (.ray 0), zero_smul ℝ≥0 _⟩
  smul_mem c u hu := map_mem_closure (continuous_const_smul c) hu <|
    Set.forall_mem_image.2 fun _ hx => ⟨_, hx.smul c, rfl⟩
  coneAdd_mem u hu u' hu' := map_mem_closure₂ (by fun_prop) hu hu' <|
    Set.forall_mem_image.2 fun _ hx => Set.forall_mem_image.2 fun _ hy => ⟨_, hx.coneAdd hy, rfl⟩

variable [MulAction Symmetry X] {a : Fin 2}

variable (F) in

structure IsSymmetryAction : Prop where
  ray (g : Symmetry) i : g • F i = F (g • i)
  fibre (g : Symmetry) {ι} [Fintype ι] (ν : ι ↪ _) (z : ι → X) s :
    g • (hnFiltration ν z).fibre s = (hnFiltration ν (g • z ·)).fibre s

variable [SMulCommClass Symmetry ℝ≥0 X] (acts : IsSymmetryAction F)
include acts

theorem IsGeneratedPath.map (hx : IsGeneratedPath F x) (g : Symmetry) (b : ℝ≥0) :
    IsGeneratedPath F fun c => g • x (c * b) := by
  induction hx with
  | ray i => simpa only [smul_comm g, acts.ray, mul_comm _ b, mul_smul] using! (ray _).smul b
  | smul a _ ih => simpa only [Pi.smul_apply, smul_comm g] using! ih.smul a
  | fibre off _ ih => simpa only [acts.fibre] using fibre off ih

variable (a) in

theorem IsGeneratedPath.eventually_smul_eq (hx : IsGeneratedPath F x) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x 1 = Symmetry.copy a • x 1 := by
  simp only [← Symmetry.ofLocalPerm_smul]
  induction hx with
  | ray i =>
    filter_upwards [i.eventually_smul_eq_copy a] with D eq
    rw [one_smul, acts.ray, acts.ray]
    exact congrArg F eq
  | smul b _ ih =>
    filter_upwards [ih] with D eq
    simp only [Pi.smul_apply, smul_comm _ b, eq]
  | fibre _ _ ih =>
    filter_upwards [eventually_all.2 ih] with D eq
    simp only [acts.fibre, eq]

variable [IsIsometricSMul Symmetry X] {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}

theorem IsSymmetryAction.smul_eq_copy (hZ : DependsOnFinite Z) {g : LocalPerm}
    (hg : g • Z = Z ∘ restrictCopy a) (u) (pure : u ∈ centeredPoints F) (hu : DependsOnVar u Z) :
    g • u = Symmetry.copy a • u := by
  have same : Set.EqOn (fun w => dist (g • u) (Symmetry.copy a • w)) (dist u)
      ((· 1) '' {x | IsGeneratedPath F x}) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨D, eq, hD⟩ :=
      ((hx.eventually_smul_eq a acts).and (hZ.eventually_smul_eq (indexCopy a))).exists
    simp only [← eq, hu.smul_eq_smul (hg.trans hD.symm), ← Symmetry.ofLocalPerm_smul, dist_smul]
  simpa using same.closure (by fun_prop) (by fun_prop) pure

theorem IsSymmetryAction.exists_smul_eq_copy (indep : Independent Z Z') : ∃ g : LocalPerm,
    (∀ u ∈ centeredPoints F, DependsOnVar u Z → g • u = Symmetry.copy 0 • u) ∧
      ∀ u ∈ centeredPoints F, DependsOnVar u Z' → g • u = Symmetry.copy 1 • u :=
  indep.exists_smul_eq_comp_restrictCopy.imp fun _ =>
    .imp (acts.smul_eq_copy indep.left) (acts.smul_eq_copy indep.right)

theorem IsSymmetryAction.fibre_hnFiltration_coneAdd {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s}
    (indep : Independent Z Z') {z z' : ι → X}
    (hz : ∀ v, z v ∈ centeredPoints F ∧ DependsOnVar (z v) Z)
    (hz' : ∀ v, z' v ∈ centeredPoints F ∧ DependsOnVar (z' v) Z') :
    letI h (y : ι → X) := (hnFiltration ν y).fibre s
    letI adds (y y' : ι → X) := (h fun v => y v ∔ y' v) = h y ∔ h y'
    adds (Symmetry.copy 0 • z ·) (Symmetry.copy 1 • z' ·) → adds z z' := fun copies => by
  obtain ⟨g, left, right⟩ := acts.exists_smul_eq_copy indep
  simp only [← left _ (hz _).1 (hz _).2, ← right _ (hz' _).1 (hz' _).2] at copies
  refine smul_left_cancel g ?_
  simpa only [← Symmetry.ofLocalPerm_smul, acts.fibre, group_smul_coneAdd] using copies

variable (add : ∀ ξ η, F (ofCoeffs (ξ + η)) = F (ofCoeffs ξ) ∔ F (ofCoeffs η))
include add

theorem IsSymmetryAction.centeredPoints_subset_closure_eventually_splits :
    centeredPoints F ⊆
      closure {t | ∀ᶠ I in atTop, Splits (F (block 1 I)) (F (block (-1) I)) t} := by
  refine closure_mono (Set.forall_mem_image.2 fun x hx => ?_)
  induction hx with
  | ray i =>
    obtain ⟨g, η, rfl⟩ := i.exists_eq
    filter_upwards [g.eventually_mem_localPermsOn] with I hg
    have moved : Splits (g • F (block 1 I)) (g • F (block (-1) I)) (g • F (ofCoeffs η)) := by
      simpa only [Splits, ← group_smul_coneAdd, inner_group_smul, block_neg] using!
        splits_map_neg (F <| ofCoeffs ·) add η _
    have ray (i) : g • F i = F (g • i) := acts.ray (.ofLocalPerm g) i
    simpa only [ray, smul_block hg, one_smul] using moved
  | smul c _ ih => exact ih.mono fun _ => (·.smul c)
  | @fibre _ _ _ _ z _ _ ih =>
    filter_upwards [eventually_all.2 ih] with I splits
    have opposite : IsOpposite (F (block 1 I)) (F (block (-1) I)) :=
      block_neg I ▸ isOpposite_map_neg (F <| ofCoeffs ·) add _
    refine opposite.splits_of_nonneg ?_
    calc 0 = ∑ v, ⟪z v 1, F (block 1 I)⟫ + ∑ v, ⟪z v 1, F (block (-1) I)⟫ := by
          simp [(splits _).inner_eq_neg opposite]
      _ ≤ _ := by gcongr <;> apply sum_inner_le_inner_fibre_hnFiltration

noncomputable abbrev IsSymmetryAction.entropyCone (bit : ‖F (block 1 {(2, 0)})‖ ^ 2 = Real.log 2)
    (copies : ∀ u ∈ centeredPoints F, ∀ v ∈ centeredPoints F,
      ⟪Symmetry.copy 0 • u, Symmetry.copy 1 • v⟫ = 0) : EntropyCone X where
  point := F
  smul_point g := acts.ray (.ofLocalPerm g)
  point_add := add
  norm_point_sq := bit
  centered := centeredPoints F
  isSubcone_centered := isSubcone_centeredPoints
  smul_mem_centered g _ pure := map_mem_closure (continuous_const_smul g) pure <|
    Set.forall_mem_image.2 fun _ hx =>
      ⟨_, hx.map acts (.ofLocalPerm g) 1, by simp [Symmetry.ofLocalPerm_smul]⟩
  point_mem_centered x := subset_closure ⟨_, .ray x, one_smul ..⟩
  centered_subset_closure := acts.centeredPoints_subset_closure_eventually_splits add
  inner_eq_zero h u hu v hv on_Z on_Z' := by
    obtain ⟨g, left, right⟩ := acts.exists_smul_eq_copy h
    rw [← inner_group_smul g, left u hu on_Z, right v hv on_Z', copies u hu v hv]

end Generated

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {x y : ℝ≥0 → G.M.Filtration}

theorem isSymmetryAction : IsSymmetryAction G.filtration where
  ray := symmetry_smul_filtration
  fibre g _ _ _ z s := .symm <| fibre_hnFiltration_map z s (G.action g)
    (induced := (Ultralimit.ofConst_group_smul · g)) (converges := limitFibre_hnFiltration ..)

namespace IsGeneratedPath

variable (hx : IsGeneratedPath G.filtration x)
include hx

local notation "ι" => Symmetry.copy
local notation "ψ" => Symmetry.rotation

local notation "q" n:max => (p : ℝ≥0) ^ Nat.factorial n

theorem eventually_apply_pow_factorial_mul : ∀ᶠ n in atTop, ∀ c, x (q n * c) = q n • x c := by
  induction hx with
  | ray => simp [mul_smul]
  | smul b _ ih => exact ih.mono fun n eq c => by simp [eq, smul_comm b]
  | @fibre _ _ ν s z _ _ ih =>
    filter_upwards [eventually_all.2 ih, eventually_fibre_hnFiltration_inv_smul ν s]
      with n data scaled c
    calc _ = q n • (hnFiltration ν ((q n)⁻¹ • z · (q n * c))).fibre s := by
          rw [scaled, smul_inv_smul₀ (NeZero.ne _)]
      _ = _ := by simp [data, NeZero.ne p]

theorem norm_sq_eq_of_le
    (le : ∀ (a : UnitPair) c, ‖x (a 0 * c)‖ ^ 2 + ‖x (a 1 * c)‖ ^ 2 ≤ ‖x c‖ ^ 2) (c : ℝ≥0) :
    ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2 := by
  let g (v) := ‖x (.sqrt v)‖ ^ 2
  have superadditive (s t) : g s + g t ≤ g (s + t) := by
    obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq s t
    simpa only [left, right] using le a (.sqrt (s + t))
  have homogeneous : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_factorial (p := p))).frequently <|
      hx.eventually_apply_pow_factorial_mul.frequently.mono fun n periodic v => by
        simp [g, NNReal.sqrt_mul, periodic, CatZeroCone.norm_smul, mul_pow]
  have linear : g (c ^ 2) = (c ^ 2 :) * g 1 :=
    Real.eq_mul_of_superadditive (fun _ => sq_nonneg _) superadditive homogeneous _
  simpa [g] using linear

theorem inner_nonneg (g : Symmetry) {u} (rays : ∀ i, 0 ≤ ⟪g • G.filtration i, u⟫) (c) :
    0 ≤ ⟪g • x c, u⟫ := by
  induction hx with
  | ray => simp only [← G.filtration_nnreal_smul, rays]
  | smul _ _ ih => grw [Pi.smul_apply, smul_comm, CatZeroCone.inner_smul_left, ← ih, mul_zero]
  | fibre _ _ ih =>
    grw [isSymmetryAction.fibre, ← sum_inner_le_inner_fibre_hnFiltration]
    exact Finset.sum_nonneg fun v _ => ih v

theorem inner_copy_nonneg (hy : IsGeneratedPath G.filtration y) (c c') :
    0 ≤ ⟪ι 0 • x c, ι 1 • y c'⟫ := by
  refine hx.inner_nonneg _ (fun i => ?_) c
  rw [inner_comm]
  exact hy.inner_nonneg _ (fun j => by rw [inner_comm, inner_copy_filtration]) c'

theorem isSelfSimilar : IsSelfSimilar x := by
  induction hx with
  | ray => exact G.isSelfSimilar_ray _
  | smul b _ ih =>
    exact ⟨fun a _ => by simp only [Pi.smul_apply, smul_comm _ b, ih.rotation_smul a, smul_coneAdd],
      fun c => by simp [CatZeroCone.norm_smul, mul_pow, ih.norm_sq_eq c, mul_left_comm]⟩
  | @fibre κ _ ν s z off hz ih =>
  let y (c) := (hnFiltration ν (z · c)).fibre s
  have amalgam (a : UnitPair) (c) :
      letI B := ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2
      B ≤ ‖y c‖ ^ 2 ∧ (‖y c‖ ^ 2 ≤ B → ψ a • y c = ι 0 • y (a 0 * c) ∔ ι 1 • y (a 1 * c)) := by
    let w (j v) := ι j • z v (a j * c)
    have copied (j) : (hnFiltration ν (w j)).fibre s = ι j • y (a j * c) :=
      (isSymmetryAction.fibre ..).symm
    have rotated : (hnFiltration ν fun v => w 0 v ∔ w 1 v).fibre s = ψ a • y c := by
      simp only [w, y, ← (ih _).rotation_smul a, isSymmetryAction.fibre]
    have acute : 0 ≤ ∑ v, ∑ v', ⟪w 0 v, w 1 v'⟫ := by
      grw [← (hz _).inner_copy_nonneg (hz _)]
      simp
    obtain ⟨le, additive⟩ := norm_fibre_hnFiltration_sq_superadditive_of_notMem (w 0) (w 1) off
    simp only [copied, rotated, norm_group_smul] at le additive
    exact ⟨by linarith, fun tight => additive (.inl (by linarith))⟩
  have linear : ∀ c : ℝ≥0, ‖y c‖ ^ 2 = c ^ 2 * ‖y 1‖ ^ 2 :=
    (fibre off hz).norm_sq_eq_of_le (amalgam · · |>.1)
  refine ⟨fun a c => ?_, linear⟩
  have coe_unit : (a 0 : ℝ) ^ 2 + a 1 ^ 2 = 1 := mod_cast a.sq_add_sq
  have tight : ‖y c‖ ^ 2 = ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2 := by
    simp [linear (_ * c), linear c, mul_pow, ← add_mul, coe_unit]
  exact (amalgam a c).2 tight.le

end IsGeneratedPath

variable (x) in

def IsCenteredPath : Prop := x ∈ closure {x | IsGeneratedPath G.filtration x}

namespace IsCenteredPath

variable (hx : IsCenteredPath x) (hy : IsCenteredPath y)
include hx

theorem nnreal_smul (b : ℝ≥0) : IsCenteredPath (b • x) :=
  map_mem_closure (continuous_const_smul b) hx fun _ => .smul b

theorem smul_comp (g : LocalPerm) (b : ℝ≥0) : IsCenteredPath fun c => g • x (c * b) :=
  map_mem_closure (f := fun x c => g • x (c * b)) (by fun_prop) hx
    fun _ => (·.map isSymmetryAction (.ofLocalPerm g) b)

omit hx in

theorem fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint 𝔽̄_[p]} {s} {z : ι → ℝ≥0 → G.M.Filtration}
    (off : s ∉ Set.range ν) (hz : ∀ v, IsCenteredPath (z v)) :
    IsCenteredPath fun c => (hnFiltration ν (z · c)).fibre s :=
  map_mem_closure (f := fun z c => (hnFiltration ν (z · c)).fibre s) (by fun_prop)
    (mem_closure_pi.2 fun v _ => hz v) fun _ mem =>
      IsGeneratedPath.fibre off (Set.mem_univ_pi.1 mem)

include hy

theorem coneAdd : IsCenteredPath fun c => x c ∔ y c :=
  map_mem_closure₂ (f := fun x y c => x c ∔ y c) (by fun_prop) hx hy fun _ hx _ hy => IsGeneratedPath.coneAdd hx hy

omit hy in

theorem norm_sq_eq (c : ℝ≥0) : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2 :=
  have generated (x) (hx : IsGeneratedPath G.filtration x) := hx.isSelfSimilar.norm_sq_eq c
  Set.EqOn.closure (s := {x | IsGeneratedPath _ x}) generated (by fun_prop) (by fun_prop) hx

theorem inner_eq (c : ℝ≥0) : ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫ := by
  have sum : ‖x c ∔ y c‖ ^ 2 = c ^ 2 * ‖x 1 ∔ y 1‖ ^ 2 := (hx.coneAdd hy).norm_sq_eq c
  rw [norm_coneAdd_sq, norm_coneAdd_sq, hx.norm_sq_eq, hy.norm_sq_eq] at sum
  linarith

theorem dist_eq (c : ℝ≥0) : dist (x c) (y c) = c * dist (x 1) (y 1) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq, dist_sq_eq, hx.norm_sq_eq,
    hy.norm_sq_eq, hx.inner_eq hy]
  ring

theorem eq_of_apply_one_eq (h : x 1 = y 1) (c : ℝ≥0) : x c = y c := by
  simpa [h] using hx.dist_eq hy c

end IsCenteredPath

theorem mem_centeredPoints_iff {u} :
    u ∈ centeredPoints G.filtration ↔ ∃ x, IsCenteredPath x ∧ x 1 = u := by
  refine ⟨fun pure => ?_, fun ⟨x, hx, eq⟩ => eq ▸ mem_closure_image (continuousAt_apply ..) hx⟩
  obtain ⟨_, values, lim⟩ := mem_closure_iff_seq_limit.1 pure
  choose x hx eq using values
  have cauchy (c) : CauchySeq (x · c) := by
    simpa [cauchySeq_iff_tendsto_dist_atTop_0, eq,
      IsCenteredPath.dist_eq (subset_closure (hx _)) (subset_closure (hx _)) c] using
      (cauchySeq_iff_tendsto_dist_atTop_0.1 lim.cauchySeq).const_mul (c : ℝ)
  choose y hy using fun c => cauchySeq_tendsto_of_complete (cauchy c)
  exact ⟨y, mem_closure_of_tendsto (tendsto_pi_nhds.2 hy) (.of_forall hx),
    tendsto_nhds_unique (hy 1) (funext eq ▸ lim)⟩

end ModP
