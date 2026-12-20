module

public import New.Model.Gaussian.Profile.Copies
public import Lib.CatZero.Opposite
public import Lib.CatZero.Ultralimit

@[expose] public section

open Function Filter Topology Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] {α β γ : Type} {I J : Finset Site}

def DependsOnVar (y : X) (Z : SampleSpace → α) : Prop := ∀ g : LocalPerm, g • Z = Z → g • y = y

def IsFinitelySupported (y : X) : Prop := ∃ I, DependsOnVar y (pattern I)

section Fixed

omit [CatZeroCone X]

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {y : X} {g : LocalPerm}

theorem DependsOnVar.mono (h : DependsOnVar y Z) (hZ : Z.FactorsThrough Z') : DependsOnVar y Z' :=
  fun g hg => h g (smul_eq_self_of_factorsThrough hZ hg)

theorem DependsOnVar.pair_left (h : DependsOnVar y Z) (Z' : SampleSpace → β) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_left Z Z')

theorem DependsOnVar.pair_right (h : DependsOnVar y Z') (Z : SampleSpace → α) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_right Z Z')

theorem DependsOnVar.smul_eq_smul (h : DependsOnVar y Z) {g' : LocalPerm}
    (hg : g • Z = g' • Z) : g • y = g' • y := by
  have fixes : (g'⁻¹ * g) • Z = Z := by rw [mul_smul, hg, inv_smul_smul]
  rw [← inv_smul_eq_iff, ← mul_smul, h _ fixes]

theorem DependsOnVar.smul (h : DependsOnVar y Z) (g : LocalPerm) :
    DependsOnVar (g • y) (g • Z) := fun k hk =>
  (mul_smul k g y).symm.trans (h.smul_eq_smul hk)

theorem DependsOnVar.map {X' : Type*} [MulAction LocalPerm X'] {f : X → X'} (h : DependsOnVar y Z)
    (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x) : DependsOnVar (f y) Z :=
  fun g hg => by rw [← hsmul, h g hg]

theorem DependsOnVar.isFinitelySupported (h : DependsOnVar y Z) (hZ : DependsOnFinite Z) :
    IsFinitelySupported y := by
  obtain ⟨I, hI⟩ := hZ
  exact ⟨I, h.mono hI⟩

end Fixed

variable [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y u : X} {g : LocalPerm}

theorem isSubcone_dependsOnVar (Z : SampleSpace → α) : IsSubcone {y : X | DependsOnVar y Z} where
  isClosed := by
    simp only [DependsOnVar, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id
  zero_mem g _ := group_smul_zero g
  smul_mem a x hx g hg := by rw [smul_comm, hx g hg]
  coneAdd_mem x hx y hy g hg := by rw [group_smul_coneAdd, hx g hg, hy g hg]

theorem DependsOnVar.zero (Z : SampleSpace → α) : DependsOnVar (0 : X) Z :=
  (isSubcone_dependsOnVar _).zero_mem

theorem DependsOnVar.nnreal_smul (h : DependsOnVar x Z) (c : ℝ≥0) : DependsOnVar (c • x) Z :=
  (isSubcone_dependsOnVar _).smul_mem c x h

theorem DependsOnVar.coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    DependsOnVar (x ∔ y) Z :=
  (isSubcone_dependsOnVar _).coneAdd_mem x hx y hy

variable (Z u)

instance : CatZeroCone {y : X // DependsOnVar y Z} := (isSubcone_dependsOnVar Z).catZeroCone

theorem isConeEmbedding_val : IsConeEmbedding (Subtype.val : {y // DependsOnVar y Z} → X) :=
  ⟨fun _ _ => rfl⟩

noncomputable def condProj : X := (isConeEmbedding_val Z).nearest u

theorem dependsOnVar_condProj : DependsOnVar (condProj Z u) Z :=
  ((isConeEmbedding_val Z).nearest u).2

theorem inner_condProj_self : ⟪u, condProj Z u⟫ = ‖condProj Z u‖ ^ 2 :=
  (isConeEmbedding_val Z).inner_apply_nearest u

theorem dist_condProj_condProj_le (u' : X) : dist (condProj Z u) (condProj Z u') ≤ dist u u' :=
  (isConeEmbedding_val Z).dist_nearest_le u u'

theorem lipschitzWith_condProj : LipschitzWith 1 (condProj Z : X → X) :=
  .mk_one (dist_condProj_condProj_le Z)

variable {Z u}

namespace DependsOnVar

variable (h : DependsOnVar y Z)
include h

theorem condProj_eq_self : condProj Z y = y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_apply ⟨y, h⟩)

theorem inner_le_inner_condProj (u : X) : ⟪u, y⟫ ≤ ⟪condProj Z u, y⟫ :=
  (isConeEmbedding_val Z).inner_le_inner_nearest u ⟨y, h⟩

theorem dist_condProj_sq_add_le (u : X) :
    dist u (condProj Z u) ^ 2 + dist (condProj Z u) y ^ 2 ≤ dist u y ^ 2 :=
  (isConeEmbedding_val Z).dist_sq_add_le u ⟨y, h⟩

theorem dist_condProj_le (u : X) : dist u (condProj Z u) ≤ dist u y :=
  (isConeEmbedding_val Z).dist_apply_nearest_le u ⟨y, h⟩

theorem eq_condProj_of_dist_le (near : dist u y ≤ dist u (condProj Z u)) : y = condProj Z u :=
  congrArg Subtype.val ((isConeEmbedding_val Z).eq_nearest_of_dist_le (y := ⟨y, h⟩) near)

theorem condProj_coneAdd (le : ⟪y, condProj Z u⟫ ≤ ⟪y, u⟫) :
    condProj Z (u ∔ y) = condProj Z u ∔ y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_coneAdd (y := ⟨y, h⟩) le)

end DependsOnVar

theorem smul_condProj (g : LocalPerm) (Z : SampleSpace → α) (u : X) :
    g • condProj Z u = condProj (g • Z) (g • u) := by
  refine ((dependsOnVar_condProj Z u).smul g).eq_condProj_of_dist_le ?_
  set w := condProj (g • Z) (g • u)
  have back : DependsOnVar (g⁻¹ • w) Z := by
    simpa using (dependsOnVar_condProj (g • Z) _).smul g⁻¹
  rw [← smul_inv_smul g w, dist_smul, dist_smul]
  exact back.dist_condProj_le u

attribute [irreducible] condProj

theorem condProj_eq_of_isGradientOn
    (h : IsGradientOn {w | DependsOnVar w Z} (⟪u, ·⟫) y) : condProj Z u = y :=
  h.unique ⟨dependsOnVar_condProj Z u, fun _ hw => DependsOnVar.inner_le_inner_condProj hw u,
    (inner_condProj_self Z u).ge⟩

theorem condProj_eq_of_condProj_condProj_eq (hZ : Z.FactorsThrough Z')
    (twice : condProj Z (condProj Z' u) = y) (full : ‖y‖ ^ 2 ≤ ⟪u, y⟫) : condProj Z u = y := by
  subst twice
  refine condProj_eq_of_isGradientOn
    ⟨dependsOnVar_condProj Z _, fun w (hw : DependsOnVar w Z) => ?_, full⟩
  exact ((hw.mono hZ).inner_le_inner_condProj u).trans (hw.inner_le_inner_condProj _)

theorem condProj_smul (hg : g • Z = Z) (u : X) : condProj Z (g • u) = condProj Z u := by
  rw [← dependsOnVar_condProj Z u g hg, smul_condProj, hg]

theorem condProj_mem {K : Set X} (convex : IsConvex K) (closed : IsClosed K)
    (stable : ∀ g : LocalPerm, g • Z = Z → ∀ w ∈ K, g • w ∈ K) (hy : y ∈ K) :
    condProj Z y ∈ K := by
  set p := condProj Z y
  obtain ⟨q, mem, nearest⟩ := convex.exists_nearest closed ⟨y, hy⟩ p
  have on_Z : DependsOnVar q Z := fun g hg => by
    have same : dist p (g • q) = dist p q := by
      rw [← dist_smul g p q, dependsOnVar_condProj Z y g hg]
    simpa [same, eq_comm] using nearest _ (stable g hg q mem)
  have nearer : dist q y ≤ dist p y :=
    le_of_sq_le_sq (by linarith [nearest y hy, sq_nonneg (dist p q)]) dist_nonneg
  have same : q = p := on_Z.eq_condProj_of_dist_le (by simpa only [dist_comm y] using nearer)
  rwa [← same]

section Embedding

variable {X' : Type*} [CatZeroCone X'] [MulAction LocalPerm X'] [IsIsometricSMul LocalPerm X']
  {f : X → X'} (hf : IsConeEmbedding f) (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x)
include hsmul

omit [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X] in

theorem DependsOnVar.nearest {p : X'} (hp : DependsOnVar p Z) : DependsOnVar (hf.nearest p) Z :=
  hp.map fun g p => hf.nearest_map p hf (isometry_smul _ g) (MulAction.surjective g) (hsmul g)

end Embedding

section Independent

variable {E : SampleSpace → γ}

variable (h : Independent Z' Z) (hEZ : E.FactorsThrough Z)
include h hEZ

open Ultralimit in

theorem DependsOnVar.le_inner_condProj (hu : DependsOnVar u (pair E Z')) {c : ℝ} (I)
    (far : ∀ σ : LocalPerm, σ • Z = Z → ∀ J, Disjoint I J →
      (σ • Z').FactorsThrough (pattern J) → c ≤ ⟪σ • u, y⟫) : c ≤ ⟪condProj E u, y⟫ := by
  choose σ fixes J apart off using h.symm.exists_fixing_factorsThrough
  have keeps (A) : σ A • E = E := smul_eq_self_of_factorsThrough hEZ (fixes A)
  have late {g : LocalPerm} (hg : g • E = E) : ∀ᶠ A in atTop, g • σ A • u = σ A • u := by
    filter_upwards [g.eventually_mem_localPermsOn] with A mem
    rw [← keeps A] at hg
    exact hu.smul (σ A) g (congrArg₂ pair hg (smul_eq_self_of_disjoint (off A) (apart A) mem))
  let 𝒰 : Ultrafilter (Finset Site) := .of atTop
  let v := ofFamily 𝒰 (σ · • u)
  have limit : Represents (σ · • u) v :=
    ⟨isBoundedUnder_of ⟨‖u‖, by simp [norm_group_smul]⟩, rfl⟩
  have limit_on_E : DependsOnVar v E := fun g hg =>
    ((limit.group_smul g).congr (Ultrafilter.of_le _ (late hg))).ofFamily_eq.symm
  have same {w} (hw : DependsOnVar w E) : dist u w = dist v (ofConst 𝒰 w) := by
    have stages (A) : dist (σ A • u) w = dist u w := by
      rw [← dist_smul (σ A) u, hw _ (keeps A)]
    simpa [stages] using limit.tendsto_dist (.const w)
  have j := isConeEmbedding_ofConst (𝒰 := 𝒰) (Z := X)
  have on_E : DependsOnVar (j.nearest v) E := limit_on_E.nearest j fun _ _ => ofConst_group_smul ..
  have projection : j.nearest v = condProj E u := on_E.eq_condProj_of_dist_le <| by
    grw [same on_E, same (dependsOnVar_condProj E u), j.dist_apply_nearest_le]
  have bound : ∀ᶠ A in atTop, c ≤ ⟪σ A • u, y⟫ := (eventually_ge_atTop I).mono fun A le =>
    far _ (fixes A) _ ((apart A).mono_left le) (off A)
  calc c ≤ ⟪v, ofConst 𝒰 y⟫ :=
        ge_of_tendsto (limit.tendsto_inner (.const y)) (Ultrafilter.of_le _ bound)
    _ ≤ _ := projection ▸ j.inner_le_inner_nearest v y

theorem DependsOnVar.inner_le_of_independent (hu : DependsOnVar u (pair E Z'))
    (hy : DependsOnVar y Z) :
    ⟪u, y⟫ ≤ ⟪condProj E u, y⟫ :=
  hu.le_inner_condProj h hEZ ∅ fun σ fixes _ _ _ => by
    rw [← inner_group_smul σ, hy σ fixes]

theorem condProj_eq_of_independent (hu : DependsOnVar u (pair E Z')) :
    condProj Z u = condProj E u :=
  condProj_eq_of_isGradientOn
    ⟨(dependsOnVar_condProj E u).mono hEZ, fun _ => hu.inner_le_of_independent h hEZ,
      (inner_condProj_self ..).ge⟩

theorem dist_condProj_sq_le_add {p q : X} (hp : DependsOnVar p Z)
    (hq : DependsOnVar q (pair E Z')) :
    dist y (condProj E y) ^ 2 ≤ dist y p ^ 2 + dist y q ^ 2 := by
  let r := condProj E q
  have diagonals : dist y r ^ 2 + dist q p ^ 2 ≤
      dist y p ^ 2 + dist y q ^ 2 + (dist q r ^ 2 + dist r p ^ 2) := by
    have sums := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add y r p q)
    simp only [inner_def, dist_comm p, dist_comm r q] at sums
    linarith
  have pythagoras : dist q r ^ 2 + dist r p ^ 2 ≤ dist q p ^ 2 := by
    simpa only [condProj_eq_of_independent h hEZ hq] using hp.dist_condProj_sq_add_le q
  calc _ ≤ dist y r ^ 2 := by grw [(dependsOnVar_condProj E q).dist_condProj_le y]
    _ ≤ _ := by linarith [diagonals, pythagoras]

theorem condProj_pair_eq_of_independent (hy : DependsOnVar y Z) :
    condProj (pair E Z') y = condProj E y := by
  have near : dist y (condProj E y) ≤ dist y (condProj (pair E Z') y) := by
    simpa [sq_le_sq₀] using dist_condProj_sq_le_add (y := y) h hEZ hy (dependsOnVar_condProj _ y)
  exact (((dependsOnVar_condProj E y).pair_left Z').eq_condProj_of_dist_le near).symm

end Independent

theorem dist_condProj_sq_le_sum {ι : Type} [Fintype ι] {β : ι → Type} {E : SampleSpace → γ}
    {R : SampleSpace → ∀ i, β i} (h : Uniform (pair E R)) {y : X} {p : ι → X}
    (hy : DependsOnVar y (pair E R))
    (hp : ∀ i, DependsOnVar (p i) (pair E fun ω (j : {j // j ≠ i}) => R ω j)) :
    dist y (condProj E y) ^ 2 ≤ ∑ i, dist y (p i) ^ 2 := by
  classical
  let W (s : Finset ι) := pair E fun ω (j : {j // j ∉ s}) => R ω j
  have forget (s : Finset ι) : dist y (condProj (W s) y) ^ 2 ≤ ∑ i ∈ s, dist y (p i) ^ 2 := by
    induction s using Finset.induction with
    | empty =>
      rw [(hy.mono (by simp +contextual [FactorsThrough, funext_iff, W])).condProj_eq_self]
      simp
    | insert i s hi ih =>
      have apart : Independent (R · i) (pair E fun ω (j : {j // j ≠ i}) => R ω j) :=
        (h.snd.splitAt i).independent_pair (h.independent.symm.comp_left (Equiv.piSplitAt i β))
      have split : (W s).FactorsThrough (pair (W (insert i s)) (R · i)) := fun _ _ => by
        simp only [W, Prod.mk.injEq, funext_iff, Subtype.forall]
        grind
      grw [Finset.sum_insert hi, ← ih]
      exact dist_condProj_sq_le_add apart (by simp +contextual [FactorsThrough, funext_iff, W])
        (hp i) ((dependsOnVar_condProj _ y).mono split)
  have on_E : DependsOnVar (condProj (W .univ) y) E :=
    (dependsOnVar_condProj _ y).mono (by simp +contextual [FactorsThrough, funext_iff, W])
  grw [on_E.dist_condProj_le y, forget]

end ModP
