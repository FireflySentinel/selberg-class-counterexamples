module

public import Lib.CatZero.Embedding
public import New.ModP.Family.OppositeInfo

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

variable {X : Type*} {Γ Δ Θ : Type} [Finite Γ] [Finite Δ] [Finite Θ] {α : Type}

section

variable (Γ) [Nonempty Γ]

def uniformVariable : SampleSpace → Γ :=
  ((DependsOnFinite.const ()).exists_uniform_independent Γ).choose

theorem uniform_uniformVariable : Uniform (uniformVariable Γ) :=
  ((DependsOnFinite.const ()).exists_uniform_independent Γ).choose_spec.1

attribute [irreducible] uniformVariable

variable (Δ) in

theorem exists_uniform_pair [Nonempty Δ] :
    ∃ (E : SampleSpace → Γ) (D : SampleSpace → Δ), Uniform (pair E D) :=
  ⟨_, _, uniform_uniformVariable (Γ × Δ)⟩

end

variable [CatZeroCone X] [EntropyCone X] [Nonempty Γ] [Nonempty Δ] [Nonempty Θ]

variable (X Γ) in

def CenteredFamily := {z : X // DependsOnVar z (uniformVariable Γ) ∧ z ∈ EntropyCone.centered X}

namespace CenteredFamily

variable {x y : CenteredFamily X Γ} {E : SampleSpace → Γ}

@[coe] def toFun (x : CenteredFamily X Γ) (E : SampleSpace → Γ) : X :=
  invFun (fun g : LocalPerm => g • uniformVariable Γ) E • x.1

instance : CoeFun (CenteredFamily X Γ) fun _ => (SampleSpace → Γ) → X := ⟨toFun⟩

theorem apply_smul_uniformVariable (x : CenteredFamily X Γ) (g : LocalPerm) :
    x (g • uniformVariable Γ) = g • x.1 :=
  x.2.1.smul_eq_smul
    (invFun_eq (f := fun g : LocalPerm => g • uniformVariable Γ) ⟨g, rfl⟩)

theorem smul_apply_eq_apply_smul (x : CenteredFamily X Γ) (g : LocalPerm) (hE : Uniform E) :
    g • x E = x (g • E) := by
  obtain ⟨k, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  rw [← mul_smul, apply_smul_uniformVariable, apply_smul_uniformVariable, mul_smul]

theorem dependsOnVar (x : CenteredFamily X Γ) (hE : Uniform E) : DependsOnVar (x E) E :=
  fun g hg => (x.smul_apply_eq_apply_smul g hE).trans (congrArg x hg)

instance : IsCentered (x E) := ⟨EntropyCone.smul_mem_centered _ _ x.2.2⟩

theorem isFinitelySupported (x : CenteredFamily X Γ) (hE : Uniform E) : IsFinitelySupported (x E) :=
  (x.dependsOnVar hE).isFinitelySupported hE.dependsOnFinite

theorem eq_of_apply_eq (E : SampleSpace → Γ) (h : x E = y E) : x = y :=
  Subtype.ext (MulAction.injective _ h)

@[ext] theorem ext (h : ∀ E, Uniform E → x E = y E) :
    x = y := eq_of_apply_eq _ (h _ (uniform_uniformVariable Γ))

def mk (f : (SampleSpace → Γ) → X) (hf : ∀ (g : LocalPerm) {E}, Uniform E → g • f E = f (g • E))
    [∀ E, IsCentered (f E)] : CenteredFamily X Γ :=
  ⟨f (uniformVariable Γ), fun g hg => (hf g (uniform_uniformVariable Γ)).trans
    (congrArg f hg), IsCentered.mem⟩

theorem mk_apply {f : (SampleSpace → Γ) → X} {hf} [∀ E, IsCentered (f E)] (hE : Uniform E) :
    mk f hf E = f E := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact (apply_smul_uniformVariable _ g).trans (hf g (uniform_uniformVariable Γ))

theorem exists_apply_eq_of_dependsOnVar (hE : Uniform E) {z : X} [IsCentered z]
    (hz : DependsOnVar z E) : ∃ x : CenteredFamily X Γ, x E = z := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact ⟨⟨g⁻¹ • z, by simpa only [inv_smul_smul] using hz.smul g⁻¹, IsCentered.mem⟩,
    (apply_smul_uniformVariable _ g).trans (smul_inv_smul g z)⟩

def comap (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f) : CenteredFamily X Γ :=
  mk (fun E => x (f ∘ E)) fun g _ hE => x.smul_apply_eq_apply_smul g (hE.comp hf)

@[simp] theorem comap_apply (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)
    (hE : Uniform E) :
    x.comap f hf E = x (f ∘ E) :=
  mk_apply hE

theorem comap_comap (x : CenteredFamily X Θ) {f : Γ → Δ} {g : Δ → Θ} (hf : IsBalanced f)
    (hg : IsBalanced g) : (x.comap g hg).comap f hf = x.comap (g ∘ f) (hg.comp hf) :=
  ext fun E hE => by simp only [comap_apply, hE, hE.comp hf, comp_assoc]

@[simp] theorem comap_id (x : CenteredFamily X Γ) (h : IsBalanced (id : Γ → Γ)) :
    x.comap id h = x :=
  ext fun _ => comap_apply _ _ _

instance : CatZeroCone (CenteredFamily X Γ) :=
  ((isSubcone_dependsOnVar (uniformVariable Γ)).inter EntropyCone.isSubcone_centered).catZeroCone

variable (X) in

def _root_.ModP.infoComp (ψ : Γ → α) : CenteredFamily X Γ :=
  mk (fun E => info X (ψ ∘ E)) fun g _ hE => smul_info g (hE.dependsOnFinite.comp ψ)

theorem _root_.ModP.infoComp_apply (ψ : Γ → α) (hE : Uniform E) : infoComp X ψ E = info X (ψ ∘ E) :=
  mk_apply hE

theorem _root_.ModP.infoComp_comp_of_injective {β : Type} {ψ : Γ → α} {f : α → β}
    (hf : Injective f) : infoComp X (f ∘ ψ) = infoComp X ψ := ext fun _ hE => by
  rw [infoComp_apply _ hE, infoComp_apply _ hE]
  exact info_comp_of_injective hf

instance : One (CenteredFamily X Γ) := ⟨infoComp X id⟩

@[simp] theorem one_apply (hE : Uniform E) :
    (1 : CenteredFamily X Γ) E = info X E := infoComp_apply id hE

variable (x y E)

theorem isConeEmbedding_apply :
    IsConeEmbedding fun x : CenteredFamily X Γ => x E := ⟨fun _ _ => inner_group_smul ..⟩

@[simp] theorem zero_apply : (0 : CenteredFamily X Γ) E = 0 := group_smul_zero _

@[simp] theorem nnreal_smul_apply (c : ℝ≥0) (x : CenteredFamily X Γ) (E : SampleSpace → Γ) :
    (c • x) E = c • x E :=
  smul_comm ..

@[simp] theorem dist_apply : dist (x E) (y E) = dist x y :=
  (isConeEmbedding_apply E).isometry.dist_eq x y

@[simp] theorem add_apply : (x ∔ y) E = x E ∔ y E := group_smul_coneAdd ..

theorem coneSum_apply {σ : Type} (s : Finset σ) (x : σ → CenteredFamily X Γ)
    (E : SampleSpace → Γ) : coneSum s x E = coneSum s (x · E) :=
  map_coneSum (f := fun z : CenteredFamily X Γ => z E) (zero_apply E) (add_apply · · E) s x

@[simp] theorem inner_apply : ⟪x E, y E⟫ = ⟪x, y⟫ := inner_group_smul ..

variable {E} in

theorem inner_apply_info (hE : Uniform E) : ⟪x E, info X E⟫ = ⟪x, 1⟫ := by
  rw [← one_apply hE, inner_apply]

@[simp] theorem norm_apply : ‖x E‖ = ‖x‖ := norm_group_smul ..

section Comap

variable (x y : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)

@[simp] theorem comap_zero : (0 : CenteredFamily X Δ).comap f hf = 0 := ext (by simp +contextual)

@[simp] theorem comap_smul (c : ℝ≥0) : (c • x).comap f hf = c • x.comap f hf :=
  ext (by simp +contextual)

@[simp] theorem comap_add : (x ∔ y).comap f hf = x.comap f hf ∔ y.comap f hf :=
  ext (by simp +contextual)

@[simp] theorem inner_comap : ⟪x.comap f hf, y.comap f hf⟫ = ⟪x, y⟫ := by
  rw [← inner_apply _ _ (uniformVariable Γ), comap_apply _ _ _ (uniform_uniformVariable Γ),
    comap_apply _ _ _ (uniform_uniformVariable Γ),
    inner_apply]

theorem isConeEmbedding_comap : IsConeEmbedding fun z :
    CenteredFamily X Δ => z.comap f hf := ⟨fun _ _ => inner_comap ..⟩

@[simp] theorem norm_comap : ‖x.comap f hf‖ = ‖x‖ := (isConeEmbedding_comap f hf).norm_map x

@[simp] theorem dist_comap : dist (x.comap f hf) (y.comap f hf) = dist x y :=
  (isConeEmbedding_comap f hf).isometry.dist_eq x y

@[fun_prop] theorem continuous_comap : Continuous fun z : CenteredFamily X Δ => z.comap f hf :=
  (isConeEmbedding_comap f hf).isometry.continuous

theorem comap_surjective {f : Γ → Δ} (hf : Bijective f) :
    Surjective fun z : CenteredFamily X Δ => z.comap f (.of_bijective hf) := fun x => by
  obtain ⟨e, rfl⟩ : ∃ e : Γ ≃ Δ, e = f := ⟨.ofBijective f hf, rfl⟩
  exact ⟨x.comap e.symm (.of_bijective e.symm.bijective), by simp [comap_comap]⟩

theorem _root_.ModP.infoComp_comap {f : Γ → Δ} {ψ : Δ → α} (hf : IsBalanced f) :
    (infoComp X ψ).comap f hf = infoComp X (ψ ∘ f) :=
  ext fun E hE => by simp [hE, hE.comp hf, infoComp_apply, comp_assoc]

theorem _root_.ModP.one_comap {f : Γ → Δ} (hf : IsBalanced f) :
    (1 : CenteredFamily X Δ).comap f hf = infoComp X f :=
  infoComp_comap hf

theorem comap_one (bijective : Bijective f) :
    (1 : CenteredFamily X Δ).comap f (.of_bijective bijective) = 1 :=
  (one_comap _).trans (infoComp_comp_of_injective (ψ := id) bijective.injective)

@[simp] theorem _root_.ModP.inner_comap_one : ⟪x.comap f hf, 1⟫ = ⟪x, 1⟫ := by
  obtain ⟨E, hE⟩ : ∃ E, Uniform E := ⟨_, uniform_uniformVariable Γ⟩
  have hD := hE.comp hf
  have on_D : DependsOnVar (x (f ∘ E)) (f ∘ E) := x.dependsOnVar hD
  have on_E : DependsOnVar (x (f ∘ E)) E := on_D.mono (.comp_left .rfl f)
  rw [← inner_apply_info _ hE, comap_apply _ _ _ hE, ← x.inner_apply_info hD]
  exact (hE.inner_info_le on_D hD.dependsOnFinite).antisymm
    (hD.inner_info_le on_E hE.dependsOnFinite)

end Comap

variable {x y E}

theorem inner_apply_oppositeInfo (x : CenteredFamily X Γ) (hE : Uniform E) :
    ⟪x E, oppositeInfo X E⟫ = -⟪x, 1⟫ := by
  rw [(hE.splits_oppositeInfo (x.dependsOnVar hE)).inner_eq_neg hE.isOpposite_oppositeInfo,
    x.inner_apply_info hE]

theorem _root_.ModP.inner_one_eq_sum {ι : Type} {s : Finset ι} {x : ι → CenteredFamily X Γ}
    (above : ∀ D, Uniform D → ∀ u, ∑ i ∈ s, ⟪x i D, u⟫ ≤ ⟪y D, u⟫) :
    ⟪y, 1⟫ = ∑ i ∈ s, ⟪x i, 1⟫ := by
  have hD := uniform_uniformVariable Γ
  have negated : ∑ i ∈ s, -⟪x i, 1⟫ ≤ -⟪y, 1⟫ := by
    simpa only [inner_apply_oppositeInfo _ hD] using above _ hD (oppositeInfo X (uniformVariable Γ))
  refine le_antisymm (by simpa using negated) ?_
  simpa only [inner_apply_info _ hD] using above _ hD (info X (uniformVariable Γ))

theorem _root_.ModP.inner_coneAdd_one (x y : CenteredFamily X Γ) :
    ⟪x ∔ y, 1⟫ = ⟪x, 1⟫ + ⟪y, 1⟫ := by
  simpa using inner_one_eq_sum (s := .univ) (x := ![x, y]) fun D _ u => by
    simpa [inner_comm _ u] using inner_add_inner_le u (x D) (y D)

theorem splits_smul_one (θ : ℝ≥0) (x y : CenteredFamily X Γ) : Splits x y (θ • 1) := by
  refine .smul ?_ θ
  simp only [Splits, inner_comm (1 : CenteredFamily X Γ), inner_coneAdd_one]

theorem inner_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    ⟪x, y ∔ θ • 1⟫ = ⟪x, y⟫ + θ * ⟪x, 1⟫ := by
  rw [(splits_smul_one θ x y).rotate, CatZeroCone.inner_smul_right]

theorem dist_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    dist (x ∔ θ • 1) (y ∔ θ • 1) = dist x y :=
  (splits_smul_one θ x y).dist_coneAdd_coneAdd

section Map

variable (x y) (f : Γ → Δ) (hf : IsBalanced f)

def map : CenteredFamily X Δ := (isConeEmbedding_comap f hf).nearest x

theorem map_apply (hE : Uniform E) : x.map f hf (f ∘ E) = condProj (f ∘ E) (x E) := by
  obtain ⟨z, eq⟩ :=
    exists_apply_eq_of_dependsOnVar (hE.comp hf) (dependsOnVar_condProj (f ∘ E) (x E))
  have near (z' : CenteredFamily X Δ) : dist x (z.comap f hf) ≤ dist x (z'.comap f hf) := by
    simp only [← dist_apply x _ E, comap_apply _ _ _ hE, eq]
    exact (z'.dependsOnVar (hE.comp hf)).dist_condProj_le _
  rw [← eq, map, ← (isConeEmbedding_comap f hf).eq_nearest_of_dist_le (near _)]

theorem one_map {f : Γ → Δ} (hf : IsBalanced f) : (1 : CenteredFamily X Γ).map f hf = 1 :=
  (isConeEmbedding_comap f hf).nearest_eq_of_inner_eq fun z =>
    by rw [inner_comm, inner_comap_one, inner_comm]

@[simp] theorem map_id (h : IsBalanced (id : Γ → Γ)) : x.map id h = x :=
  (isConeEmbedding_comap id h).nearest_eq_of_inner_eq fun z => by rw [comap_id]

theorem map_smul (c : ℝ≥0) : (c • x).map f hf = c • x.map f hf :=
  (isConeEmbedding_comap f hf).nearest_smul c x

theorem dist_map_le : dist (x.map f hf) (y.map f hf) ≤ dist x y :=
  (isConeEmbedding_comap f hf).dist_nearest_le x y

theorem inner_comap_le_inner_map (z : CenteredFamily X Δ) : ⟪x, z.comap f hf⟫ ≤ ⟪x.map f hf, z⟫ :=
  (isConeEmbedding_comap f hf).inner_le_inner_nearest x z

variable {x f}

theorem map_comap_comm_of_bijective {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {u : Θ → Γ} {u' : Θ' → Δ}
    {f' : Θ → Θ'} {hf' : IsBalanced f'} (hu : IsBalanced u) (hu' : Bijective u')
    (cover : f ∘ u = u' ∘ f') : (x.comap u hu).map f' hf' =
      (x.map f hf).comap u' (.of_bijective hu') :=
  (isConeEmbedding_comap f hf).nearest_map x (isConeEmbedding_comap f' hf')
    (isConeEmbedding_comap u hu).isometry (comap_surjective hu')
    fun _ => by simp only [comap_comap, cover]

theorem map_comp_comap {u : Θ → Γ} (hu : IsBalanced u) :
    (x.comap u hu).map (f ∘ u) (hf.comp hu) = x.map f hf :=
  (map_comap_comm_of_bijective hf hu bijective_id rfl).trans (comap_id ..)

end Map

def prod (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) : CenteredFamily X (Γ × Δ) :=
  x.comap Prod.fst isBalanced_fst ∔ y.comap Prod.snd isBalanced_snd

variable {x' y' : CenteredFamily X Δ} {D : SampleSpace → Δ}

theorem prod_pair (h : Uniform (pair E D)) : x.prod x' (pair E D) = x E ∔ x' D := by
  simp only [prod, add_apply, comap_apply, h]
  rfl

theorem smul_prod (c : ℝ≥0) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) :
    c • x.prod y = (c • x).prod (c • y) := by
  simp [prod, smul_coneAdd]

theorem one_prod_one : (1 : CenteredFamily X Γ).prod (1 : CenteredFamily X Δ) = 1 := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact eq_of_apply_eq (pair E D) (by simp [prod_pair, h, h.fst, h.snd, info_pair h.independent])

theorem prod_smul_one (c : ℝ≥0) :
    (c • 1 : CenteredFamily X Γ).prod (c • 1 : CenteredFamily X Δ) = c • 1 := by
  rw [← smul_prod, one_prod_one]

theorem inner_coneSum_apply {σ : Type} [Fintype σ] {E : SampleSpace → σ → Γ} (hE : Uniform E)
    (x y : σ → CenteredFamily X Γ) :
    ⟪coneSum .univ fun i => x i (E · i), coneSum .univ fun i => y i (E · i)⟫ =
      ∑ i, ⟪x i, y i⟫ := by
  let On (t : Finset σ) (u : X) := IsCentered u ∧ DependsOnVar u fun ω (j : t) => E ω j
  have term (z : CenteredFamily X Γ) (i) : DependsOnVar (z (E · i)) (E · i) :=
    z.dependsOnVar (hE.apply i)
  have add (z : CenteredFamily X Γ) {i t u} (hi : i ∉ t) :
      On t u → On (t.cons i hi) (z (E · i) ∔ u) := by
    rintro ⟨_, hu⟩
    refine ⟨inferInstance, .coneAdd ((term z i).mono ?_) (hu.mono ?_)⟩ <;>
      simp +contextual [FactorsThrough, funext_iff]
  have orthogonal {i t u v} (hi : i ∉ t) : On t u → On t v →
      ⟪x i (E · i) ∔ u, y i (E · i) ∔ v⟫ = ⟪x i, y i⟫ + ⟪u, v⟫ := by
    rintro ⟨_, hu⟩ ⟨_, hv⟩
    rw [(hE.independent_of_notMem hi).inner_coneAdd_coneAdd (term _ i) hu (term _ i) hv,
      inner_apply]
  refine And.left <| coneSum_induction_on₂
    (P := fun t u v => ⟪u, v⟫ = ∑ i ∈ t, ⟪x i, y i⟫ ∧ On t u ∧ On t v) .univ ?_ ?_
  · exact ⟨by simp, ⟨inferInstance, .zero _⟩, inferInstance, .zero _⟩
  · rintro i - t hi u v ⟨sum, hu, hv⟩
    refine ⟨?_, add (x i) hi hu, add (y i) hi hv⟩
    rw [orthogonal hi hu hv, sum, Finset.sum_cons]

theorem prod_add_prod : x.prod x' ∔ y.prod y' = (x ∔ y).prod (x' ∔ y') := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  refine eq_of_apply_eq (pair E D) ?_
  simpa only [add_apply, prod_pair h] using h.independent.coneAdd_coneAdd_coneAdd_comm
    (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd) (y.dependsOnVar h.fst) (y'.dependsOnVar h.snd)

@[simp] theorem inner_prod : ⟪x.prod x', y.prod y'⟫ = ⟪x, y⟫ + ⟪x', y'⟫ := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  simpa only [← prod_pair h, inner_apply] using h.independent.inner_coneAdd_coneAdd
    (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd) (y.dependsOnVar h.fst) (y'.dependsOnVar h.snd)

theorem inner_prod_le_of_add_smul_one_eq {u : CenteredFamily X (Γ × Δ)} {c c' : ℝ≥0}
    (agree : u ∔ (c • 1 : CenteredFamily X Γ).prod (c' • 1) = (y ∔ c • 1).prod (y' ∔ c' • 1)) :
    ⟪x.prod x', u⟫ ≤ ⟪x, y⟫ + ⟪x', y'⟫ := by
  have paired :
      ⟪x.prod x', u⟫ + (c * ⟪x, 1⟫ + c' * ⟪x', 1⟫) ≤ ⟪x, y ∔ c • 1⟫ + ⟪x', y' ∔ c' • 1⟫ := by
    simpa only [agree, inner_prod, CatZeroCone.inner_smul_right] using
      inner_add_inner_le (x.prod x') u (.prod (c • 1) (c' • 1))
  linarith [inner_add_smul_one x y c, inner_add_smul_one x' y' c']

@[simp] theorem inner_prod_one : ⟪x.prod x', 1⟫ = ⟪x, 1⟫ + ⟪x', 1⟫ := by
  rw [← one_prod_one, inner_prod]

theorem norm_prod_sq : ‖x.prod x'‖ ^ 2 = ‖x‖ ^ 2 + ‖x'‖ ^ 2 := by
    simp only [← inner_self, inner_prod]

theorem dist_prod_sq : dist (x.prod x') (y.prod y') ^ 2 = dist x y ^ 2 + dist x' y' ^ 2 := by
  simp only [dist_sq_eq, norm_prod_sq, inner_prod]
  ring

theorem map_prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {f : Γ → Δ} {w : CenteredFamily X Θ}
    {g : Θ → Θ'} (hf : IsBalanced f) (hg : IsBalanced g) :
    (x.prod w).map _ (hf.prodMap hg) = (x.map f hf).prod (w.map g hg) := by
  obtain ⟨E, C, h⟩ := exists_uniform_pair Γ Θ
  have h' : Uniform (pair (f ∘ E) (g ∘ C)) := h.comp (hf.prodMap hg)
  refine eq_of_apply_eq (pair (f ∘ E) (g ∘ C)) ((map_apply _ _ _ h).trans ?_)
  rw [prod_pair h, prod_pair h', map_apply _ _ _ h.fst, map_apply _ _ _ h.snd]
  exact h.independent.condProj_pair_coneAdd (x.dependsOnVar h.fst) (w.dependsOnVar h.snd)
    (.comp_left .rfl f) (.comp_left .rfl g)

@[simp] theorem map_fst_prod : (x.prod x').map Prod.fst isBalanced_fst = x :=
  (isConeEmbedding_comap _ _).nearest_eq_of_inner_eq fun z => by
    simpa [prod] using inner_prod (y := z) (y' := (0 : CenteredFamily X Δ))

theorem map_snd_prod : (x.prod x').map Prod.snd isBalanced_snd = x' :=
  (isConeEmbedding_comap _ _).nearest_eq_of_inner_eq fun z => by
    simpa [prod] using inner_prod (y := (0 : CenteredFamily X Γ)) (y' := z)

theorem inner_map_add_comap_one_le {π : Θ → Δ} {π' : Θ → Γ} (both : Bijective fun d => (π d, π' d))
    (hπ : IsBalanced π) (hπ' : IsBalanced π') (z : CenteredFamily X Θ) (x : CenteredFamily X Γ) :
    ⟪(z ∔ x.comap π' hπ').map π hπ, 1⟫ ≤ ⟪z, 1⟫ := by
  obtain ⟨T, hT⟩ : ∃ T : SampleSpace → Θ, Uniform T := ⟨_, uniform_uniformVariable Θ⟩
  have hD := hT.comp hπ
  obtain ⟨I, hI⟩ := hD.dependsOnFinite
  let o := EntropyCone.point X (.block (-1) I)
  set u := z ∔ x.comap π' hπ'
  have far (σ : LocalPerm) (J) (off : Disjoint I J)
      (known : (σ • (π' ∘ T)).FactorsThrough (pattern J)) : -⟪z, 1⟫ ≤ ⟪σ • u T, o⟫ := by
    rw [u.smul_apply_eq_apply_smul σ hT]
    let T' := σ • T
    have hT' : Uniform T' := hT.smul σ
    have first : -⟪z, 1⟫ ≤ ⟪z T', o⟫ := by
      rw [← inner_apply_info _ hT']
      exact (z.dependsOnVar hT').neg_inner_info_le_inner_block hT'.dependsOnFinite I
    have second : 0 ≤ ⟪x (π' ∘ T'), o⟫ :=
      ((x.dependsOnVar (hT'.comp hπ')).mono known).inner_block_nonneg off.symm
    calc -⟪z, 1⟫ ≤ ⟪z T', o⟫ + ⟪x (π' ∘ T'), o⟫ := by linarith
      _ ≤ ⟪u T', o⟫ := by simpa [u, hT', inner_comm _ o] using inner_add_inner_le ..
  have apart : Independent (π' ∘ T) (π ∘ T) := (hT.comp (.of_bijective both)).independent.symm
  have depends : DependsOnVar (u T) (pair (π ∘ T) (π' ∘ T)) :=
    (u.dependsOnVar hT).mono fun _ _ eq => both.1 eq
  have limit : -⟪z, 1⟫ ≤ ⟪condProj (π ∘ T) (u T), o⟫ :=
    depends.le_inner_condProj apart FactorsThrough.rfl I fun σ _ => far σ
  calc ⟪u.map π hπ, 1⟫ = ⟪condProj (π ∘ T) (u T), info X (π ∘ T)⟫ := by
        rw [← map_apply _ _ hπ hT, inner_apply_info _ hD]
    _ ≤ ⟪condProj (π ∘ T) (u T), info X (pattern I)⟫ :=
        hD.inner_info_le ((dependsOnVar_condProj _ _).mono hI) (dependsOnFinite_pattern I)
    _ ≤ -⟪condProj (π ∘ T) (u T), o⟫ :=
        le_neg_iff_add_nonpos_right.2 ((isOpposite_block I).inner_add_inner_nonpos _)
    _ ≤ ⟪z, 1⟫ := neg_le.1 limit

attribute [irreducible] toFun mk comap

end CenteredFamily

end ModP
