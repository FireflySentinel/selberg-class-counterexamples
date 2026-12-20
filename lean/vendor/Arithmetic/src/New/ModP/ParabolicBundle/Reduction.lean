module

public import New.Foundations.Sections.HarderNarasimhan

@[expose] public section

open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N)

namespace ValuedModule.Reduction

variable [Infinite K]

theorem app_le_comap_localParameter (x : Subbundle M) (s : OnePoint k) (e : ℕ) :
    r.app (x.sections e) ≤
      (r.app (x.sections (e + 1))).comap (mulLocalParameter s e) := by
  let T := (r.app (x.sections e)).hom (r.app (x.sections (e + 1)))
  have monomial (i t) (eq : localParameter t = (.X i : K[X,Y])) :
      mulMatrix (.X i) e (e + 1) ∈ T := by
    simpa [mulMatrix_map] using r.isLax.mem_hom (mulMatrix (.X i) e (e + 1))
      (by simp [mulMatrix_map, Sub.mem_hom, ← eq, ← x.isSaturatedAt_sections t e])
  have zero := monomial 0 (0 : K) (by simp [localParameter])
  have infty := monomial 1 .infty rfl
  suffices mulLocalParameter s e ∈ T from
    Sub.le_infComap_iff.2 ⟨le_top, this⟩
  cases s with
  | infty => exact infty
  | coe c =>
    convert T.sub_mem zero (T.smul_mem c infty)
    ext
    simp [mulMatrix, formMatrix, formRows, localParameter, sub_mul, MvPolynomial.C_mul']

variable [Infinite k]

theorem preservesRank_span_app : PreservesRank fun e (A : M.Sub (Fin e)) => span (r.app A) := by
  let c (x : Subbundle M) (e) := r.app (x.sections e)
  have grows (x) : Monotone fun e => span (c x e) := monotone_nat_of_le_succ fun e =>
    (span_map_localParameter .infty _).ge.trans
      (span_mono (Sub.map_le_iff_le_comap.2 (r.app_le_comap_localParameter x _ e)))
  refine {
    top_le := val_top_eq_one.le
    mono _ _ _ le := span_mono (r.isLax.monotone le)
    grows
    dim_le _ _ := (r.dim_app _).ge.trans dim_le_mul_val_span
    val_le x e := ?_ }
  have dim_values_le (s) : dim ((c x (e + 1)).valuesAt s) ≤ dim (c x (e + 1)) - dim (c x e) := by
    grw [dim_eq_dim_comap_add_dim_valuesAt s (c x (e + 1)), ← r.app_le_comap_localParameter,
      add_sub_cancel_left]
  calc val (span (c x e))
    _ ≤ val (span (c x (e + 1))) := val_mono (grows x e.le_succ)
    _ ≤ dim (c x (e + 1)) - dim (c x e) := le_of_tendsto' (tendsto_val_span _) dim_values_le
    _ = val (span (x.sections (e + 1))) := by
        simp [c, r.dim_app, val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections)]
    _ ≤ val x := val_mono (x.span_sections_le _)

def subbundleHom : MetricLatticeHom (Subbundle M) (Subbundle N) := r.preservesRank_span_app.induced

theorem app_le_sections (x : Subbundle M) (e : ℕ) :
    r.app (x.sections e) ≤ (r.subbundleHom x).sections e :=
  (gc_span_sections e).le_u (r.preservesRank_span_app.le_induced (x.span_sections_le e))

theorem subbundleHom_const (S : M.Sub Unit) : r.subbundleHom (const M S) = const N (r.app S) :=
  (r.preservesRank_span_app.induced_const S).trans (congrArg span (r.app_pow ..))

theorem subbundleHom_mem {x : Subbundle M} (hx : x ∈ Subbundle.finiteDegree M) :
    r.subbundleHom x ∈ Subbundle.finiteDegree N :=
  BddAbove.range_mono _ (fun e => sub_le_sub (congrArg _ (r.subbundleHom.val_map x)).le
    ((r.dim_app _).ge.trans (dim_mono (r.app_le_sections x e)))) hx

variable {ξ : BundleFiltration M}

theorem hasFiniteDegreeSteps_map_subbundleHom (hξ : ξ.HasFiniteDegreeSteps) :
    HasFiniteDegreeSteps (ξ.map r.subbundleHom) :=
  ⟨hξ.isFinite.map _, fun a => r.subbundleHom_mem (hξ.stepsIn a)⟩

theorem parabolicDegree_le_parabolicDegree_map {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {ν' : ι ↪ OnePoint k} {b : ι → OnePoint O} (hν : ∀ v, ν v = (b v).map (algebraMap O K))
    (hν' : ∀ v, ν' v = (b v).map σ) {z : ι → M.Filtration} {R : ι → ℕ}
    (hz : ∀ v, (z v).HasIntegerJumps (R v)) (hξ : ξ.HasFiniteDegreeSteps) :
    parabolicDegree ν z ξ ≤
      parabolicDegree ν' (z · |>.map r.subspaceHom) (ξ.map r.subbundleHom) := by
  set z' := (z · |>.map r.subspaceHom)
  have step (x) (hx : x ∈ finiteDegree M) :
      parabolicDegree ν z (indicator x) ≤ parabolicDegree ν' z' (indicator (r.subbundleHom x)) := by
    have reduces (e) : dim (x.sections e ⊓ parabolicSections ν z (R ·) e) ≤
        dim ((r.subbundleHom x).sections e ⊓ parabolicSections ν' z' (R ·) e) := by
      grw [← r.dim_app, r.isLax.monotone.map_inf_le, r.app_le_sections,
        r.app_parabolicSections_le hν hν']
    have reduced := tendsto_sub_dim_inf_sections (ν := ν') (z := z') (fun v => (hz v).map _)
      (r.subbundleHom_mem hx)
    rw [r.subbundleHom.val_map] at reduced
    exact (sub_le_sub_iff_left _).1 <| le_of_tendsto_of_tendsto' reduced
      (tendsto_sub_dim_inf_sections hz hx) fun e => sub_le_sub_left (reduces e) _
  rw [parabolicDegree_eq_lovasz _ _ hξ.isFinite, parabolicDegree_eq_lovasz _ _ (hξ.isFinite.map _),
    lovasz_map]
  exact hξ.isFinite.lovasz_mono (by simp [parabolicDegree_indicator, BoundedOrderHom.map_bot'])
    (by simp [z', parabolicDegree_indicator, BoundedOrderHom.map_top', mean_map])
    fun a => step _ (hξ.stepsIn a)

end ValuedModule.Reduction
