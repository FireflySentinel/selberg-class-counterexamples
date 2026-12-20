module

public import Lib.Analysis.TensorPowerTrick
public import Lib.Topology.Ultralimit
public import Lib.ValuedLattice.Closure
public import New.Foundations.RankModule.Completion
public import New.Foundations.Sections.Saturated

@[expose] public section

open Polynomial Filter Topology RankModule ValuedModule MetricLattice CompleteMetricLattice

noncomputable section

theorem Finset.sum_range_mul_div (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ .range (m * n), f (i / m) = m * ∑ j ∈ .range n, f j := by
  rw [mul_comm m n]
  simpa [sum_range, Fintype.sum_prod_type, mul_sum] using!
    finProdFinEquiv.symm.sum_comp fun p : Fin n × Fin m => f p.1

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K} [Infinite K] {s : OnePoint K} {e : ℕ}
  {A : M.Sub (Fin e)} {S : M.Sub Unit} {r : ℝ}

local notation "generic" => hyperfilter (OnePoint K)

def genericDim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) : ℝ :=
  limUnder generic fun s => dim (y s)

theorem tendsto_dim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) :
    Tendsto (fun s => dim (y s)) generic (𝓝 (genericDim y)) :=
  (generic).tendsto_limUnder_of_norm_le <| .of_forall fun _ =>
    (Real.norm_of_nonneg (val_nonneg _)).trans_le (dim_mono le_top)

variable (M) in

def familyPremodule : Premodule K where
  Obj ι _ := OnePoint K → M.Sub ι
  hom y y' := ⨅ s, (y s).hom (y' s)
  mapSup y t y' s := (y s).mapSup t (y' s)
  infComap y t y' s := (y s).infComap t (y' s)
  val := genericDim
  nonempty _ _ := inferInstance
  one_mem := by simp [M.one_mem]
  mul_mem := by
    simp only [Submodule.mem_iInf]
    exact fun h h' s => M.mul_mem (h s) (h' s)
  mem_mapSup := by simp [M.mem_mapSup, forall_and]
  mem_infComap := by simp [M.mem_infComap, forall_and]
  val_mono le := le_of_tendsto_of_tendsto' (tendsto_dim _) (tendsto_dim _) fun s =>
    M.val_mono ((Submodule.mem_iInf _).1 le s)
  modular y t y' := tendsto_nhds_unique ((tendsto_dim _).add (tendsto_dim _))
    (((tendsto_dim y).add (tendsto_dim y')).congr fun s => (M.modular (y s) t (y' s)).symm)

variable (M) in

abbrev GenericFibre : Type 1 := (familyPremodule M).completion.Sub Unit

def germ : LatticeHom (OnePoint K → M.Sub Unit) (GenericFibre M) where
  toFun := (familyPremodule M).toSub
  map_sup' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_mapSup y y' 1
  map_inf' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_infComap y y' 1

theorem tendsto_val_germ (y : _ → M.Sub Unit) :
    Tendsto (fun s => dim (y s)) generic (𝓝 (val (germ y))) :=
  (tendsto_dim y).trans_eq (congrArg 𝓝 ((familyPremodule M).val_toSub y).symm)

theorem tendsto_dist_germ (y y' : _ → M.Sub Unit) :
    Tendsto (fun s => dist (y s) (y' s)) generic (𝓝 (dist (germ y) (germ y'))) := by
  simp only [MetricLattice.dist_eq, ← SupHomClass.map_sup, ← InfHomClass.map_inf]
  exact (tendsto_val_germ (y ⊔ y')).sub (tendsto_val_germ (y ⊓ y'))

theorem germ_congr {y y' : _ → M.Sub Unit} (eq : y =ᶠ[cofinite] y') : germ y = germ y' :=
  dist_eq_zero.1 <| tendsto_nhds_unique (tendsto_dist_germ y y') <|
    tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite (eq.mono fun _ => dist_eq_zero.2))

theorem val_germ {y : _ → M.Sub Unit} (eq : ∀ᶠ s in cofinite, dim (y s) = r) : val (germ y) = r :=
  tendsto_nhds_unique (tendsto_val_germ y)
    (tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite eq))

instance : CompleteMetricLattice (GenericFibre M) :=
  have dense : DenseRange germ := (familyPremodule M).denseRange_toSub Unit
  { top := germ ⊤
    bot := germ ⊥
    le_top x := dense.induction_on x isClosed_Iic fun _ => OrderHomClass.mono germ le_top
    bot_le x := dense.induction_on x isClosed_Ici fun _ => OrderHomClass.mono germ bot_le
    val_bot := val_germ (y := ⊥) (by simp [dim_bot]) }

variable (M) in

def Subbundle : Type 1 :=
  closure (latticeClosure {germ A.valuesAt | (e : ℕ) (A : M.Sub (Fin e))})

namespace Subbundle

instance : CompleteMetricLattice (Subbundle M) :=
  .ofClosure ⟨1, .pow ⊥ _, congrArg germ (funext (valuesAt_pow_one ⊥))⟩
    ⟨1, .pow ⊤ _, congrArg germ (funext (valuesAt_pow_one ⊤))⟩

theorem val_top_eq_one : val (⊤ : Subbundle M) = 1 := val_germ (y := ⊤) (by simp [dim_top])

variable (A) in

def span : Subbundle M := ⟨_, subset_closure (subset_latticeClosure ⟨e, A, rfl⟩)⟩

variable {n : ℕ} {B : M.Sub (Fin n)} (x : Subbundle M) {x' : Subbundle M}

variable (A) in

theorem tendsto_val_span : Tendsto (fun s => dim (A.valuesAt s)) generic (𝓝 (val (span A))) :=
  tendsto_val_germ _

theorem span_le_span (le : ∀ᶠ s in cofinite, A.valuesAt s ≤ B.valuesAt s) : span A ≤ span B :=
  le_of_inf_eq (α := GenericFibre M) <|
    (germ.map_inf' ..).symm.trans (germ_congr (le.mono fun _ => inf_eq_left.2))

theorem span_congr (eq : ∀ᶠ s in cofinite, A.valuesAt s = B.valuesAt s) : span A = span B :=
  Subtype.ext (germ_congr eq)

@[gcongr] theorem span_mono {A' : M.Sub (Fin e)} (le : A ≤ A') : span A ≤ span A' :=
  span_le_span (.of_forall fun _ => Sub.map_mono _ le)

variable (s A) in

theorem span_map_localParameter :
    span (A.map (mulLocalParameter s e)) = span A :=
  span_congr ((eventually_cofinite_ne s).mono fun _ ne => valuesAt_map_localParameter ne A)

section Saturated

variable {c : ∀ e, M.Sub (Fin e)} (hc : ∀ᶠ s in cofinite, IsSaturatedAt c s)
include hc

theorem monotone_span : Monotone fun e => span (c e) := fun _ _ le =>
  let ⟨s, hs⟩ := hc.exists
  span_le_span ((eventually_cofinite_ne s).mono fun _ ne => hs.monotone_valuesAt ne le)

theorem val_span_eq_dim_sub (e : ℕ) : val (span (c e)) = dim (c e) - dim (c (e - 1)) :=
  val_germ (hc.mono fun _ hs => hs.dim_valuesAt e)

theorem dim_eq_sum_val_span (e : ℕ) : dim (c e) = ∑ j ∈ .range e, val (span (c (j + 1))) := by
  simpa [val_span_eq_dim_sub hc, dim_of_isEmpty] using! (Finset.sum_range_sub (dim <| c ·) e).symm

end Saturated

def sections (e : ℕ) : M.Sub (Fin e) := sSup {A | span A ≤ x}

theorem gc_span_sections (e : ℕ) : GaloisConnection span (sections (M := M) · e) := by
  have lipschitz : LipschitzWith 1 (span : M.Sub (Fin e) → _) := .mk_one fun A B =>
    le_of_tendsto' (tendsto_dist_germ _ _) fun _ => RankModule.dist_map_le _ A B
  have sup (A B : M.Sub (Fin e)) : span (A ⊔ B) = span A ⊔ span B := Subtype.ext <|
    (congrArg germ (funext fun _ => (Sub.gc_map_comap _).l_sup)).trans (germ.map_sup' ..)
  have bot : span (⊥ : M.Sub (Fin e)) = ⊥ := eq_bot_of_val_nonpos (val_germ (by simp [dim_bot])).le
  have attained (x : Subbundle M) : span (x.sections e) ≤ x := by
    let S := {A : M.Sub (Fin e) | span A ≤ x}
    have closed : IsClosed S := isClosed_le lipschitz.continuous continuous_const
    have joins : SupClosed S := fun A hA B hB => (sup A B).trans_le (sup_le hA hB)
    have nonempty : S.Nonempty := ⟨⊥, bot.trans_le bot_le⟩
    show sSup S ∈ S
    exact closed.sInf_mem_of_directedOn (L := (M.Sub _)ᵒᵈ) subset_rfl nonempty joins.directedOn
  exact fun A x => ⟨fun le => le_sSup le, fun le => (span_mono le).trans (attained x)⟩

variable (e) in
theorem span_sections_le : span (x.sections e) ≤ x := (gc_span_sections e).l_u_le x

variable (s) in

theorem isSaturatedAt_sections : IsSaturatedAt x.sections s := fun e =>
  eq_of_forall_le_iff fun A => by
    rw [← Sub.map_le_iff_le_comap, ← gc_span_sections, span_map_localParameter, gc_span_sections]

theorem monotone_span_sections : Monotone fun e => span (x.sections e) :=
  monotone_span (.of_forall x.isSaturatedAt_sections)

variable (s) in
theorem monotone_valuesAt_sections : Monotone fun e => (x.sections e).valuesAt s :=
  let ⟨t, ne⟩ := exists_ne s
  (x.isSaturatedAt_sections t).monotone_valuesAt ne.symm

variable (s e) in

theorem dim_valuesAt_sections : dim ((x.sections e).valuesAt s) = val (span (x.sections e)) := by
  rw [val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections),
    (x.isSaturatedAt_sections s).dim_valuesAt]

def sectionDeficit (e : ℕ) : ℝ := e * val x - dim (x.sections e)

theorem sectionDeficit_eq_sum :
    x.sectionDeficit e = ∑ j ∈ .range e, (val x - val (span (x.sections (j + 1)))) := by
  simp [sectionDeficit, dim_eq_sum_val_span (.of_forall x.isSaturatedAt_sections)]

theorem monotone_sectionDeficit : Monotone x.sectionDeficit := monotone_nat_of_le_succ fun e => by
  simp only [sectionDeficit_eq_sum, Finset.sum_range_succ]
  linarith [val_mono (x.span_sections_le (e + 1))]

theorem sectionDeficit_nonneg : 0 ≤ x.sectionDeficit e := by
  simpa [sectionDeficit_eq_sum (e := 0)] using x.monotone_sectionDeficit e.zero_le

theorem dim_le_mul_val_span : dim A ≤ e * val (span A) :=
  (dim_mono ((gc_span_sections e).le_u_l A)).trans (sub_nonneg.1 (span A).sectionDeficit_nonneg)

theorem sectionDeficit_sup_add_sectionDeficit_inf_le : (x ⊔ x').sectionDeficit e +
    (x ⊓ x').sectionDeficit e ≤ x.sectionDeficit e + x'.sectionDeficit e := by
  have join := dim_mono (M := M) ((gc_span_sections e).monotone_u.le_map_sup x x')
  simp only [sectionDeficit, (gc_span_sections e).u_inf]
  linear_combination join + e * val_sup_add_val_inf x x' -
    val_sup_add_val_inf (x.sections e) (x'.sections e)

variable (M) in

def finiteDegree : Sublattice (Subbundle M) where
  carrier := {x | BddAbove (.range x.sectionDeficit)}
  supClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊓ x').sectionDeficit_nonneg, add_zero]
  infClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊔ x').sectionDeficit_nonneg, zero_add]

theorem span_mem : span A ∈ finiteDegree M := by
  set x := span A
  have spans (j) (le : e ≤ j) : span (x.sections (j + 1)) = x :=
    (x.span_sections_le _).antisymm <|
      calc x = span (x.sections e) := ((gc_span_sections e).l_u_l_eq_l A).symm
        _ ≤ _ := x.monotone_span_sections (le.trans j.le_succ)
  refine (tendsto_atTop_of_eventually_const (x := x.sectionDeficit e) (i₀ := e)
    fun n le => ?_).bddAbove_range
  simp only [sectionDeficit_eq_sum]
  exact Finset.eventually_constant_sum (by simp +contextual [spans]) le

theorem dense_finiteDegree : Dense (finiteDegree M : Set (Subbundle M)) := by
  let incl : LatticeHom (Subbundle M) (GenericFibre M) :=
    ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have generated : latticeClosure {germ A.valuesAt | (e : ℕ) (A : M.Sub (Fin e))} ⊆
      (finiteDegree M).map incl :=
    latticeClosure_min (fun _ ⟨_, A, eq⟩ => ⟨span A, span_mem, eq⟩) (Sublattice.isSublattice _)
  exact Subtype.dense_iff.2 (closure_mono generated)

variable (M) in

def const : MetricLatticeHom (M.Sub Unit) (Subbundle M) where
  toFun S := span (S.pow (Fin 1))
  monotone' _ _ le := span_mono (Sub.box_mono fun _ => le)
  val_map _ := val_germ (by simp [valuesAt_pow_one])
  map_top' := Subtype.ext <| congrArg germ <| funext (valuesAt_pow_one ⊤)

theorem const_mem (S : M.Sub Unit) : const M S ∈ finiteDegree M := span_mem

theorem top_mem_finiteDegree : ⊤ ∈ finiteDegree M := (const M).map_top' ▸ const_mem ⊤

theorem bot_mem : ⊥ ∈ finiteDegree M := (const M).map_bot' ▸ const_mem ⊥

theorem sections_const (S : M.Sub Unit) : (const M S).sections e = S.pow (Fin e) := by
  have values : span (S.pow (Fin e)) ≤ const M S := span_le_span <| .of_forall fun s => by
    grw [valuesAt_pow_one, Sub.valuesAt, Sub.map_pow_le, Sub.pow_unit]
  have dim_le : dim ((const M S).sections e) ≤ dim (S.pow (Fin e)) := by
    grw [sub_nonneg.1 (sectionDeficit_nonneg _), MetricLatticeHom.val_map, dim_pow,
      Fintype.card_fin]
  exact (eq_of_le_of_val_le ((gc_span_sections e).le_u values) dim_le).symm

structure PreservesRank {L : Type*} [CompleteMetricLattice L] (g : ∀ e, M.Sub (Fin e) → L) :
    Prop where
  top_le : val (⊤ : L) ≤ 1
  mono e : Monotone (g e)
  grows x : Monotone fun e => g e (sections x e)
  dim_le x e : dim (sections x e) ≤ e * val (g e (sections x e))
  val_le x e : val (g e (sections x e)) ≤ val x

namespace PreservesRank

variable {L : Type*} [CompleteMetricLattice L] {g : ∀ e, M.Sub (Fin e) → L} (hg : PreservesRank g)
include hg

theorem exists_extension : ∃ F : MetricLatticeHom (Subbundle M) L,
    ∀ x ∈ finiteDegree M, F x = ⨆ e, g e (x.sections e) := by
  let join (x) := ⨆ e, g e (sections x e)
  have upper (x) : val (join x) ≤ val x :=
    le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_atTop_iSup (hg.grows x))) (hg.val_le x)
  have lower (x) (hx : x ∈ finiteDegree M) : val x ≤ val (join x) :=
    le_of_forall_nat_mul_le_add fun e =>
      calc e * val x = dim (x.sections e) + x.sectionDeficit e := (add_sub_cancel ..).symm
        _ ≤ e * val (join x) + ⨆ e, x.sectionDeficit e := by
          grw [hg.dim_le, val_mono (le_iSup (fun e => g e (x.sections e)) e), ← le_ciSup hx e]
  have mono : Monotone join := fun _ _ le =>
    iSup_mono fun e => hg.mono e ((gc_span_sections e).monotone_u le)
  exact MetricLatticeHom.exists_extension_of_dense dense_finiteDegree mono
    (hg.top_le.trans val_top_eq_one.ge) fun x hx => (upper x).antisymm (lower x hx)

def induced : MetricLatticeHom (Subbundle M) L := hg.exists_extension.choose

variable {x} in

theorem induced_eq_iSup (hx : x ∈ finiteDegree M) : hg.induced x = ⨆ e, g e (x.sections e) :=
  hg.exists_extension.choose_spec x hx

variable {x} in

theorem le_induced (le : span A ≤ x) : g e A ≤ hg.induced x :=
  calc g e A ≤ g e ((span A).sections e) := hg.mono e ((gc_span_sections e).le_u_l A)
    _ ≤ hg.induced (span A) := (le_iSup _ e).trans (hg.induced_eq_iSup span_mem).ge
    _ ≤ hg.induced x := hg.induced.mono le

theorem induced_span (large : val (span A) ≤ val (g e A)) : hg.induced (span A) = g e A :=
  (eq_of_le_of_val_le (hg.le_induced le_rfl) (by rwa [hg.induced.val_map])).symm

theorem induced_const (S : M.Sub Unit) : hg.induced (const M S) = g 1 (S.pow (Fin 1)) :=
  have large : dim S ≤ val (g 1 (S.pow (Fin 1))) := by
    simpa [↓sections_const, dim_pow] using hg.dim_le (const M S) 1
  hg.induced_span (((const M).val_map S).trans_le large)

end PreservesRank

variable (M s) in

theorem preservesRank_valuesAt : PreservesRank fun e (A : M.Sub (Fin e)) => A.valuesAt s where
  top_le := by simp
  mono _ _ _ le := valuesAt_mono le s
  grows := monotone_valuesAt_sections s
  dim_le x e := dim_le_mul_val_span.trans_eq (congrArg _ (x.dim_valuesAt_sections s e).symm)
  val_le x e := (x.dim_valuesAt_sections s e).trans_le (val_mono (x.span_sections_le e))

variable (s) in

def fibre : MetricLatticeHom (Subbundle M) (M.Sub Unit) := (preservesRank_valuesAt M s).induced

variable {x} in

theorem valuesAt_le_fibre (le : span A ≤ x) : A.valuesAt s ≤ fibre s x :=
  (preservesRank_valuesAt M s).le_induced le

variable (s e) in

theorem valuesAt_sections_le : (x.sections e).valuesAt s ≤ fibre s x :=
  valuesAt_le_fibre (x.span_sections_le e)

variable {x}

theorem fibre_span : fibre s (span A) = ((span A).sections e).valuesAt s := by
  nth_rw 1 [← (gc_span_sections e).l_u_l_eq_l A]
  exact (preservesRank_valuesAt M s).induced_span (dim_valuesAt_sections ..).ge

theorem fibre_const (S : M.Sub Unit) : fibre s (const M S) = S :=
  ((preservesRank_valuesAt M s).induced_const S).trans (valuesAt_pow_one S s)

variable (φ : RationalMap K)

variable (x e) in

theorem val_span_map_substitutionMatrix :
    val (span ((x.sections e).map (φ.substitutionMatrix e))) = val (span (x.sections e)) :=
  val_germ <| .of_forall fun s => by rw [valuesAt_map_substitutionMatrix, dim_valuesAt_sections]

variable (M) in

theorem preservesRank_substitution :
    PreservesRank fun e (A : M.Sub (Fin e)) => span (A.map (φ.substitutionMatrix e)) where
  top_le := val_top_eq_one.le
  mono _ _ _ le := span_mono (Sub.map_mono _ le)
  grows x _ _ le := span_le_span <| .of_forall fun s => by
    simpa only [valuesAt_map_substitutionMatrix] using x.monotone_valuesAt_sections (φ s) le
  dim_le x e := val_span_map_substitutionMatrix e x φ ▸ dim_le_mul_val_span
  val_le x e := val_span_map_substitutionMatrix e x φ ▸ val_mono (x.span_sections_le e)

def pullback : MetricLatticeHom (Subbundle M) (Subbundle M) :=
  (preservesRank_substitution M φ).induced

variable (x e) in

theorem map_substitutionMatrix_sections_le :
    (x.sections e).map (φ.substitutionMatrix e) ≤ (pullback φ x).sections _ :=
  (gc_span_sections _).le_u ((preservesRank_substitution M φ).le_induced (x.span_sections_le e))

theorem pullback_const : pullback φ (const M S) = const M S :=
  ((preservesRank_substitution M φ).induced_const S).trans <| span_congr <|
    .of_forall fun s => by rw [valuesAt_map_substitutionMatrix, valuesAt_pow_one, valuesAt_pow_one]

theorem fibre_pullback : fibre s (pullback φ x) = fibre (φ s) x := by
  refine dense_finiteDegree.induction (fun x hx => ?_)
    (isClosed_eq ((fibre s).continuous.comp (pullback φ).continuous) (fibre _).continuous) x
  have le : fibre (φ s) x ≤ fibre s (pullback φ x) := by
    refine ((preservesRank_valuesAt M _).induced_eq_iSup hx).trans_le (iSup_le fun e => ?_)
    grw [← valuesAt_map_substitutionMatrix, map_substitutionMatrix_sections_le,
      valuesAt_sections_le]
  exact (eq_of_le_of_val_le le (by simp only [MetricLatticeHom.val_map, le_rfl])).symm

variable (x e) in

theorem sectionDeficit_pullback_le :
    (pullback φ x).sectionDeficit e ≤ φ.degree * x.sectionDeficit e := by
  set y := pullback φ x
  set d := φ.degree
  have rank_le (i) : val (span (x.sections (i / d + 1))) ≤ val (span (y.sections (i + 1))) := by
    rw [← val_span_map_substitutionMatrix _ x φ]
    exact val_mono <| (span_mono (map_substitutionMatrix_sections_le ..)).trans <|
      y.monotone_span_sections (Nat.succ_le_succ (Nat.mul_div_le i d))
  calc y.sectionDeficit e ≤ y.sectionDeficit (d * e) :=
        y.monotone_sectionDeficit (Nat.le_mul_of_pos_left e φ.degree_pos)
    _ ≤ ∑ i ∈ .range (d * e), (val x - val (span (x.sections (i / d + 1)))) := by
        grw [sectionDeficit_eq_sum, ← rank_le, MetricLatticeHom.val_map]
    _ = d * x.sectionDeficit e := by rw [sectionDeficit_eq_sum, ← Finset.sum_range_mul_div]

theorem pullback_mem_finiteDegree (hx : x ∈ finiteDegree M) : pullback φ x ∈ finiteDegree M :=
  ⟨_, Set.forall_mem_range.2 fun e => (sectionDeficit_pullback_le ..).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hx e) φ.degree.cast_nonneg)⟩

end Subbundle

variable (M) in

abbrev BundleFiltration : Type 1 := RealFiltration (Subbundle M)

protected noncomputable def BundleFiltration.fibre (ξ : BundleFiltration M) (s : OnePoint K) :
    M.Filtration :=
  ξ.map (Subbundle.fibre s)

end ParabolicBundle
