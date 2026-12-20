module

public import New.Lift.Adelic.GoodReduction
public import New.Lift.FiltrationCone.Defs

@[expose] public section

open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit Filter Topology
  ParabolicBundle
open scoped NNReal

noncomputable section

open IsDedekindDomain HeightOneSpectrum

variable {F : Type} [Field F] [NumberField F]

namespace FiltrationCone

variable (F) in

abbrev Stage : Type := ℕ × PadicIntPoint F

variable (F) in

def stageUltrafilter : Ultrafilter (Stage F) :=
  (hyperfilter ℕ).bind fun k => (Ultrafilter.of (atTop.comap (·.p))).map (k, ·)

theorem eventually_stageUltrafilter {P : ℕ → HeightOneSpectrum (𝓞 F) → Prop}
    (h : ∀ k, ∀ᶠ 𝔭 in cofinite, P k 𝔭) : ∀ᶠ q : Stage F in stageUltrafilter F, P q.1 q.2.ideal :=
  have large : Tendsto (PadicIntPoint.ideal (F := F)) (atTop.comap (·.p)) cofinite :=
    .mono_right (tendsto_comap_iff.2 tendsto_comap) comap_p_atTop_le
  eventually_curry_iff.2 (.of_forall fun k => Ultrafilter.of_le _ (large (h k)))

theorem eventually_le_prime (u : ℕ → ℝ) : ∀ᶠ q : Stage F in stageUltrafilter F, u q.1 ≤ q.2.p :=
  eventually_curry_iff.2 <| .of_forall fun k => Ultrafilter.of_le _
    ((tendsto_natCast_atTop_atTop.comp tendsto_comap).eventually_ge_atTop (u k))

theorem eventually_isUnit {a : 𝓞 F} (ha : a ≠ 0) :
    ∀ᶠ q : Stage F in stageUltrafilter F, IsUnit (q.2.toPadicInt a) := by
  simpa only [PadicIntPoint.isUnit_toPadicInt_iff] using
    eventually_stageUltrafilter fun _ => eventually_notMem ha

theorem tendsto_fst_stageUltrafilter :
    Tendsto Prod.fst (stageUltrafilter F).toFilter (hyperfilter ℕ).toFilter :=
  tendsto_fst.mono_left curry_le_prod

theorem tendsto_factorial_stageUltrafilter :
    Tendsto (fun q : Stage F => (q.1.factorial : ℝ)) (stageUltrafilter F) atTop :=
  tendsto_factorial_hyperfilter.comp tendsto_fst_stageUltrafilter

open AdelicModel RealFiltration

variable {A : FiltrationCone F} {ι : Type} [Fintype ι]

variable (A)

abbrev FiltrationsModP : Type 1 := ∀ q : Stage F, (A.fibre q.2.ideal).M.Filtration

abbrev residues (x : ℕ → A.M.Filtration) : A.FiltrationsModP :=
  fun q => (x q.1).map (A.reductionAt q.2.ideal).subspaceHom

abbrev LimitFiltrationModP :=
  Ultralimit (stageUltrafilter F) fun q => (A.fibre q.2.ideal).M.Filtration

def reduce (ξ : A) : A.LimitFiltrationModP :=
  ofFamily _ (A.residues ξ.out)

variable {A} {x : ℕ → A.M.Filtration} {ξ : A}

theorem represents_reduce (hx : Represents x ξ) : Represents (A.residues x) (A.reduce ξ) := by
  have chosen : Represents (A.residues ξ.out) (A.reduce ξ) := by
    refine ⟨?_, rfl⟩
    simpa only [RealFiltration.norm_map] using!
      tendsto_fst_stageUltrafilter.isBoundedUnder_comp ξ.represents_out.bounded
  have near : Tendsto (fun k => dist (ξ.out k) (x k)) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ξ.represents_out.tendsto_dist hx
  exact chosen.congr_dist (.of_forall fun _ => dist_map_le ..)
    (near.comp tendsto_fst_stageUltrafilter)

theorem reduce_symmetry_smul (g : PartitionProfile.Symmetry) (ξ) :
    A.reduce (g • ξ) = g • A.reduce ξ :=
  (represents_reduce (ξ.represents_out.group_smul g)).unique
    ((represents_reduce ξ.represents_out).group_smul g) fun _ => A.map_symmetry_smul ..

theorem reduce_smul (g : LocalPerm) (ξ : A) : A.reduce (g • ξ) = g • A.reduce ξ :=
  reduce_symmetry_smul (.ofLocalPerm g) ξ

section Pencil

variable {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F}
  (hν : ∀ i, ν i = (node i).map (algebraMap (𝓞 F) F))
include hν

theorem exists_reduced_markedPoints :
    ∃ ν' : ∀ q : Stage F, ι ↪ OnePoint 𝔽̄_[q.2.p],
    ∀ᶠ q in stageUltrafilter F, ∀ i, ν' q i = (node i).map q.2.toResidue := by
  have anyPoints (K : Type) [Infinite K] : Nonempty (ι ↪ K) :=
    (nonempty_embedding_nat ι).map (·.trans (Infinite.natEmbedding K))
  have apart (x y : OnePoint (𝓞 F)) : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite,
      x.map 𝔭.toResidue = y.map 𝔭.toResidue → x = y := by
    cases x <;> cases y <;> simp [eventually_eq_of_toResidue_eq, -eventually_cofinite]
  refine (Filter.skolem (P := fun (q : Stage F) (ν' : ι ↪ _) =>
    ∀ i, ν' i = (node i).map q.2.toResidue)).1 ?_
  filter_upwards [eventually_stageUltrafilter fun _ =>
    eventually_all.2 fun i => eventually_all.2 fun j => apart (node i) (node j)] with q apart
  have distinct : Function.Injective fun i => (node i).map q.2.toResidue :=
    fun i j eq => ν.injective (by rw [hν, hν, apart i j eq])
  exact ⟨⟨_, distinct⟩, fun _ => rfl⟩

variable {ν' : ∀ q : Stage F, ι ↪ OnePoint 𝔽̄_[q.2.p]}
  (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ν' q i = (node i).map q.2.toResidue)
  {s : OnePoint F} {b : OnePoint (𝓞 F)} (hs : s = b.map (algebraMap _ F)) (off : s ∉ Set.range ν)
  (ξ : ι → A)
include nodes hs off

theorem exists_dist_reduce_fibre_hnFiltration_le {z : ι → A.FiltrationsModP}
    {η : ι → A.LimitFiltrationModP} (hz : ∀ i, Represents (z i) (η i)) :
    ∃ τ, Represents (fun q => hnFibreInUnit q.1.factorial (ν' q) (z · q) (b.map q.2.toResidue)) τ ∧
      dist (A.reduce ((hnFiltration ν ξ).fibre s)) τ ≤ ∑ i, dist (A.reduce (ξ i)) (η i) := by
  choose y R model using fun i => WeightCone.exists_isIntegralApproximation (ξ i)
  let u (k) := (harderNarasimhanFiltration ν (y · k)).fibre s
  have good : ∀ᶠ q in stageUltrafilter F, dist (A.residues u q)
      ((hnFiltration (ν' q) (fun i => A.residues (y i) q)).fibre (b.map q.2.toResidue)) ≤ 1 := by
    filter_upwards [nodes, eventually_stageUltrafilter fun k =>
      eventually_dist_fibre_harderNarasimhanFiltration_le (model · |>.hasIntegerJumps k) hν hs off]
      with q nodes reduces using reduces nodes
  let x (i) := A.residues fun k => (k.factorial : ℝ≥0)⁻¹ • y i k
  have weights (i) : Represents (x i) (A.reduce (ξ i)) := represents_reduce (model i).represents
  have scaled : Represents (A.residues fun k => (k.factorial : ℝ≥0)⁻¹ • u k)
      (A.reduce ((hnFiltration ν ξ).fibre s)) :=
    represents_reduce (isIntegralApproximation_fibre_hnFiltration ν _ model).represents
  let t (x : ι → A.FiltrationsModP) (q : Stage F) :=
    hnFibreInUnit q.1.factorial (ν' q) (x · q) (b.map q.2.toResidue)
  have fibres : Represents (t x) (A.reduce ((hnFiltration ν ξ).fibre s)) :=
    scaled.inv_smul_of_dist_smul_le tendsto_factorial_stageUltrafilter
      (by simpa [x, residues, RealFiltration.map_smul, NeZero.ne] using good)
  have lipschitz (q) : dist (t x q) (t z q) ≤ ∑ i, dist (x i q) (z i q) := dist_hnFibreInUnit_le ..
  have error : Tendsto (fun q => ∑ i, dist (x i q) (z i q)) (stageUltrafilter F)
      (𝓝 (∑ i, dist (A.reduce (ξ i)) (η i))) :=
    tendsto_finsetSum _ fun i _ => (weights i).tendsto_dist (hz i)
  exact ⟨_, fibres.dist_ofFamily_le (.of_forall lipschitz) error⟩

end Pencil

open OnePoint nonZeroDivisors in

theorem exists_smul_eq_map_integer [DecidableEq F] {κ : Type} [Finite κ] (x : κ → OnePoint F) :
    ∃ (γ : GL (Fin 2) F) (a : κ → OnePoint (𝓞 F)),
      ∀ i, γ • x i = (a i).map (algebraMap _ F) := by
  obtain ⟨N, multiples⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰ (x · |>.elim 0 id)
  choose a ha using multiples
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![N.1, 0; 0, 1] (by simp)
  refine ⟨γ, fun i => (x i).map fun _ => a i, fun i => ?_⟩
  cases eq : x i <;> simp [γ, smul_infty_eq_ite, smul_some_eq_ite, eq, ha, Algebra.smul_def]

theorem exists_represents_fibre_hnFiltration {ν : ι ↪ OnePoint F} {s} (off : s ∉ Set.range ν) :
    ∃ (ν' : ∀ q : Stage F, ι ↪ OnePoint 𝔽̄_[q.2.p]) (s' : ∀ _, OnePoint _),
      ∀ {ξ : ι → _} {z : ι → A.FiltrationsModP}, (∀ i, Represents (z i) (A.reduce (ξ i))) →
        Represents (fun q => hnFibreInUnit q.1.factorial (ν' q) (z · q) (s' q))
          (A.reduce ((hnFiltration ν ξ).fibre s)) := by
  classical
  obtain ⟨γ, a, eq⟩ := exists_smul_eq_map_integer (ν.optionElim s off)
  let μ := ν.trans (MulAction.toPerm γ).toEmbedding
  have integral (i) : μ i = (a i).map (algebraMap _ F) := eq i
  have moved : γ • s = (a none).map (algebraMap _ F) := eq none
  have off' : γ • s ∉ Set.range μ := by simpa [μ] using off
  obtain ⟨ν', nodes⟩ := exists_reduced_markedPoints integral
  refine ⟨ν', ((a none).map ·.2.toResidue), fun {ξ _} hz => ?_⟩
  obtain ⟨τ, limit, near⟩ := exists_dist_reduce_fibre_hnFiltration_le integral nodes moved off' ξ hz
  obtain rfl : A.reduce ((hnFiltration ν ξ).fibre s) = τ := by
    simpa [fibre_hnFiltration_mobius μ ξ s γ fun _ => rfl] using near
  exact limit

variable (A) in

theorem isConeEmbedding_reduce : IsConeEmbedding A.reduce where
  map_inner ξ η := by
    have limit (ζ : A) : Represents (A.residues ζ.out) (A.reduce ζ) :=
      represents_reduce ζ.represents_out
    obtain ⟨_, _, fibres⟩ := exists_represents_fibre_hnFiltration (A := A) (s := (1 : F))
      (ν := ⟨![(0 : F), .infty], by simp⟩) (by simp)
    have sums : Represents (fun q => A.residues ξ.out q ∔ A.residues η.out q)
        (A.reduce (ξ ∔ η)) := by
      simpa [hnFibreInUnit, hnFiltration_fin_two, ← smul_coneAdd, NeZero.ne] using
        fibres (ξ := ![ξ, η]) fun _ => limit _
    have additive : A.reduce (ξ ∔ η) = A.reduce ξ ∔ A.reduce η :=
      sums.unique ((limit ξ).coneAdd (limit η)) fun _ => rfl
    have norm_eq (ξ) : ‖A.reduce ξ‖ = ‖ξ‖ := by
      refine tendsto_nhds_unique (limit ξ).tendsto_norm ?_
      simpa only [RealFiltration.norm_map] using! ξ.represents_out.tendsto_norm.comp
        tendsto_fst_stageUltrafilter
    have sum : ‖A.reduce ξ ∔ A.reduce η‖ ^ 2 = ‖ξ ∔ η‖ ^ 2 := by rw [← additive, norm_eq]
    simpa [norm_coneAdd_sq, norm_eq] using sum

end FiltrationCone
