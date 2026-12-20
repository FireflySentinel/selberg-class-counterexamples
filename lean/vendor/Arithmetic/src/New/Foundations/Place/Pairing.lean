module

public import New.Foundations.Filtration.FiltrationPairing
public import New.Foundations.Place.Reduction

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace

namespace PlaceModule.IntegralStructure

variable {O K R ι κ : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))

section Level

noncomputable def reesFiltration (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  P.adicFiltration O ι n ∔ x.map (L.reduction n).subspaceHom

theorem reesFiltration_shift (c : ℝ) (n : ℕ) [NeZero n] :
    L.reesFiltration (x.shift c) n = (L.reesFiltration x n).shift c := by
  rw [reesFiltration, map_shift, coneAdd_shift, reesFiltration]

variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)

local notation "gr" => RealFiltration.map (graded O ι ℓ n)
local notation "red" => RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))
local notation "Ξ" => adicFiltration O ι P n
local notation "directSum" u => rescale n (Filtration.pi (J := Fin n) (Equiv.refl _) u)

theorem map_graded : gr (y.map (L.reduction n).subspaceHom) = directSum fun _ => red y :=
  RealFiltration.ext fun _ => congrArg (Sub.pi _) <| funext fun j =>
    Subtype.ext ((L.isRay _).layer_eq j.2)

theorem inner_reesFiltration_sub_le : letI y' := y.map (L.reduction n).subspaceHom
    ⟪y', L.reesFiltration x n⟫ - ⟪y', Ξ⟫ ≤ ⟪red y, red x⟫ := by
  let f := (L.reduction n).subspaceHom (ι := ι)
  have contracts := isNormPreservingContraction_map (graded O ι ℓ n)
  have graded_inner (v w) := calc ⟪gr (map f v), gr Ξ ∔ gr (map f w)⟫
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪red v, const (j - n) ∔ red w⟫ := by
        rw [L.map_graded v n above, L.map_graded w n above, map_graded_adicFiltration,
          ← rescale_coneAdd, ← Filtration.pi_coneAdd, inner_rescale, Filtration.inner_pi]
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, (⟪red v, red w⟫ + (j - n) * v.mean) := by
        simp only [coneAdd_comm (const _), coneAdd_const, inner_shift, mean_map]
    _ = ⟪red v, red w⟫ + ⟪v.map f, Ξ⟫ := by
        simp [f, inner_map_adicFiltration, meanAdicJump, Finset.sum_add_distrib, ← Finset.sum_mul,
          mul_add, mul_assoc]
  have preserved : ⟪gr Ξ, gr (x.map f)⟫ ≤ ⟪Ξ, x.map f⟫ := by
    simpa [RealFiltration.map_zero, coneAdd_zero, inner_comm] using (graded_inner x 0).le
  refine sub_le_iff_le_add.2 <| calc ⟪y.map f, Ξ ∔ x.map f⟫
    _ ≤ ⟪gr (y.map f), gr (Ξ ∔ x.map f)⟫ := contracts.inner_le_inner_map ..
    _ = ⟪red y, red x⟫ + ⟪y.map f, Ξ⟫ := by
        rw [contracts.map_coneAdd_of_inner_le preserved, graded_inner]

end Level

noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reduction · |>.subspaceHom) (P.adicFiltration O ι ·)

variable {x}

theorem pairing_le_inner_reduction {k : Type} [CommRing k] {σ : O →+* k} {ℓ : k →+* _}
    (above : ℓ.comp σ = _)
    (y x : RealFiltration (M.Sub ι)) : letI r := (L.reductionAlong 1 above).subspaceHom
    L.pairing.pair y x ≤ ⟪y.map r, x.map r⟫ :=
  le_of_tendsto' (tendsto_ofTower ..) fun _ => L.inner_reesFiltration_sub_le y x _ above

noncomputable def reesHom (S : M.Sub ι) (x z : M.Filtration) : Submodule O (Matrix κ ι O) :=
  ⨅ (n : ℕ+) (a : ℝ), ((L.reduction n).app S ⊓ (L.reesFiltration (x.pow ι) n).step a).hom
    ((L.reesFiltration (z.pow κ) n).step a)

section ReesHom

variable {t : Matrix κ ι O} {S : M.Sub ι} {x z : M.Filtration}

theorem mem_reesHom : t ∈ L.reesHom S x z ↔ ∀ (n : ℕ+) a, ∀ v ∈ (L.reduction n).app S,
    v ∈ (L.reesFiltration (x.pow ι) n).step a →
      t.onTuples v ∈ (L.reesFiltration (z.pow κ) n).step a := by
  simp [reesHom, Sub.mem_hom]

theorem mem_reesHom_self : t ∈ L.reesHom S x x := L.mem_reesHom.2 fun n a v _ => by
  have power (ι) [Fintype ι] : L.reesFiltration (x.pow ι) n =
      Filtration.pow (L.reesFiltration x n) ι := by
    rw [reesFiltration, adicFiltration_eq_pow, Reduction.map_pow, ← Filtration.pi_coneAdd]
    rfl
  rw [power, power]
  exact Sub.mem_hom.1 (Sub.mem_pow_hom_pow ..) v

theorem smul_mem_reesHom (maps : t ∈ L.reesHom S x z) {a : O} {e : ℕ}
    (mem : algebraMap O R a ∈ (P.ballInterval e).annihilator) :
    a • t ∈ L.reesHom S x (z.shift (-e)) := L.mem_reesHom.2 fun n c v hv depth => by
  classical
  let Ξ := P.adicFiltration O κ n
  let w := (z.pow κ).map (L.reduction n).subspaceHom
  have raises (b : ℝ) : (Ξ.step b).map (a • 1) ≤ (Ξ.shift (-e)).step b := by
    simpa [step_shift] using map_step_adicFiltration_le n mem b
  have keeps (b : ℝ) : (w.step b).map (a • 1) ≤ w.step b :=
    Sub.map_le_iff_mem_hom.2 (Submodule.smul_mem _ a ((P.adicQuotient O n).one_mem _))
  have scalar : ((Ξ ∔ w).step c).map (a • 1) ≤ (Ξ.shift (-e) ∔ w).step c :=
    map_step_coneAdd_le (fun _ _ => (Sub.gc_map_comap _).l_sup) raises keeps c
  rw [Filtration.shift_pow, reesFiltration_shift, reesFiltration, ← shift_coneAdd]
  exact scalar (Sub.mem_map.2 ⟨_, L.mem_reesHom.1 maps n c v hv depth, by simp⟩)

end ReesHom

section Index

local notation "I[" p ", " A ", " n "]" => Sub.map p (Reduction.app (reduction L n) A)
local notation "w[" X ", " n "]" => ⟪RealFiltration.indicator X, adicFiltration O _ P n⟫

section Image

variable {p : Matrix κ ι O} {A : M.Sub ι} (bounded : L.HasFiniteIndex p A)
include bounded

local notation "S" => Sub.map (Matrix.mapAlgebraMap K p) A

theorem tendsto_index : Tendsto (fun n : ℕ+ => w[I[p, A, n], n] - meanAdicJump n * dim S)
    (hyperfilter ℕ+) (𝓝 (L.index p A)) := by
  let i (k) := L.truncatedIndex p A (k + 1)
  have limit : Tendsto i atTop (𝓝 (L.index p A)) :=
    (tendsto_atTop_ciSup (L.truncatedIndex_mono p A) bounded).comp (tendsto_add_atTop_nat 1)
  refine (limit.cesaro.comp PNat.tendsto_hyperfilter_atTop).congr fun n => ?_
  rw [inner_indicator_map_reduction, add_sub_cancel_left, Function.comp, ← Finset.sum_range_reflect]
  exact congrArg _ (Finset.sum_congr rfl fun k mem => congrArg (L.truncatedIndex p A) (by grind))

theorem mul_dist_le_index (n : ℕ+) : n * dist ((L.reduction n).app S) I[p, A, n] ≤ L.index p A :=
  (L.mul_dist_map_eq_truncatedIndex (σ := .id O) n rfl p A).trans_le (le_ciSup bounded _)

theorem tendsto_pair_indicator_add_index (x) :
    Tendsto
      (fun n : ℕ+ => ⟪indicator I[p, A, n], L.reesFiltration x n⟫ - meanAdicJump n * dim S)
      (hyperfilter ℕ+) (𝓝 (L.pairing.pair (indicator S) x + L.index p A)) := by
  refine .congr (fun n => sub_add_sub_cancel _ w[I[p, A, n], n] _) ?_
  exact (tendsto_ofTower_indicator x _ (L.mul_dist_le_index bounded)).add
    (L.tendsto_index bounded)

end Image

theorem pair_indicator_add_index_le {μ ν : Type} [Fintype μ] [Fintype ν] {p : Matrix ι μ O} {A}
    {q : Matrix κ ν O} {B} {t : Matrix κ ι O} {x z : M.Filtration} :
    let j {ι μ : Type} [Fintype ι] [Fintype μ] (p : Matrix ι μ O) (A : M.Sub μ)
        (x : M.Filtration) :=
      L.pairing.pair (indicator (A.map (p.mapAlgebraMap K))) (x.pow ι) + L.index p A
    let r := (t * p).fromCols q
    let D := A.directSum B
    let Z := D.infKer (r.mapAlgebraMap K)
    t ∈ L.reesHom (A.map (p.mapAlgebraMap K)) x z → L.HasFiniteIndex p A → L.HasFiniteIndex q B →
      L.HasFiniteIndex (p.fromCols 0) Z → L.HasFiniteIndex r D →
    j p A x + j q B z ≤ j (p.fromCols 0) Z x + j r D z := by
  intro j r D Z maps hA hB hZ hD
  set u := p.fromCols (0 : Matrix ι ν O) with u_eq
  let N (n : ℕ+) := ((L.reduction n).app D).infKer r
  let C (n : ℕ+) := (N n).map u
  let E (n : ℕ+) := L.reesFiltration (x.pow ι) n
  let F (n : ℕ+) := L.reesFiltration (z.pow κ) n
  have supermodular (n : ℕ+) : ⟪indicator I[p, A, n], E n⟫ + ⟪indicator I[q, B, n], F n⟫ ≤
      ⟪indicator (C n), E n⟫ + ⟪indicator I[r, D, n], F n⟫ := by
    have sum : (L.reduction n).app D = ((L.reduction n).app A).directSum ((L.reduction n).app B) :=
      (L.reduction n).isLax.map_directSum A B
    have meet : C n = I[p, A, n].infComap t I[q, B, n] := by
      simp only [C, N, sum, r, u_eq, Sub.map_infKer_directSum]
    have join : I[r, D, n] = I[p, A, n].mapSup t I[q, B, n] := by
      simp only [sum, r, Sub.map_directSum_mul_fromCols]
    have inside : I[p, A, n] ≤ (L.reduction n).app (A.map (p.mapAlgebraMap K)) :=
      (L.reduction n).map_app_le p A
    simp only [reesHom, Submodule.mem_iInf] at maps
    have steps (a) : t ∈ (I[p, A, n] ⊓ (E n).step a).hom ((F n).step a) :=
      Sub.hom_mono (inf_le_inf_right _ inside) le_rfl (maps n a)
    rw [meet, join]
    exact inner_indicator_supermodular steps _
  have antitone (n : ℕ+) : w[C n, n] ≤ w[I[u, Z, n], n] :=
    antitone_inner_indicator_adicFiltration (Sub.map_mono u ((L.reduction n).app_infKer_le r D))
  have excess (n : ℕ+) := calc n * dist I[u, Z, n] (C n)
    _ ≤ n * dist ((L.reduction n).app Z) (N n) := by grw [RankModule.dist_map_le]
    _ = n * dist ((L.reduction n).app (D.map (r.mapAlgebraMap K))) I[r, D, n] :=
        congrArg _ <| by
          simpa only [Reduction.app_bot] using! (L.reduction n).dist_app_infComap D r ⊥
    _ ≤ L.index r D := L.mul_dist_le_index hD n
  let U := Z.map (u.mapAlgebraMap K)
  have near (n : ℕ+) : n * dist ((L.reduction n).app U) (C n) ≤ L.index u Z + L.index r D := by
    grw [dist_triangle _ I[u, Z, n], mul_add, L.mul_dist_le_index hZ n, excess n]
  have cut : Tendsto (fun n => ⟪indicator (C n), E n⟫ - w[C n, n]) (hyperfilter ℕ+)
      (𝓝 (L.pairing.pair (indicator U) (x.pow ι))) := tendsto_ofTower_indicator _ _ near
  let S := A.map (p.mapAlgebraMap K)
  let T := B.map (q.mapAlgebraMap K)
  let V := D.map (r.mapAlgebraMap K)
  have meet : U = S.infComap (t.mapAlgebraMap K) T := by
    simp [S, T, U, Z, D, r, u_eq, Matrix.fromCols_map, Sub.map_infKer_directSum]
  have join : V = S.mapSup (t.mapAlgebraMap K) T := by
    simp [S, T, V, D, r, Matrix.fromCols_map, Sub.map_directSum_mul_fromCols]
  have rank : dim V + dim U = dim S + dim T := by rw [meet, join, val_mapSup_add_val_infComap]
  have left : Tendsto (fun n : ℕ+ => (⟪indicator I[p, A, n], E n⟫ - meanAdicJump n * dim S) +
      (⟪indicator I[q, B, n], F n⟫ - meanAdicJump n * dim T))
      (hyperfilter ℕ+) (𝓝 (j p A x + j q B z)) :=
    (L.tendsto_pair_indicator_add_index hA _).add (L.tendsto_pair_indicator_add_index hB _)
  have right : Tendsto (fun n : ℕ+ =>
      (⟪indicator (C n), E n⟫ - w[C n, n] + (w[I[u, Z, n], n] - meanAdicJump n * dim U)) +
      (⟪indicator I[r, D, n], F n⟫ - meanAdicJump n * dim V))
      (hyperfilter ℕ+) (𝓝 (j u Z x + j r D z)) :=
    (cut.add (L.tendsto_index hZ)).add (L.tendsto_pair_indicator_add_index hD _)
  refine le_of_tendsto_of_tendsto' left right fun n => ?_
  linear_combination supermodular n + antitone n + meanAdicJump n * rank

end Index

end PlaceModule.IntegralStructure
