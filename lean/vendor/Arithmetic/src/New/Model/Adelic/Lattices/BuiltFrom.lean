module

public import Lib.NumberField.House.RowNorm
public import New.Model.Adelic.Lattices.Defs

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice Discrete
open Tensor (mass mass_nonneg)
open scoped House

noncomputable section

variable {K : Type} [Field K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

structure GaussianModel.Definable (G : GaussianModel K) where
  {ι : Type}
  [fintype : Fintype ι]
  sub : G.M.Sub ι
  mem : IsDefinableFrom G.steps sub

namespace GaussianModel.Definable

attribute [instance] fintype

variable {G : GaussianModel K} (A B : G.Definable) (g : LocalPerm)

abbrev zero : G.Definable := ⟨(⊥ : G.M.Sub Empty), .bot⟩

abbrev directSum : G.Definable := ⟨_, A.mem.directSum B.mem⟩

abbrev infKer (p : Matrix κ A.ι (𝓞 K)) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap K)⟩

abbrev box (U : κ → G.steps) : G.Definable := ⟨.box (U ·), .box fun i => .of_mem (U i).2⟩

theorem mk_congr {S T : G.M.Sub ι} {hS hT} (eq : S = T) : mk S hS = mk T hT := by simp only [eq]

instance : MulAction LocalPerm G.Definable where
  smul g A := ⟨_, G.isDefinableFrom_smul g A.mem⟩
  one_smul A := mk_congr (one_smul _ A.sub)
  mul_smul g h A := mk_congr (mul_smul g h A.sub)

theorem smul_directSum : g • A.directSum B = (g • A).directSum (g • B) :=
  mk_congr ((G.action _).isLax.map_directSum ..)

theorem smul_infKer (p : Matrix κ A.ι (𝓞 K)) : g • A.infKer p = (g • A).infKer p :=
  mk_congr ((G.action _).app_infKer ..)

theorem smul_box (U : κ → G.steps) :
    g • box U = box fun i => ⟨_, G.smul_mem_steps (.ofLocalPerm g) _ (U i).2⟩ :=
  mk_congr ((G.action _).isLax.map_box _)

end GaussianModel.Definable

variable [NumberField K]

namespace GlobalLattices

variable {G : GaussianModel K} {L : GlobalLattices G} {A B : G.Definable} {x : ℝ}

variable (L) in

inductive Builds : G.Definable → G.Definable → ℝ → Prop

  | box {μ : Type} [Fintype μ] {B} (U : μ → G.steps) :
    Builds B (B.directSum (.box U)) (Fintype.card μ * Real.log 2)
  | infKer {ρ : Type} [Fintype ρ] {B} (p : Matrix ρ B.ι (𝓞 K)) (s n) :
    Builds B (B.infKer p) (p.hadamardSize - L.index s n p B.sub)
  | map {B C : G.Definable} (f : C.ι → B.ι) :
    C.sub = B.sub.map (selectionMatrix K f) → Builds B C 0
  | trans {A B C x y} : Builds A B x → Builds B C y → Builds A C (y + x)

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix selectionMatrix_map onTuples_mul Sum.elim_eq_iff

open GaussianModel.Definable

theorem _root_.Matrix.hadamardSize_mul_selectionMatrix_le (p : Matrix ρ ι (𝓞 K)) (f : ι → κ) :
    (p * selectionMatrix (𝓞 K) f).hadamardSize ≤ p.hadamardSize := by
  have rows_le (i) : mass (selectionMatrix (𝓞 K) f i) ≤ 1 := by
    simp [mass, selectionMatrix, apply_ite, card_le_one]
  refine sum_le_sum fun j _ => Real.log_le_log (by grind [mass_nonneg]) ?_
  simpa [mass] using p.mass_mul_le rows_le j

omit [NumberField K] in

theorem infKer_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (E) :
    (B.directSum E).infKer (p.fromCols 0) = (B.infKer p).directSum E :=
  mk_congr (by simp [fromCols_map, onTuples_fromCols, and_right_comm])

theorem price_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (s n) (E : G.Definable) :
    (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize -
      L.index s n (p.fromCols 0) (B.directSum E).sub = p.hadamardSize - L.index s n p B.sub := by
  have size : (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize = p.hadamardSize := by
    simp [hadamardSize]
  have image {R} [CommRing R] {M : ValuedModule R} (X : M.Sub B.ι) (Y : M.Sub E.ι)
      (t : Matrix ρ B.ι R) (D) : (X.directSum Y).mapSup (t.fromCols 0) D = X.mapSup t D := by
    simpa [Sub.mem_mapSup, onTuples_fromCols, and_right_comm]
      using fun _ _ _ _ _ _ => ⟨0, zero_mem _⟩
  have at_prime (𝔭) : (L 𝔭).truncatedIndex (p.fromCols 0) (B.sub.directSum E.sub) n =
      (L 𝔭).truncatedIndex p B.sub n := by
    simp [IntegralStructure.truncatedIndex, ((L 𝔭).isLax_lattice n).map_directSum, Sub.map,
      fromCols_map, image]
  simp only [size, index, at_prime]

omit [NumberField K] in

theorem directSum_eq_map {C : G.Definable} {f : C.ι → B.ι}
    (eq : C.sub = B.sub.map (selectionMatrix K f)) (E : G.Definable) :
    (C.directSum E).sub = (B.directSum E).sub.map (selectionMatrix K (Sum.map f id)) := by
  simp [eq, Sum.elim_comp_map, and_right_comm (b := _ ∈ E.sub)]

omit [NumberField K] in

theorem zero_directSum_eq_map (B : G.Definable) :
    (zero.directSum B).sub = B.sub.map (selectionMatrix K (Sum.elim Empty.elim id)) := by
  simp [Sum.comp_elim, eq_iff_true_of_subsingleton]

namespace Builds

theorem swap {D E} : L.Builds ((B.directSum D).directSum E) ((B.directSum E).directSum D) 0 :=
  map (Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr))
    (by simp [Sum.comp_elim, Sum.elim_comp_map, ← Function.comp_assoc, and_right_comm])

theorem directSum (h : L.Builds A B x) (E) : L.Builds (A.directSum E) (B.directSum E) x := by
  induction h with
  | box U => simpa using (box U).trans swap
  | infKer p s n =>
    rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n E]
    exact infKer ..
  | map f eq => exact map _ (directSum_eq_map eq E)
  | trans _ _ first second => exact first.trans second

theorem smul (h : L.Builds A B x) (g : LocalPerm) : L.Builds (g • A) (g • B) x := by
  induction h with
  | box U =>
    rw [smul_directSum, smul_box]
    exact box _
  | @infKer _ _ B p s n =>
    rw [smul_infKer, ← L.index_app (.ofLocalPerm g)]
    exact infKer (B := g • B) p s n
  | @map B C f eq =>
    exact map (B := g • B) (C := g • C) f ((congrArg (g • ·) eq).trans (Hom.app_map ..))
  | trans _ _ first second => exact first.trans second

end Builds

end GlobalLattices
