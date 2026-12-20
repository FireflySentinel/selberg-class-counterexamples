module

public import New.Model.Gaussian.Model.Basic
public import New.Model.Gaussian.Model.ConditionalProjection
public import Lib.CatZero.Opposite
public import Lib.CatZero.FiniteSum
public import New.Foundations.Filtration.Split

@[expose] public section

open Discrete Discrete.PartitionProfile ValuedModule RealFiltration
open scoped NNReal

noncomputable section

variable {K : Type} [Field K]

namespace GaussianModel

variable (G : GaussianModel K) {ι : Type} [Fintype ι]

instance : MulAction Symmetry (G.M.Sub ι) where
  smul g := (G.action g).app
  one_smul A := show (G.action 1).app A = A by simp
  mul_smul g h A := congr(($(map_mul G.action g h)).app A)

instance : MulAction Symmetry G.M.Filtration where
  smul g x := x.map (G.action g).subspaceHom
  one_smul x := ext fun a => one_smul Symmetry (x.step a)
  mul_smul g h x := ext fun a => mul_smul g h (x.step a)

instance : IsIsometricSMul Symmetry G.M.Filtration :=
  ⟨fun g => (isConeEmbedding_map _ (G.action g).app_inf).isometry⟩

instance : SMulCommClass Symmetry ℝ≥0 G.M.Filtration := ⟨fun _ => RealFiltration.map_smul _⟩

variable {G} in

theorem smul_filtration (g : LocalPerm) (x : PartitionProfile) :
    g • G.filtration x = G.filtration (g • x) :=
  (G.filtration_smul _ x).symm

theorem filtration_zero : G.filtration 0 = 0 := by
  simpa only [zero_smul] using G.filtration_nnreal_smul 0 0

theorem steps_union_bot_top : G.steps ∪ {⊥, ⊤} = G.steps := by
  refine Set.union_eq_left.2 (Set.pair_subset ⟨(0, 1), ?_⟩ ⟨(0, 0), ?_⟩) <;>
    simp [filtration_zero, step_zero]

theorem smul_mem_steps (g : Symmetry) : ∀ U ∈ G.steps, g • U ∈ G.steps :=
  Set.forall_mem_range.2 fun ⟨x, b⟩ => ⟨(g • x, b), congrArg (·.step b) (G.filtration_smul g x)⟩

variable {G} in

theorem isDefinableFrom_smul {S : G.M.Sub ι} (g : LocalPerm)
    (hS : IsDefinableFrom G.steps S) : IsDefinableFrom G.steps (g • S) :=
  hS.app _ (G.smul_mem_steps _)

end GaussianModel
