module

public import New.Foundations.RankModule.Points

@[expose] public section

open Matrix

noncomputable section

namespace ValuedModule

variable {R : Type} [CommRing R] {M : ValuedModule R}
  {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

instance : Nonempty (M.Sub ι) := M.nonempty ι

namespace Sub

open Classical in

instance : Lattice (M.Sub ι) :=
  let _ := PartialOrder.lift _ (points_injective (M := M) (ι := ι))
  let _ : Max (M.Sub ι) := ⟨(mapSup · 1 ·)⟩
  let _ : Min (M.Sub ι) := ⟨(infComap · 1 ·)⟩
  points_injective.lattice _ .rfl .rfl
    (fun _ _ => Submodule.ext fun _ => mem_mapSup.trans (by simpa using! Submodule.mem_sup.symm))
    fun _ _ => Submodule.ext fun _ => mem_infComap.trans <| by
      rw [onTuples_one]
      rfl

variable {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, M.Sub (μ j))

open Classical in

def pi : M.Sub ι := (M.exists_pi e A).choose

def directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  pi (Equiv.sumEquivSigmaBool ι κ).symm (Bool.rec A B)

def box (U : ι → M.Sub Unit) : M.Sub ι := pi (.sigmaPUnit ι) U

abbrev pow (U : M.Sub Unit) (ι : Type) [Fintype ι] : M.Sub ι := box fun _ => U

def toSubmodule (U : M.Sub Unit) : Submodule R M.Carrier :=
  (points U).comap (LinearMap.pi fun _ => LinearMap.id)

end Sub

open Classical in

instance : MetricLattice (M.Sub ι) where
  __ := M.pseudoMetricSpace
  val := M.val
  val_sup_add_val_inf A B := M.modular A 1 B
  dist_eq A B := by linarith! [M.dist_def A B, M.modular A 1 B]
  eq_of_dist_eq_zero {A B} zero := by
    obtain ⟨le, le'⟩ := M.mem_mapSup_self A 1 B
    refine (M.eq_of_val_le le ?_).trans (M.eq_of_val_le le' ?_).symm
    all_goals linarith! [M.dist_def A B, M.val_mono le, M.val_mono le']

open MetricLattice in

theorem val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := M.modular A t B

structure _root_.RankModule (R : Type) [CommRing R] extends ValuedModule R where
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι

attribute [instance] RankModule.boundedOrder RankModule.completeSpace

instance : CoeOut (RankModule R) (ValuedModule R) := ⟨RankModule.toValuedModule⟩

instance (M : RankModule R) : CompleteMetricLattice (M.Sub ι) where
  val_bot := M.valuation_bot ι

namespace Sub

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

def map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := A.mapSup t ⊥

def infKer (A : M.Sub ι) (t : Matrix κ ι R) : M.Sub ι := A.infComap t ⊥

def comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := infComap ⊤ t B

end Sub

end ValuedModule
