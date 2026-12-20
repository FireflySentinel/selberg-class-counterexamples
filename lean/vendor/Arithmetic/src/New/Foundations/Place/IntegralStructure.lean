module

public import New.Foundations.RankModule.Filtration
public import New.Foundations.Place.GenericFibre

@[expose] public section

open ValuedModule RankModule MetricLattice Matrix

variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

namespace PlaceModule

variable (O) in

structure IntegralStructure (P : PlaceModule R) (M : RankModule K) extends
  M.Reduction (algebraMap O R) P.genericFibre

namespace IntegralStructure

variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)

def lattice (S : M.Sub ι) : ℕ → P.Sub ι := (L.app S).1

theorem isRay (S : M.Sub ι) : IsRay (L.lattice S) := (L.app S).2

theorem val_lattice (S : M.Sub ι) (n : ℕ) : val (L.lattice S n) = n * (dim S - Fintype.card ι) :=
  L.dim_app S ▸ val_ray (L.app S) n

theorem isLax_lattice (n : ℕ) : IsLax (algebraMap O R) (L.lattice · n) :=
  ⟨fun t _ _ maps => mem_hom_ray_iff.1 (L.isLax.mem_hom t maps) n⟩

variable {L} in

theorem lattice_app {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (S : M.Sub ι) (n : ℕ) :
    L.lattice (φ.app S) n = g.1.app (L.lattice S n) := congr(($(equivariant S)).1 n)

theorem lattice_bot (n : ℕ) : L.lattice (⊥ : M.Sub ι) n = P.ball n ι := congr(($L.app_bot).1 n)

section Index

variable (t : Matrix κ ι O) (S : M.Sub ι)

noncomputable def truncatedIndex (n : ℕ) : ℝ :=
  val (L.lattice (S.map (t.mapAlgebraMap K)) n) - val
    ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ))

noncomputable def index : ℝ := ⨆ n, L.truncatedIndex t S n

abbrev HasFiniteIndex : Prop := BddAbove (.range (L.truncatedIndex t S))

local notation:max "Y[" m "]" =>
  Sub.infComap (lattice L S m) (Matrix.mapAlgebraMap R t) (ball P (m : ℕ) κ)
local notation:max "Z[" m "]" => lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) m

theorem mapSup_lattice_le (n : ℕ) : (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) ≤
    L.lattice (S.map (t.mapAlgebraMap K)) n := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).mapSup_le S t ⊥

theorem lattice_infKer_le (n : ℕ) : Z[n] ≤ Y[n] := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).le_infComap S t ⊥

theorem truncatedIndex_nonneg (n : ℕ) : 0 ≤ L.truncatedIndex t S n :=
  sub_nonneg.2 (val_mono (L.mapSup_lattice_le t S n))

variable {n k : ℕ}

theorem conditions_lattice (n : ℕ) : (L.lattice S n).conditions (t.mapAlgebraMap R) (P.ball n κ) =
    n * dim (S.map (t.mapAlgebraMap K)) - L.truncatedIndex t S n := by
  rw [Sub.conditions, truncatedIndex, val_lattice, val_ball, Int.cast_natCast]
  ring

theorem conditions_map_sub_mem_Icc {D} (deep : P.ball n ρ ≤ D) (u : Matrix ρ κ O) :
    (L.lattice (S.map (t.mapAlgebraMap K)) n).conditions (u.mapAlgebraMap R) D -
      (L.lattice S n).conditions ((u * t).mapAlgebraMap R) D ∈
        Set.Icc 0 (L.truncatedIndex t S n) := by
  simp only [Matrix.map_mul, Sub.conditions, ← Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl deep _)]
  exact Sub.conditions_sub_mem_Icc (L.mapSup_lattice_le t S n)

theorem truncatedIndex_eq_val_infComap_sub (n : ℕ) :
    L.truncatedIndex t S n = val Y[n] - val Z[n] := by
  have count := L.conditions_lattice t S n
  rw [Sub.conditions_eq, val_lattice, ← dim_map_add_dim_infKer (t.mapAlgebraMap K) S] at count
  linear_combination count + L.val_lattice (S.infKer (t.mapAlgebraMap K)) n

theorem lattice_infKer_le_sup_ball (n k : ℕ) : Z[n] ≤ Y[n + k] ⊔ P.ball n ι := calc
  _ = Z[n + k] ⊔ P.ball n ι := ((L.isRay _).sup_ball le_self_add).symm
  _ ≤ Y[n + k] ⊔ P.ball n ι := sup_le_sup_right (L.lattice_infKer_le t S _) _

theorem truncatedIndex_add_sub : L.truncatedIndex t S (n + k) - L.truncatedIndex t S k =
    val (Y[n + k] ⊔ P.ball n ι) - val Z[n] := by
  rw [(L.isRay S).val_infComap_sup_ball _ isRay_ball rfl]
  simp only [truncatedIndex_eq_val_infComap_sub, val_lattice, Nat.cast_add]
  ring

theorem truncatedIndex_mono : Monotone (L.truncatedIndex t S) := fun k m le => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [← sub_nonneg, truncatedIndex_add_sub, sub_nonneg]
  exact val_mono (L.lattice_infKer_le_sup_ball t S n k)

theorem conditions_infKer_sub_mem_Icc {d : ρ → ℕ} (le : ∀ j, d j ≤ n) (u : Matrix ρ ι O) :
    (n + k : ℕ) * dim (S.map (t.mapAlgebraMap K)) +
        Z[n].conditions (u.mapAlgebraMap R) (.box fun j => P.ball (d j) Unit) -
      (L.lattice S (n + k)).conditions ((t.fromRows u).mapAlgebraMap R)
        (.box fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) ∈
        Set.Icc (L.truncatedIndex t S k) (L.truncatedIndex t S (n + k)) := by
  set D : P.Sub ρ := .box fun j => P.ball (d j) Unit
  have split : .box (fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) =
      (P.ball (n + k : ℕ) κ).directSum D := by
    rw [ball_eq_box (ι := κ)]
    exact Sub.box_sum _
  set i := L.truncatedIndex t S
  let c (X : P.Sub ι) := X.conditions (u.mapAlgebraMap R) D
  have same : c (Y[n + k] ⊔ P.ball n ι) = c Y[n + k] := by
    simp only [c, Sub.conditions, sup_ball_mapSup _ _ (ball_le_box le), D]
  have near : c Y[n + k] - c Z[n] ∈ Set.Icc 0 (i (n + k) - i k) := by
    rw [← same, truncatedIndex_add_sub]
    exact Sub.conditions_sub_mem_Icc (L.lattice_infKer_le_sup_ball t S n k)
  convert_to i (n + k) - (c Y[n + k] - c Z[n]) ∈ _
  · simp only [split, fromRows_map, Sub.conditions_fromRows, conditions_lattice, c, i]
    ring
  exact ⟨le_sub_comm.1 near.2, sub_le_self _ near.1⟩

theorem truncatedIndex_map_le (u : Matrix ρ κ O) :
    L.truncatedIndex u (S.map (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (u * t) S n := by
  simp only [truncatedIndex, Sub.map_map, Matrix.map_mul,
    ← Sub.mapSup_mapSup (mem_hom_of_le_ball (φ := n) le_rfl le_rfl _)]
  exact sub_le_sub_left (val_mono (Sub.mapSup_mono (L.mapSup_lattice_le t S n) le_rfl)) _

theorem truncatedIndex_infKer_le (u : Matrix ρ ι O) :
    L.truncatedIndex u (S.infKer (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (t.fromRows u) S n := by
  have split : P.ball n (κ ⊕ ρ) = (P.ball n κ).directSum (P.ball n ρ) := Sub.box_sum _
  simp only [truncatedIndex_eq_val_infComap_sub, fromRows_map, split, Sub.infKer_fromRows,
    Sub.infComap_fromRows]
  exact sub_le_sub_right (val_mono (Sub.infComap_mono (L.lattice_infKer_le t S n) le_rfl)) _

end Index

end IntegralStructure

end PlaceModule
