module

public import New.Model.Gaussian.LogVolume.Convexity
public import New.Model.Gaussian.LogVolume.Basic
public import New.Foundations.Place.Basic

@[expose] public section

open ValuedModule Matrix PlaceModule MetricLattice Discrete PartitionProfile

noncomputable section

namespace Gaussian.ConvexLogVolume

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (f : ConvexLogVolume O)

local instance : SMulCommClass (Multiplicative ℝ) Symmetry Label := ⟨fun _ _ _ => rfl⟩

local instance : MulAction (Multiplicative ℝ × Symmetry) Label := .prodOfSMulCommClass ..

theorem apply_smul (g : Multiplicative ℝ × Symmetry) {ρ κ} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O} (onto : v.mulVec.Surjective) (p) :
    f.vol v ((g • ·) ∘ p) = f.vol v p + Fintype.card ρ * g.1.toAdd := by
  rw [← f.invariant g.2 onto p, ← f.raise onto]
  rfl

def labelAction :
    Multiplicative ℝ × Symmetry →* f.premodule.completion.Hom f.premodule.completion :=
  (f.exists_action _ f.apply_smul).choose

theorem labelAction_lattice (c : ℝ) (g p) :
    (f.labelAction (.ofAdd c, g)).app (f.lattice p) = f.lattice (c +ᵥ g • p) :=
  (f.exists_action _ f.apply_smul).choose_spec (.ofAdd c, g) p

def placeModule : PlaceModule O where
  toValuedModule := f.premodule.completion
  base := f.lattice (0, 0)
  twist := {
    toFun s := f.labelAction (.ofAdd (-s : ℝ), 1)
    map_zero_eq_one' := by simp [← Prod.one_eq_mk]
    map_add_eq_mul' s t := by simp [← map_mul, mul_comm] }
  twist_base_le := (f.labelAction_lattice (-(1 : ℤ)) 1 _).trans_le
    (f.lattice_mono ⟨one_smul .., by simp [Label.vadd_def]⟩)
  val_base_pow s ι _ := by
    classical
    let g := f.labelAction (.ofAdd (-s : ℝ), 1)
    calc val ((g.app (f.lattice (0, 0))).pow ι)
      _ = val (Sub.box (f.lattice ∘ fun _ : ι => (0, -s))) := by
          rw [labelAction_lattice, one_smul, Label.vadd_def, zero_add]
          rfl
      _ = _ := (f.val_box _).trans (by simp [f.one, mul_comm])

def lattice (p : Label) : f.placeModule.Sub Unit := f.toLogVolume.lattice p

theorem twist_lattice (s : ℤ) (p) :
    (f.placeModule.twist s).app (f.lattice p) = f.lattice (p.1, p.2 - s) := by
  simpa [sub_eq_add_neg] using! f.labelAction_lattice (-s) 1 p

theorem ball_eq_lattice (φ : ℤ) : f.placeModule.ball φ Unit = f.lattice (0, -φ) := by
  simpa [ball, Sub.pow_unit] using! f.twist_lattice φ (0, 0)

def action : Symmetry →* f.placeModule.symmetries :=
  (f.labelAction.comp (.inr ..)).codRestrict _ fun g =>
    ⟨by simpa using! f.labelAction_lattice 0 g (0, 0),
      fun s => ((MonoidHom.commute_inl_inr (.ofAdd (-s : ℝ)) g).map f.labelAction).symm⟩

theorem action_lattice (g p) : (f.action g).1.app (f.lattice p) = f.lattice (g • p) := by
  simpa using! f.labelAction_lattice 0 g p

theorem val_box (q : ρ → _) : val (Sub.box (f.lattice ∘ q)) = ∑ j, (q j).2 := by
  classical exact (f.toLogVolume.val_box q).trans (f.one q)

theorem val_bordered [DecidableEq ρ] (v : Matrix ρ κ O) (p : κ → _) (q) :
    val ((Sub.box (f.lattice ∘ p)).mapSup v (.box (f.lattice ∘ q))) =
      f.vol v.bordered (Sum.elim p q) := f.val_mapSup_box q v p

theorem lattice_mono (x) : Monotone (f.lattice ⟨x, ·⟩) := fun _ _ le =>
  f.toLogVolume.lattice_mono ⟨rfl, le⟩

theorem val_lattice_sup_ball (p) (φ : ℤ) :
    val (f.lattice p ⊔ f.placeModule.ball φ Unit) = f.pairLogVolume p (-φ) := by
  simpa [f.ball_eq_lattice] using!
    f.val_bordered (1 : Matrix Unit Unit O) (fun _ => p) fun _ => (0, -φ)

theorem val_lattice (p) : val (f.lattice p) = p.2 := by
  simpa using f.val_box fun _ : Unit => p

theorem continuous_lattice (x) : Continuous (f.lattice ⟨x, ·⟩) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_eq, ← (f.lattice_mono x).map_inf, ← (f.lattice_mono x).map_sup, val_lattice]
  fun_prop

theorem conditions_ball [DecidableEq ρ] (v : Matrix ρ κ O) (q) :
    (f.placeModule.ball 0 κ).conditions v (.box (f.lattice ∘ q)) =
      f.vol v.bordered (Sum.elim 0 q) - ∑ j, (q j).2 := by
  rw [Sub.conditions, val_box, ← f.val_bordered, ball_eq_box, ball_eq_lattice]
  simp [Function.comp_def, Prod.zero_eq_mk]

theorem conditions_inf_box [DecidableEq κ] (X : f.placeModule.Sub κ) (v : Matrix ρ κ O) (p q) :
    (X ⊓ .box (f.lattice ∘ p)).conditions v (.box fun j => f.lattice (q j)) =
      X.conditions (fromRows 1 v) (.box (f.lattice ∘ Sum.elim p q)) -
        X.conditions 1 (.box (f.lattice ∘ p)) := by
  rw [Sub.box_sum (f.lattice ∘ Sum.elim p q), Sub.conditions_fromRows, Sub.infComap_one]
  exact (add_sub_cancel_left ..).symm

section Frame

variable (g : LocalPerm)

local notation "U[" a "]" => lattice f (frame g a)

theorem convexOn_val_mapSup (v : Matrix ρ κ O) (e : κ → Fin 4) (e' : ρ → Fin 4) :
    ConvexOn ℝ .univ fun a => val ((Sub.box (f.lattice ∘ frame g ∘ a ∘ e)).mapSup v
      (.box (f.lattice ∘ frame g ∘ a ∘ e'))) := by
  classical
  simpa only [f.val_bordered, ← Sum.comp_elim] using!
    (f.convexOn v.bordered_mulVec_surjective fun _ => g).comp_linearMap
      (.funLeft _ _ (Sum.elim e e'))

theorem sup_inf_sup_le_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    (U[b] ⊔ U[p]) ⊓ (U[b] ⊔ U[q]) ≤ U[b] ⊔ U[r] := by
  suffices convex : ConvexOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val (U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3])) from
    sup_inf_sup_le_of_convexOn (L := f.placeModule.Sub Unit) (E := (Site →₀ ℝ) × ℝ)
      (u := fun a => f.lattice (frame g a)) (h := LinearMap.snd ℝ (Site →₀ ℝ) ℝ)
      (fun a => f.val_lattice (frame g a)) convex b mem
  let v : Matrix Unit (Fin 3) O := of 1
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have column (i) : replicateCol Unit (v · i) = 1 := Matrix.ext (by simp [v])
  have join (a) : U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3]) = (P a).mapSup v U[a 0] := by
    refine eq_of_forall_ge_iff fun _ => ?_
    simp [P, Sub.mapSup_le_iff, Sub.mem_box_hom, column, Sub.one_mem_hom_iff_le,
      Fin.forall_fin_succ]
    tauto
  simpa only [join, P, Sub.box_unit] using! f.convexOn_val_mapSup g v .succ 0

theorem inf_le_inf_sup_inf_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    U[b] ⊓ U[r] ≤ U[b] ⊓ U[p] ⊔ U[b] ⊓ U[q] := by
  suffices concave : ConcaveOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val (U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3])) from
    inf_le_inf_sup_inf_of_concaveOn (L := f.placeModule.Sub Unit) (E := (Site →₀ ℝ) × ℝ)
      (u := fun a => f.lattice (frame g a)) (h := LinearMap.snd ℝ (Site →₀ ℝ) ℝ)
      (fun a => f.val_lattice (frame g a)) concave b mem
  let v : Matrix (Fin 3) Unit O := selectionMatrix O default
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have meet (a) : U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3]) = U[a 0].infComap v (P a) :=
    Sub.ext fun x => by simpa [v, P, Fin.forall_fin_succ] using! and_assoc
  let shifts : (Fin 4 → (Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ := ∑ i, .snd .. ∘ₗ .proj i
  have modular (a) : val (U[a 0].infComap v (P a)) = shifts a - val (U[a 0].mapSup v (P a)) := by
    simpa [shifts, P, f.val_box, f.val_lattice, Fin.sum_univ_succ] using!
      eq_sub_of_add_eq' (val_mapSup_add_val_infComap U[a 0] v (P a))
  have convex : ConvexOn ℝ .univ fun a => val (U[a 0].mapSup v (P a)) := by
    simpa only [Sub.box_unit] using! f.convexOn_val_mapSup g v 0 .succ
  simpa only [meet, modular] using! (shifts.concaveOn convex_univ).sub convex

end Frame

theorem smul_mem_hom {a} {e : ℕ} (order : f.HasOrderGE a e) :
    a • 1 ∈ (f.placeModule.ball 0 Unit).hom (f.placeModule.ball e Unit) := by
  refine (Sub.mapSup_le_iff.1 (eq_of_le_of_val_le (Sub.right_le_mapSup ..) ?_).ge).1
  simpa [f.one, ← f.val_bordered, f.ball_eq_lattice, f.val_lattice] using! order.le

end Gaussian.ConvexLogVolume
