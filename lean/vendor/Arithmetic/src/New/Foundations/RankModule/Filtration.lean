module

public import New.Foundations.RankModule.Dimension
public import Lib.ValuedLattice.RealFiltration.Map

@[expose] public section

open ValuedModule
open scoped NNReal RealInnerProductSpace CatZeroCone

variable {R : Type} [CommRing R] {M : RankModule R} {ι : Type} [Fintype ι]

namespace RankModule

variable (M) in

abbrev Filtration : Type 1 := RealFiltration (M.Sub Unit)

namespace Filtration

open MeasureTheory MetricLattice RealFiltration

section Pi

variable {J κ : Type} [Fintype J] [Fintype κ] (e : (Σ _ : J, κ) ≃ ι)
  (y y' : J → RealFiltration (M.Sub κ))

noncomputable def pi : RealFiltration (M.Sub ι) where
  step a := Sub.pi e fun j => (y j).step a
  antitone_step _ _ le := Sub.pi_mono fun j => (y j).antitone_step le
  continuousWithinAt_step a := (ValuedModule.continuous_pi e).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun j => (y j).continuousWithinAt_step a)
  integrable_mul := by
    have tails (a) : tail (fun a => Sub.pi e (y · |>.step a)) a = ∑ j, tail (y j).step a := by
      by_cases le : a ≤ 0 <;> simp [tail_eq, le, dim_pi, ← Fintype.card_congr e]
    simpa only [tails, Finset.mul_sum] using
      integrable_finsetSum .univ fun j _ => (y j).integrable_mul

theorem step_pi (a : ℝ) : (pi e y).step a = Sub.pi e fun j => (y j).step a := rfl

theorem pi_const (c : ℝ) : pi (M := M) e (fun _ => const c) = const c := by
  ext1 a
  by_cases le : a ≤ c <;> simp [step_pi, step_const, le]

theorem pi_zero : pi (M := M) e (fun _ => 0) = 0 := by simpa only [const_zero] using pi_const e 0

theorem dist_pi_sq : dist (pi e y) (pi e y') ^ 2 = ∑ j, dist (y j) (y' j) ^ 2 := by
  have gap (q) : levelGap (pi e y) (pi e y') q = ∑ j, levelGap (y j) (y' j) q := by
    by_cases lt : q.2 < q.1 <;> simp [levelGap, lt, relVal, step_pi, Sub.pi_inf_pi, dim_pi]
  simp only [dist_sq_eq_integral, gap, ← Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_levelGap ..]

theorem inner_pi : ⟪pi e y, pi e y'⟫ = ∑ j, ⟪y j, y' j⟫ := by
  have norm (y) : ‖pi (M := M) e y‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
    simpa only [CatZeroCone.norm_def, pi_zero] using dist_pi_sq e y fun _ => 0
  simp [CatZeroCone.inner_def, norm, dist_pi_sq, ← Finset.sum_div, Finset.sum_add_distrib]

theorem mean_pi : (pi e y).mean = ∑ j, (y j).mean := by
  simpa [pi_const, inner_const_right] using inner_pi e y fun _ => const 1

theorem pi_coneAdd : pi e (fun j => y j ∔ y' j) = pi e y ∔ pi e y' := by
  refine (eq_of_le_of_mean_le (coneAdd_le fun a b => ?_) ?_).symm
  · exact Sub.pi_inf_pi.trans_le (Sub.pi_mono fun _ => step_inf_step_le_step_coneAdd ..)
  · simp [mean_pi, mean_coneAdd, Finset.sum_add_distrib]

end Pi

noncomputable abbrev box (y : ι → M.Filtration) : RealFiltration (M.Sub ι) := pi (.sigmaPUnit ι) y

noncomputable abbrev pow (x : M.Filtration) (ι : Type) [Fintype ι] : RealFiltration (M.Sub ι) :=
  box fun _ => x

theorem pow_unit (x : M.Filtration) : x.pow Unit = x := RealFiltration.ext fun _ => Sub.pow_unit _

theorem shift_pow (x : M.Filtration) (c : ℝ) : pow (x.shift c) ι = (x.pow ι).shift c :=
  rfl

end Filtration

open RealFiltration MeasureTheory in

theorem inner_indicator_supermodular {κ : Type} [Fintype κ] {X : RealFiltration (M.Sub ι)}
    {Y : RealFiltration (M.Sub κ)} {S : M.Sub ι} {t : Matrix κ ι R}
    (maps : ∀ a, t ∈ (S ⊓ X.step a).hom (Y.step a)) (T : M.Sub κ) :
    ⟪indicator S, X⟫ + ⟪indicator T, Y⟫ ≤
      ⟪indicator (S.infComap t T), X⟫ + ⟪indicator (S.mapSup t T), Y⟫ := by
  simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← integral_add, integrable_val_inf_sub]
  have integrable (S T) := (X.integrable_val_inf_sub S).add (Y.integrable_val_inf_sub T)
  refine integral_mono (integrable ..) (integrable ..) fun a => ?_
  simp only [step_zero]
  split_ifs <;> simp only [inf_top_eq, inf_bot_eq] <;>
    linarith [val_mapSup_add_val_infComap S t T, dim_inf_add_dim_inf_le (maps a) T]

end RankModule

namespace ValuedModule.Reduction

variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S} {N : RankModule S}
  (r : M.Reduction σ N) (x : M.Filtration)

noncomputable def subspaceHom : MetricLatticeHom (M.Sub ι) (N.Sub ι) where
  toOrderHom := ⟨_, r.isLax.monotone⟩
  val_map := r.dim_app
  map_top' := r.app_top

theorem map_pow : (x.pow ι).map r.subspaceHom = RankModule.Filtration.pow (x.map r.subspaceHom) ι :=
  RealFiltration.ext fun a => r.app_pow (x.step a)

theorem map_action {φ : M.Hom M} {ψ : N.Hom N} (h : r.IsEquivariant φ ψ) (x : M.Filtration) :
    (x.map φ.subspaceHom).map r.subspaceHom = (x.map r.subspaceHom).map ψ.subspaceHom :=
  RealFiltration.ext fun c => h (x.step c)

end ValuedModule.Reduction
