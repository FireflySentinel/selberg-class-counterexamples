module

public import SelbergOrthogonality.Automorphic.Cusp.TorusCalc
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem volume_univ_torus : (volume : Measure (UnitAddTorus ι)) Set.univ = 1 := by
  change (Measure.pi fun _ : ι => (volume : Measure UnitAddCircle)) Set.univ = 1
  rw [Measure.pi_univ]
  simp [AddCircle.measure_univ]

omit [Fintype ι] in
theorem norm_line_sub_le {G : (ι → ℝ) → ℂ} {e : ι} {D : (ι → ℝ) → ℂ} {M : ℝ}
    (hd : ∀ w t, HasDerivAt (fun t : ℝ => G (w + t • Pi.single e 1)) (D (w + t • Pi.single e 1)) t)
    (hM : ∀ x, ‖D x‖ ≤ M) (w : ι → ℝ) (s : ℝ) :
    ‖G (w + s • Pi.single e 1) - G w‖ ≤ M * |s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (f := fun t : ℝ => G (w + t • Pi.single e 1)) (x := 0) (y := s)
    (fun t _ => (hd w t).hasDerivWithinAt) (fun t _ => hM _) convex_univ trivial trivial
  simpa [Real.norm_eq_abs] using this

theorem norm_sub_le_of_box {G : (ι → ℝ) → ℂ} {D : ι → (ι → ℝ) → ℂ} (M : ι → ℝ)
    (hd : ∀ e w t, HasDerivAt (fun t : ℝ => G (w + t • Pi.single e 1))
      (D e (w + t • Pi.single e 1)) t)
    (hM : ∀ e x, ‖D e x‖ ≤ M e) {x y : ι → ℝ} (hx : x ∈ box ι)
    (hy : y ∈ box ι) : ‖G y - G x‖ ≤ ∑ e, M e := by
  have hM0 : ∀ e, 0 ≤ M e := fun e => (norm_nonneg _).trans (hM e 0)
  let w : Finset ι → ι → ℝ := fun S i => if i ∈ S then y i else x i
  have key : ∀ S : Finset ι, ‖G (w S) - G x‖ ≤ ∑ e ∈ S, M e := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [w]
    | insert e S he ih =>
      have hw : w (insert e S) = w S + (y e - x e) • Pi.single e 1 := by
        funext i
        by_cases hi : i = e
        · subst hi
          simp [w, he]
        · simp [w, hi]
      rw [hw, Finset.sum_insert he]
      have hl := norm_line_sub_le (hd e) (hM e) (w S) (y e - x e)
      have hxy : |y e - x e| ≤ 1 := by
        have h1 := hx e (Set.mem_univ _)
        have h2 := hy e (Set.mem_univ _)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      calc ‖G (w S + (y e - x e) • Pi.single e 1) - G x‖
          ≤ ‖G (w S + (y e - x e) • Pi.single e 1) - G (w S)‖ + ‖G (w S) - G x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M e * |y e - x e| + ∑ e ∈ S, M e := add_le_add hl ih
        _ ≤ M e + ∑ e ∈ S, M e := by
            gcongr
            nlinarith [hM0 e]
  have hwu : w Finset.univ = y := by
    funext i
    simp [w]
  simpa [hwu] using key Finset.univ

theorem norm_le_of_torusAvg_eq_zero {G : (ι → ℝ) → ℂ} {D : ι → (ι → ℝ) → ℂ} (hG : ZPeriodic G)
    (hc : Continuous G) (M : ι → ℝ)
    (hd : ∀ e w t, HasDerivAt (fun t : ℝ => G (w + t • Pi.single e 1))
      (D e (w + t • Pi.single e 1)) t)
    (hM : ∀ e x, ‖D e x‖ ≤ M e) (h0 : torusAvg G = 0)
    (x : ι → ℝ) : ‖G x‖ ≤ ∑ e, M e := by
  set x' : ι → ℝ := fun i => x i - ⌊x i⌋
  have hx' : x' ∈ box ι := by
    intro i _
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (x i)]⟩
  have hGx : G x = G x' := by
    have := hG (fun i => ⌊x i⌋) x'
    rw [← this]
    congr 1
    funext i
    simp [x']
  have hint := integrable_lift (ι := ι) hc
  have hconst : G x' = ∫ _t : UnitAddTorus ι, G x' := by
    rw [integral_const]
    simp [measureReal_def, volume_univ_torus]
  have heq : G x' = ∫ t : UnitAddTorus ι, (G x' - G (liftT t)) := by
    rw [integral_sub (integrable_const _) hint, ← hconst]
    rw [show (∫ t : UnitAddTorus ι, G (liftT t)) = torusAvg G from rfl, h0, sub_zero]
  rw [hGx, heq]
  calc ‖∫ t : UnitAddTorus ι, (G x' - G (liftT t))‖
      ≤ (∑ e, M e) * (volume : Measure (UnitAddTorus ι)).real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t => by
          rw [norm_sub_rev]
          exact norm_sub_le_of_box M hd hM hx' (liftT_mem t))
    _ = ∑ e, M e := by simp [measureReal_def, volume_univ_torus]

end Selberg.Automorphic.Reduce
