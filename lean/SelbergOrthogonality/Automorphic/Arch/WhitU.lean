module

public import SelbergOrthogonality.Automorphic.Arch.CasK
public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.RS.WhitArch
public import SelbergOrthogonality.Automorphic.RS.WhitBound
public import SelbergOrthogonality.Automorphic.RS.ExpSmooth
public import SelbergOrthogonality.Automorphic.Cusp.ExactPoly
public import SelbergOrthogonality.Automorphic.Reduce.Rep
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ContDiff

namespace Selberg.Automorphic.Arch

variable {n : ℕ}

theorem smooth_of_smGL {F : GL (Fin n) ℝ → ℂ} (hF : RS.SmGL F) : Smooth F := by
  refine contDiffOn_of_locally_contDiffOn fun M₀ hM₀ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_unitSet M₀ hM₀
  let β : ContDiffBump M₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hu : ∀ M : Mat n, IsUnit (Matrix.of (M₀ + β M • (M - M₀))) := by
    intro M
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    by_cases hM : dist M M₀ < ε
    · calc ‖β M • (M - M₀)‖ = |β M| * ‖M - M₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖M - M₀‖ := by
          gcongr
          rw [abs_of_nonneg β.nonneg]
          exact β.le_one
        _ < ε := by rw [one_mul, ← dist_eq_norm]; exact hM
    · rw [β.zero_of_le_dist (le_of_not_gt hM), zero_smul, norm_zero]
      exact hε
  let P : Mat n → GL (Fin n) ℝ := fun M => (hu M).unit
  have hP : ContDiff ℝ ∞ fun M => RS.matE (P M) := by
    have e : (fun M => RS.matE (P M)) = fun M => M₀ + β M • (M - M₀) := by
      funext M
      simp [RS.matE, P]
    rw [e]
    exact contDiff_const.add (β.contDiff.smul (contDiff_id.sub contDiff_const))
  refine ⟨Metric.ball M₀ (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε), ?_⟩
  refine (hF (Mat n) P hP).contDiffOn.congr fun M hM => ?_
  have h1 : β M = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hM.2)
  have hMu : IsUnit (Matrix.of M) := hM.1
  simp only [ext, hMu, ↓reduceDIte]
  congr 1
  apply Units.ext
  simp [P, h1]

theorem smooth_slice {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ) (h : GL (Fin n) FiniteAdeles) :
    Smooth fun y => ψ (y, h) :=
  hψ h

theorem slice_foldr (ψ : AdelicGL n → ℂ) (h : GL (Fin n) FiniteAdeles) :
    ∀ L : List (Matrix (Fin n) (Fin n) ℝ),
      (fun y => ((L.map lieDeriv).foldr (fun D acc => D ∘ acc) id ψ) (y, h)) =
        Rw L fun y => ψ (y, h)
  | [] => rfl
  | X :: L => by
    rw [Rw_cons, ← slice_foldr ψ h L]
    rfl

theorem casimir_slice (ψ : AdelicGL n → ℂ) (h : GL (Fin n) FiniteAdeles) (b : ℕ) :
    (fun y => casimir b ψ (y, h)) = casR b fun y => ψ (y, h) := by
  funext y
  unfold casimir casR
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [casWord, ← slice_foldr ψ h, List.map_ofFn]
  rfl

theorem casimir_rightReal {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ) (k : GL (Fin n) ℝ)
    (b : ℕ) : casimir b (rightReal k ψ) = rightReal k (casimir b ψ) := by
  funext g
  obtain ⟨y, h⟩ := g
  have e1 := congrFun (casimir_slice (rightReal k ψ) h b) y
  have e2 := congrFun (casimir_slice ψ h b) (y * k)
  rw [e1]
  change _ = casimir b ψ (y * k, h)
  rw [e2]
  exact congrFun (casR_rTr (smooth_slice hψ h) k b) y

theorem stage_rTr (f : GL (Fin n) ℝ → ℂ) (k : GL (Fin n) ℝ) (M : ℕ) :
    ∀ d y, RS.stage M (fun y => f (y * k)) d y = RS.stage M f d (y * k)
  | 0, _ => rfl
  | d + 1, y => by
    change RS.colAvg M _ (RS.stage M _ d) y = RS.colAvg M _ (RS.stage M f d) (y * k)
    simp only [RS.colAvg, stage_rTr f k M d, mul_assoc]

theorem whit_rightReal {ψ : AdelicGL n → ℂ} (hW : RS.WhitOK ψ) (k : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) :
    (fun y => RS.whit (rightReal k ψ) (y, h)) = rTr k fun y => RS.whit ψ (y, h) := by
  funext y
  obtain ⟨M, hM, hP⟩ := RS.perR_of hW h
  have hP' : RS.PerR M fun y => rightReal k ψ (y, h) := fun j kk y => by
    simp only [rightReal, mul_assoc]
    exact hP j kk (y * k)
  have hc : Continuous fun y => rightReal k ψ (y, h) :=
    (hW.cont h).comp (continuous_id.mul continuous_const)
  rw [RS.whit_eq (φ := rightReal k ψ) (g := (y, h)) hc hM hP', rTr,
    RS.whit_eq (g := (y * k, h)) (hW.cont h) hM hP]
  exact stage_rTr (fun y => ψ (y, h)) k M n y

theorem hasDerivAt_stage {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ) (h : GL (Fin n) FiniteAdeles)
    (M : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ d (z : GL (Fin n) ℝ) (t : ℝ),
      HasDerivAt (fun u : ℝ => RS.stage M (fun y => ψ (y, h)) d (z * expGL (u • X)))
        (RS.stage M (fun y => lieDeriv X ψ (y, h)) d (z * expGL (t • X))) t
  | 0, z, t => hψ.hasDerivAt_lie X z h t
  | d + 1, z, t => by
    have hG := RS.continuous_stage (hψ.continuous h) M d
    have hG' := RS.continuous_stage ((hψ.lieDerivSmooth X).continuous h) M d
    change HasDerivAt (fun u : ℝ => Cusp.torusAvg fun x =>
        RS.stage M (fun y => ψ (y, h)) d (RS.colGL (n - 1 - d) ((M : ℝ) • x) * (z * expGL (u • X))) *
          RS.chi (n - 1 - d) ((M : ℝ) • x))
      (Cusp.torusAvg fun x =>
        RS.stage M (fun y => lieDeriv X ψ (y, h)) d
          (RS.colGL (n - 1 - d) ((M : ℝ) • x) * (z * expGL (t • X))) *
          RS.chi (n - 1 - d) ((M : ℝ) • x)) t
    refine Cusp.hasDerivAt_torusAvg
      (F := fun u x => RS.stage M (fun y => ψ (y, h)) d
        (RS.colGL (n - 1 - d) ((M : ℝ) • x) * (z * expGL (u • X))) * RS.chi (n - 1 - d) ((M : ℝ) • x))
      (F' := fun u x => RS.stage M (fun y => lieDeriv X ψ (y, h)) d
        (RS.colGL (n - 1 - d) ((M : ℝ) • x) * (z * expGL (u • X))) * RS.chi (n - 1 - d) ((M : ℝ) • x))
      (fun u => ?_) ?_ (fun u x => ?_) t
    · exact (hG.comp ((RS.continuous_colGL_smul M _).mul continuous_const)).mul
        (RS.continuous_chi_smul M _)
    · exact (hG'.comp (((RS.continuous_colGL_smul M _).comp continuous_snd).mul
        (continuous_const.mul ((Cusp.continuous_expGL X).comp continuous_fst)))).mul
        ((RS.continuous_chi_smul M _).comp continuous_snd)
    · have := hasDerivAt_stage hψ h M X d (RS.colGL (n - 1 - d) ((M : ℝ) • x) * z) u
      simp only [mul_assoc] at this
      exact this.mul_const _

theorem whit_lieDeriv {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ) (hW : RS.WhitOK ψ)
    (h : GL (Fin n) FiniteAdeles) (X : Matrix (Fin n) (Fin n) ℝ) :
    (fun y => RS.whit (lieDeriv X ψ) (y, h)) = R X fun y => RS.whit ψ (y, h) := by
  funext y
  obtain ⟨M, hM, hP⟩ := RS.perR_of hW h
  have e1 : (fun t : ℝ => RS.whit ψ (y * expGL (t • X), h)) =
      fun t => RS.stage M (fun y => ψ (y, h)) n (y * expGL (t • X)) :=
    funext fun t => RS.whit_eq (g := (y * expGL (t • X), h)) (hψ.continuous h) hM hP
  change _ = deriv (fun t : ℝ => RS.whit ψ (y * expGL (t • X), h)) 0
  rw [e1, (hasDerivAt_stage hψ h M X n y 0).deriv,
    RS.whit_eq (g := (y, h)) ((hψ.lieDerivSmooth X).continuous h) hM (RS.perR_lieDeriv hP X),
    zero_smul, expGL_zero, mul_one]
  rfl

theorem smooth_whit {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ) (hW : RS.WhitOK ψ)
    (h : GL (Fin n) FiniteAdeles) : Smooth fun y => RS.whit ψ (y, h) := by
  obtain ⟨M, hM, hP⟩ := RS.perR_of hW h
  have e : (fun y => RS.whit ψ (y, h)) = RS.whitR M fun y => ψ (y, h) :=
    funext fun y => RS.whit_eq (g := (y, h)) (hW.cont h) hM hP
  rw [e]
  exact smooth_of_smGL (RS.smGL_stage (RS.smGL_of_realSmooth hψ h) M _)

variable {r : ℕ}

end Selberg.Automorphic.Arch
