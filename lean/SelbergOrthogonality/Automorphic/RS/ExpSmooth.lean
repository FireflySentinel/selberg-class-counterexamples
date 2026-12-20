module

public import SelbergOrthogonality.Automorphic.RS.ExpFourier
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import SelbergOrthogonality.Automorphic.Cusp.Smooth

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open scoped ContDiff

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def matE (A : GL (Fin n) ℝ) : Fin n → Fin n → ℝ := Matrix.of.symm (A : Matrix (Fin n) (Fin n) ℝ)

def SmGL (F : GL (Fin n) ℝ → ℂ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : E → GL (Fin n) ℝ), ContDiff ℝ ∞ (fun e => matE (P e)) → ContDiff ℝ ∞ (fun e => F (P e))

theorem smGL_of_realSmooth {φ : Fn n} (hφ : RealSmooth φ) (h : GL (Fin n) FiniteAdeles) :
    SmGL fun y => φ (y, h) := by
  intro E _ _ _ P hP
  have hu : ∀ e, IsUnit (Matrix.of (matE (P e))) := fun e => by
    simp only [matE, Equiv.apply_symm_apply]
    exact (P e).isUnit
  have := (hφ h).comp_contDiff hP hu
  convert this using 1
  funext e
  simp only [Function.comp_apply, hu e, ↓reduceDIte]
  congr 2
  exact Units.ext (by rw [IsUnit.unit_spec]; simp [matE])

section Var

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_matE_mul {A B : E → GL (Fin n) ℝ} (hA : ContDiff ℝ ∞ fun e => matE (A e))
    (hB : ContDiff ℝ ∞ fun e => matE (B e)) : ContDiff ℝ ∞ fun e => matE (A e * B e) := by
  have hA' : ∀ i k, ContDiff ℝ ∞ fun e => (A e : Matrix (Fin n) (Fin n) ℝ) i k := fun i k =>
    contDiff_pi.mp (contDiff_pi.mp hA i) k
  have hB' : ∀ i k, ContDiff ℝ ∞ fun e => (B e : Matrix (Fin n) (Fin n) ℝ) i k := fun i k =>
    contDiff_pi.mp (contDiff_pi.mp hB i) k
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have e : (fun e => matE (A e * B e) i j) =
      fun e => ∑ k, (A e : Matrix (Fin n) (Fin n) ℝ) i k * (B e : Matrix (Fin n) (Fin n) ℝ) k j := by
    funext e
    simp [matE, Matrix.mul_apply]
  rw [e]
  exact ContDiff.sum fun k _ => (hA' i k).mul (hB' k j)

theorem contDiff_matE_colGL (j M : ℕ) :
    ContDiff ℝ ∞ fun x : Fin n → ℝ => matE (colGL j ((M : ℝ) • x)) := by
  refine contDiff_pi.mpr fun r => contDiff_pi.mpr fun c => ?_
  have e : (fun x : Fin n → ℝ => matE (colGL j ((M : ℝ) • x)) r c) = fun x =>
      (1 : Matrix (Fin n) (Fin n) ℝ) r c +
        if (c : ℕ) = j ∧ (r : ℕ) < j then (M : ℝ) * x r else 0 := by
    funext x
    simp [matE, coe_colGL, colM, colN]
  rw [e]
  split_ifs
  · exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) r))
  · exact contDiff_const.add contDiff_const

end Var

theorem contDiff_lin (j : ℕ) : ContDiff ℝ ∞ (lin (n := n) j) := by
  unfold lin
  refine ContDiff.sum fun r _ => ?_
  split_ifs
  · exact contDiff_apply ℝ (fun _ => ℝ) r
  · exact contDiff_const

theorem contDiff_chi (j : ℕ) : ContDiff ℝ ∞ (chi (n := n) j) := by
  have h : ContDiff ℝ ∞ fun z : Fin n → ℝ => ((lin j z : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_lin j)
  exact (contDiff_const.mul h).cexp

theorem iteratedFDeriv_partial {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Ψ : E × X → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (m : ℕ)
    (e : E) (x : X) :
    iteratedFDeriv ℝ m (fun e => Ψ (e, x)) e =
      (iteratedFDeriv ℝ m Ψ (e, x)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E X := by
  have h1 : (fun e => Ψ (e, x)) = (fun z => Ψ (z + (0, x))) ∘ ContinuousLinearMap.inl ℝ E X := by
    funext e
    simp
  have h2 : ContDiff ℝ ∞ fun z : E × X => Ψ (z + (0, x)) :=
    hΨ.comp (contDiff_id.add contDiff_const)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 e (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

theorem paramBound_torus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ψ : E × (Fin n → ℝ) → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) :
    Arch.ParamBound (volume : Measure (UnitAddTorus (Fin n))) Set.univ
      (fun e t => Ψ (e, liftT t)) := by
  intro m
  set D : E × (Fin n → ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ :=
    fun p => (iteratedFDeriv ℝ m Ψ p).compContinuousLinearMap
      fun _ => ContinuousLinearMap.inl ℝ E (Fin n → ℝ) with hDdef
  have hD : Continuous D :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ => ContinuousLinearMap.inl ℝ E (Fin n → ℝ)).continuous.comp
        (hΨ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have he : ∀ e t, iteratedFDeriv ℝ m (fun e => Ψ (e, liftT t)) e = D (e, liftT t) :=
    fun e t => iteratedFDeriv_partial hΨ m e (liftT t)
  refine ⟨fun e _ => ?_, fun e0 _ => ?_⟩
  · simp_rw [he]
    exact (hD.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      measurable_liftT.aestronglyMeasurable
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall e0 1).prod
      (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1))).exists_bound_of_continuousOn
        hD.continuousOn
    refine ⟨1, one_pos, fun _ => C, integrable_const C,
      Eventually.of_forall fun t e he' => ?_⟩
    rw [he]
    exact hC _ ⟨Metric.ball_subset_closedBall he', liftT_mem t⟩

theorem smGL_colAvg {F : GL (Fin n) ℝ → ℂ} (hF : SmGL F) (M j : ℕ) : SmGL (colAvg M j F) := by
  intro E _ _ _ P hP
  set Ψ : E × (Fin n → ℝ) → ℂ :=
    fun p => F (colGL j ((M : ℝ) • p.2) * P p.1) * chi j ((M : ℝ) • p.2) with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := by
    refine (hF (E × (Fin n → ℝ)) (fun p => colGL j ((M : ℝ) • p.2) * P p.1) ?_).mul ?_
    · exact contDiff_matE_mul ((contDiff_matE_colGL j M).comp contDiff_snd)
        (hP.comp contDiff_fst)
    · exact (contDiff_chi j).comp (contDiff_snd.const_smul _)
  have h := Arch.contDiffOn_paramIntegral (μ := (volume : Measure (UnitAddTorus (Fin n))))
    (U := Set.univ) isOpen_univ (Φ := fun e t => Ψ (e, liftT t))
    (fun t => (hΨ.comp (contDiff_id.prodMk contDiff_const)).contDiffOn) (paramBound_torus hΨ)
  exact contDiffOn_univ.mp h

theorem smGL_stage {f : GL (Fin n) ℝ → ℂ} (hf : SmGL f) (M : ℕ) : ∀ d, SmGL (stage M f d)
  | 0 => hf
  | d + 1 => smGL_colAvg (smGL_stage hf M d) M _

theorem SmGL.col {F : GL (Fin n) ℝ → ℂ} (hF : SmGL F) (j M : ℕ) (y : GL (Fin n) ℝ) :
    ContDiff ℝ ∞ fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y) :=
  hF (Fin n → ℝ) _ (contDiff_matE_mul (contDiff_matE_colGL j M) contDiff_const)

end Selberg.Automorphic.RS
