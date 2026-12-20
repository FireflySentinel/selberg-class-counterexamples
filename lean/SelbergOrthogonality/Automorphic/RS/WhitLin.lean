module

public import SelbergOrthogonality.Automorphic.RS.WhitPadic

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem integrable_torus {G : (Fin n → ℝ) → ℂ} (hG : Continuous G) :
    Integrable (fun t : UnitAddTorus (Fin n) => G (liftT t)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  refine Integrable.of_bound (hG.measurable.comp measurable_liftT).aestronglyMeasurable C ?_
  exact Eventually.of_forall fun t => hC _ (liftT_mem t)

theorem torusAvg_add' {F G : (Fin n → ℝ) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    torusAvg (fun x => F x + G x) = torusAvg F + torusAvg G := by
  unfold torusAvg
  exact integral_add (integrable_torus hF) (integrable_torus hG)

theorem colAvg_add (M j : ℕ) {F G : GL (Fin n) ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    colAvg M j (fun y => F y + G y) = fun y => colAvg M j F y + colAvg M j G y := by
  funext y
  have hs : Continuous fun x : Fin n → ℝ => (M : ℝ) • x := continuous_const_smul _
  have hF' : Continuous fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x) :=
    (hF.comp (((continuous_colGL j).comp hs).mul continuous_const)).mul ((continuous_chi j).comp hs)
  have hG' : Continuous fun x : Fin n → ℝ => G (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x) :=
    (hG.comp (((continuous_colGL j).comp hs).mul continuous_const)).mul ((continuous_chi j).comp hs)
  have e : (fun x : Fin n → ℝ => (F (colGL j ((M : ℝ) • x) * y) + G (colGL j ((M : ℝ) • x) * y)) *
      chi j ((M : ℝ) • x)) = fun x => F (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x) +
      G (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x) := funext fun x => add_mul _ _ _
  have h3 := torusAvg_add' hF' hG'
  rw [← e] at h3
  exact h3

theorem colAvg_smul (M j : ℕ) (c : ℂ) (F : GL (Fin n) ℝ → ℂ) :
    colAvg M j (fun y => c * F y) = fun y => c * colAvg M j F y := by
  funext y
  unfold colAvg
  simp_rw [mul_assoc]
  exact torusAvg_const_mul c _

theorem PerR.add {M : ℕ} {f g : GL (Fin n) ℝ → ℂ} (hf : PerR M f) (hg : PerR M g) :
    PerR M (fun y => f y + g y) := fun j k y => by simp only [hf j k y, hg j k y]

theorem stage_add {M : ℕ} (hM : 0 < M) {f g : GL (Fin n) ℝ → ℂ} (hf : PerR M f) (hfc : Continuous f)
    (hg : PerR M g) (hgc : Continuous g) : ∀ d, d ≤ n →
    stage M (fun y => f y + g y) d = fun y => stage M f d y + stage M g d y
  | 0, _ => rfl
  | d + 1, hd => by
    change colAvg M (n - 1 - d) (stage M (fun y => f y + g y) d) =
      fun y => colAvg M (n - 1 - d) (stage M f d) y + colAvg M (n - 1 - d) (stage M g d) y
    rw [stage_add hM hf hfc hg hgc d (by omega)]
    exact colAvg_add M _ (inv_stage hM hf hfc d (by omega)).cont (inv_stage hM hg hgc d (by omega)).cont

theorem stage_smul (M : ℕ) (c : ℂ) (f : GL (Fin n) ℝ → ℂ) : ∀ d,
    stage M (fun y => c * f y) d = fun y => c * stage M f d y
  | 0 => rfl
  | d + 1 => by
    change colAvg M (n - 1 - d) (stage M (fun y => c * f y) d) =
      fun y => c * colAvg M (n - 1 - d) (stage M f d) y
    rw [stage_smul M c f d]
    exact colAvg_smul M _ c _

theorem WhitOK.add {φ ψ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hψ : WhitOK ψ) : WhitOK (φ + ψ) where
  rat γ g := by simp only [Pi.add_apply, hφ.rat, hψ.rat]
  loc := by
    obtain ⟨U, hU, hUi⟩ := hφ.loc
    obtain ⟨V, hV, hVi⟩ := hψ.loc
    refine ⟨U ⊓ V, hU.inter hV, fun h hh => ?_⟩
    have e1 := hUi h hh.1
    have e2 := hVi h hh.2
    funext g
    have := congrFun e1 g
    have := congrFun e2 g
    simp_all [rightFinite]
  cont h := (hφ.cont h).add (hψ.cont h)

theorem WhitOK.smul {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (c : ℂ) : WhitOK (c • φ) where
  rat γ g := by simp only [Pi.smul_apply, hφ.rat]
  loc := by
    obtain ⟨U, hU, hUi⟩ := hφ.loc
    refine ⟨U, hU, fun h hh => ?_⟩
    funext g
    have := congrFun (hUi h hh) g
    simp_all [rightFinite]
  cont h := continuous_const.mul (hφ.cont h)

theorem WhitOK.zero : WhitOK (0 : AdelicGL n → ℂ) where
  rat _ _ := rfl
  loc := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
  cont _ := continuous_const

theorem WhitOK.rightFinite {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (r : GL (Fin n) FiniteAdeles) :
    WhitOK (Selberg.rightFinite r φ) where
  rat γ g := by
    simp only [Selberg.rightFinite]
    have e : (((rationalPoint γ * g).1, (rationalPoint γ * g).2 * r) : AdelicGL n) =
        rationalPoint γ * (g.1, g.2 * r) := by
      simp [Prod.mul_def, mul_assoc]
    rw [e, hφ.rat]
  loc := by
    obtain ⟨U, hU, hUi⟩ := hφ.loc
    refine ⟨U.comap (MulAut.conj r⁻¹).toMonoidHom, ?_, fun h hh => ?_⟩
    · have hc : Continuous fun h : GL (Fin n) FiniteAdeles => (MulAut.conj r⁻¹) h := by
        simp only [MulAut.conj_apply]
        exact (continuous_const.mul continuous_id).mul continuous_const
      exact hU.preimage hc
    · funext g
      have hm : r⁻¹ * h * r ∈ U := by simpa using hh
      have := congrFun (hUi _ hm) (g.1, g.2 * r)
      simp only [Selberg.rightFinite] at this ⊢
      rw [← this]
      congr 2
      group
  cont h := hφ.cont (h * r)

theorem WhitOK.sum {ι : Type*} (s : Finset ι) {φ : ι → AdelicGL n → ℂ} (h : ∀ i ∈ s, WhitOK (φ i)) :
    WhitOK (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WhitOK.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem whit_add {φ ψ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hψ : WhitOK ψ) (g : AdelicGL n) :
    whit (φ + ψ) g = whit φ g + whit ψ g := by
  obtain ⟨M₁, h₁, hP₁⟩ := perR_of hφ g.2
  obtain ⟨M₂, h₂, hP₂⟩ := perR_of hψ g.2
  have hA : PerR (M₁ * M₂) (fun y => φ (y, g.2)) := hP₁.mul M₂
  have hB : PerR (M₁ * M₂) (fun y => ψ (y, g.2)) := by
    rw [mul_comm]
    exact hP₂.mul M₁
  have hM : 0 < M₁ * M₂ := Nat.mul_pos h₁ h₂
  rw [whit_eq (φ := φ + ψ) ((hφ.add hψ).cont _) hM (hA.add hB), whit_eq (hφ.cont _) hM hA,
    whit_eq (hψ.cont _) hM hB]
  unfold whitR
  simp only [Pi.add_apply]
  rw [stage_add hM hA (hφ.cont _) hB (hψ.cont _) n le_rfl]

theorem whit_smul {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (c : ℂ) (g : AdelicGL n) :
    whit (c • φ) g = c * whit φ g := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  have hP' : PerR M (fun y => (c • φ) (y, g.2)) := fun j k y => by
    simp only [Pi.smul_apply, smul_eq_mul, hP j k y]
  rw [whit_eq ((hφ.smul c).cont _) hM hP', whit_eq (hφ.cont _) hM hP]
  unfold whitR
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [stage_smul]

theorem whit_zero (g : AdelicGL n) : whit (0 : AdelicGL n → ℂ) g = 0 := by
  have := whit_smul WhitOK.zero 0 g
  simpa using this

theorem whit_sum {ι : Type*} (s : Finset ι) {φ : ι → AdelicGL n → ℂ}
    (h : ∀ i ∈ s, WhitOK (φ i)) (g : AdelicGL n) :
    whit (∑ i ∈ s, φ i) g = ∑ i ∈ s, whit (φ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using whit_zero g
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, WhitOK (φ i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, whit_add (h a (mem_insert_self a s)) (WhitOK.sum s hs),
      ih hs]

theorem whit_hecke {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (R : Finset (GL (Fin n) FiniteAdeles))
    (c : ℂ) (h : ∑ r ∈ R, Selberg.rightFinite r φ = c • φ) (g : AdelicGL n) :
    ∑ r ∈ R, whit φ (g.1, g.2 * r) = c * whit φ g := by
  rw [← whit_smul hφ, ← h, whit_sum R (fun r _ => hφ.rightFinite r)]
  rfl

end Selberg.Automorphic.RS
