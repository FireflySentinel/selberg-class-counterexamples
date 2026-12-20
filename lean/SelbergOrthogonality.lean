module

public import SelbergDefinitions
public import SelbergOrthogonality.Induction.Theorems
public import SelbergOrthogonality.FixedPoint.Assemble
public import SelbergOrthogonality.FixedPoint.Uniform
public import SelbergOrthogonality.Factorization.Theorems
public import SelbergOrthogonality.RHDiag.Main
public import SelbergOrthogonality.DensityUpper.Main
public import SelbergOrthogonality.Automorphic.RS.JpssRC
public import SelbergOrthogonality.DegreeOne.NoDegOne
public import SelbergOrthogonality.Prescription.Theorem
public import SelbergOrthogonality.Prescription.Range
public import SelbergOrthogonality.Boundary.Large
public import SelbergOrthogonality.OffLine.Final
public import SelbergOrthogonality.NearOne.Final
public import SelbergOrthogonality.ZeroCount.Chosen

public section

open Filter Finset Topology

namespace Selberg

theorem range_theorem :
    ∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∀ M : Matrix (Fin N) (Fin N) ℂ, M.IsHermitian →
      ((∃ F, Realizes d N M F) ↔ M ∈ rangeSet d N) ∧
      ((∃ F, Realizes d N M F ∧ ∀ j, RealCoeff (F j)) ↔ M ∈ realRangeSet d N) ∧
      (M ∈ rangeSet d N → ∃ F, Realizes d N M F ∧ SameEntireFE d F) ∧
      (M ∈ realRangeSet d N → ∃ F, Realizes d N M F ∧ SameEntireFE d F ∧ ∀ j, RealCoeff (F j)) := by
  intro d N hd hN M hm
  obtain ⟨hc,hr⟩ := (Prescription.range_of_main uniform_main).1 d N hd hN M hm
  obtain ⟨uc,ur⟩ := (Prescription.range_of_main uniform_main).2 d N hd hN M hm
  refine ⟨⟨hc,fun h => ?_⟩,⟨hr,fun h => ?_⟩, fun h => ?_,fun h => ?_⟩
  · obtain ⟨F,hF,-⟩ := uc h
    exact ⟨F,hF⟩
  · obtain ⟨F,hF,-,hr,-⟩ := ur h
    exact ⟨F,hF,hr⟩
  · obtain ⟨F,hF,hs,-⟩ := uc h
    exact ⟨F,hF,hs⟩
  · obtain ⟨F,hF,hs,hr,-⟩ := ur h
    exact ⟨F,hF,hs,hr⟩

theorem twists_theorem :
    ∀ d : ℕ, 11 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ π : Bool → UnramifiedRepresentation d,
      (∀ i, (π i).SelfDual ∧ (π i).TrivialCentralCharacter ∧ (π i).EverywhereTempered ∧
        (π i).LocallyGeneric ∧ (π i).RegularAlgebraic ∧ (π i).param.arch = archTwists d L ∧
        (π i).DistinctSatake ∧ ¬ (π i).NearlyEquivalentToAutomorphic) ∧
      ∀ χ : PrimChar, twist (π true).finiteL χ ≠ twist (π false).finiteL χ ∧
        (∀ i, PrimitiveFunction (twist (π i).finiteL χ) ∧ IsEntire (twist (π i).finiteL χ) ∧
          ∃ Λ : ℂ → ℂ, TwistCompletion d L χ (π i).finiteL Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
            ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2) ∧
        ∀ i j, SumAsymp (twist (π i).finiteL χ) (twist (π j).finiteL χ) 1 loglog :=
  Induction.twists (Artin.twists_of_rankin rankinSelbergInput)

theorem main_theorem :
    ∀ d : ℕ, 5 ≤ d → ∀ (n : ℕ) (S : Fin n → LocalData),
      (∀ i, ∃ C₀ L₀, IsLocalData d (S i) C₀ L₀) →
      ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∃ (ε : ℕ → ℤˣ) (c : Fin n → ℕ → ℂ), ∀ i,
        (∀ p : ℕ, p.Prime → L ≤ p →
          ‖c i p‖ ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) ∧
        BaseConclusion d L (localCoeff (S i) L ε (c i)) ∧
        ((∃ L₀, RealData (S i) L₀) → RealCoeff (localCoeff (S i) L ε (c i))) := by
  intro d hd n S hS
  simpa only [and_true] using simultaneous uniform_main hd S hS

theorem prescription_theorem :
    ∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∀ t : Fin N → ℕ → ℂ, (∀ j p, p.Prime → ‖t j p‖ ≤ d) →
      (∃ F, PrescriptionFamily d N t F) ∧
      ((∀ j p, p.Prime → (t j p).im = 0) → ∃ F, PrescriptionFamily d N t F ∧ ∀ j, RealCoeff (F j)) :=
  Prescription.prescription_of_main uniform_main

theorem boundary_theorem :
    ∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∃ (F : Fin N → Coeff) (α : Fin N → ℕ → Fin d → ℂ),
      Function.Injective F ∧ (∀ i, PrimitiveFunction (F i)) ∧ SameEntireFE d F ∧
      (∀ i, RealCoeff (F i)) ∧ (∀ i, UnitEuler d (F i) (α i)) ∧
      (∀ i j, ∃ c : ℂ, Tendsto (fun x => corr (F i) (F j) x -
        (if i = j then 1 else 0) * loglog x) atTop (𝓝 c)) ∧
      (∀ i j, NaturalBoundary (rankinSelberg (α i) (α j)) ∧
        NaturalBoundary (pointwise (F i) (F j))) := by
  have h : BoundaryTheorem := Boundary.boundary_of_main fun _ => uniform_main
  simpa only [BoundaryTheorem, BoundaryConstruction, implies_true, and_true] using h

theorem large_theorem :
    ∀ d : ℕ, 5 ≤ d → ∃ Fp Fm : Coeff, Fp ≠ Fm ∧ PrimitiveFunction Fp ∧ PrimitiveFunction Fm ∧
      SameEntireFE d ![Fp, Fm] ∧ RealCoeff Fp ∧ RealCoeff Fm ∧ LinearEuler Fp ∧ LinearEuler Fm ∧
      SumAsymp Fp Fp 1 Real.log ∧ SumAsymp Fm Fm 1 Real.log ∧ SumAsymp Fp Fm (-1) Real.log ∧
      ¬ PolynomialEuler Fp ∧ ¬ PolynomialEuler Fm ∧
      (¬ ∃ C : ℝ, ∀ p : ℕ, p.Prime → ‖Fp p‖ ≤ C) ∧ (¬ ∃ C : ℝ, ∀ p : ℕ, p.Prime → ‖Fm p‖ ≤ C) := by
  have h : LargeTheorem := Boundary.large_of_main fun _ => uniform_main
  simpa only [LargeTheorem, LargeConstruction, and_true] using h

theorem density_theorem :
    RangeConstruction DensityZeros ∧ LargeConstruction DensityZeros ∧
      BoundaryConstruction DensityZeros :=
  density_of_main main_signed

theorem nearOne_theorem :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x : ℝ, 0 < x → x < a₀ →
        (∃ (F : Coeff) (g : ℂ → ℂ), NearSetting d ((ℓ : ℝ) ^ n) F 2 g ∧ g 1 ≠ 0 ∧
          analyticOrderAt g (1 - x) = 1 ∧ Positivity F) ∧
        ∃ (F : Coeff) (g : ℂ → ℂ), NearSetting d ((ℓ : ℝ) ^ n) F 0 g ∧
          analyticOrderAt g (1 - x) = 1 :=
  nearOne_proved

theorem one_theorem :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (F : Coeff) (g : ℂ → ℂ) (b : Coeff), NearSetting d ((ℓ : ℝ) ^ n) F 0 g ∧
        analyticOrderAt g 1 = 1 ∧ (∀ s : ℂ, 1 ≤ s.re → g s = 0 → s = 1) ∧ LogCoeff F b ∧
        (fun x : ℝ => (∑ k ∈ Icc 1 ⌊x⌋₊, b k * Real.log k) + x) =o[atTop] fun x : ℝ => (x : ℂ) :=
  one_proved

theorem rhDiag_theorem :
    ∀ a : Coeff, SelbergClass a → ∀ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g →
      (∃ T₀ : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → T₀ < s.im → g s ≠ 0) →
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖corr a a x‖ ≤ C * loglog x :=
  rhDiag_proved

theorem rh_theorem :
    (∀ d : ℕ, 5 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ (F : Coeff) (α : ℕ → Fin d → ℂ), PrimitiveFunction F ∧ IsEntire F ∧ HasDegree F d ∧
        RealCoeff F ∧ UnitEuler d F α ∧
        (∀ χ : PrimChar, χ.q = 1 → PrimitiveFunction (twist F χ) ∧ IsEntire (twist F χ) ∧
          Summable (fun p : Nat.Primes => ‖twist F χ p‖ ^ 2 / (p : ℝ)) ∧
          ∃ Λ : ℂ → ℂ, TwistCompletion d L χ F Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
            ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) ∧
        ¬ NearlyAutomorphic (satakeOf α)) ∧
    (∀ d : ℕ, 9 ≤ d → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ (F : Coeff) (α : ℕ → Fin d → ℂ), PrimitiveFunction F ∧ IsEntire F ∧ HasDegree F d ∧
        RealCoeff F ∧ UnitEuler d F α ∧
        (∀ χ : PrimChar, PrimitiveFunction (twist F χ) ∧ IsEntire (twist F χ) ∧
          Summable (fun p : Nat.Primes => ‖twist F χ p‖ ^ 2 / (p : ℝ)) ∧
          ∃ Λ : ℂ → ℂ, TwistCompletion d L χ F Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
            ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) ∧
        ¬ NearlyAutomorphic (satakeOf α)) := by
  have h := Artin.rh_theorem rankinSelbergInput
  simpa only [RHTheorem, RHConclusion, true_implies] using h

theorem rhDegree_theorem :
    ∀ d : ℝ, 4 < d → ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∃ (F : Coeff) (Λ : ℂ → ℂ),
      SelbergClass F ∧ IsEntire F ∧ HasDegree F d ∧ OurFE d Q F Λ ∧ RealCoeff F ∧
      CompletelyMultiplicative F ∧ Summable (fun p : Nat.Primes => ‖F p‖ / (p : ℝ)) ∧
      ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0 :=
  rhDegree_proved

theorem noPrime_theorem :
    NoPrimeIn SelbergClass ∧ NoPrimeIn fun a => SelbergClass a ∧ RiemannHypothesis a :=
  noPrime_proved

theorem ufd_theorem :
    ∃ χ₃ : DirichletCharacter ℂ 3, χ₃.IsPrimitive ∧ χ₃.Odd ∧ χ₃ ^ 2 = 1 ∧
    ∃ χ₄ : DirichletCharacter ℂ 4, χ₄.IsPrimitive ∧ χ₄.Odd ∧ χ₄ ^ 2 = 1 ∧
      ∃ U₃ U₄ : Coeff, SelbergClass U₃ ∧ SelbergClass U₄ ∧ IsEntire U₃ ∧ IsEntire U₄ ∧
        HasDegree U₃ 6 ∧ HasDegree U₄ 6 ∧ U₃ * dirichletCoeff χ₄ = U₄ * dirichletCoeff χ₃ ∧
        RiemannHypothesis U₃ ∧ RiemannHypothesis U₄ ∧
        ¬ DividesIn SelbergClass (dirichletCoeff χ₃) U₃ ∧
        ¬ DividesIn SelbergClass (dirichletCoeff χ₄) U₄ ∧
        HasDegree (U₃ * dirichletCoeff χ₄) 7 ∧ RiemannHypothesis (U₃ * dirichletCoeff χ₄) ∧
        ∃ l₁ l₂ : List Coeff, (∀ P ∈ l₁, PrimitiveFunction P) ∧ (∀ P ∈ l₂, PrimitiveFunction P) ∧
          l₁.prod = U₃ * dirichletCoeff χ₄ ∧ l₂.prod = U₃ * dirichletCoeff χ₄ ∧
          dirichletCoeff χ₃ ∈ l₁ ∧ dirichletCoeff χ₃ ∉ l₂ :=
  ufd_proved

theorem densityUpper_theorem :
    ∀ a : Coeff, SelbergClass a → ∀ d : ℝ, HasDegree a d →
      ∀ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g →
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
        zeroCount g σ T ≤ C * T ^ (min 1 (max 3 d * (1 - σ)) + ε) :=
  densityUpper_proved

theorem combined_theorem :
    ∀ c ϑ : ℝ, 0 < c → 0 < ϑ → ϑ < 1 → ∀ d : ℝ, 3 < d → ∀ b : ℝ,
      max (1 / d) (1 / (2 * (d - 2))) < b → b < 1 / 2 →
      ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∃ (F : Coeff) (g Λ : ℂ → ℂ),
        PrimitiveFunction F ∧ IsEntire F ∧ HasDegree F d ∧ OurFE d Q F Λ ∧
        Differentiable ℂ g ∧ (∀ s : ℂ, 1 < s.re → LSeriesHasSum F s (g s)) ∧
        RealCoeff F ∧ CompletelyMultiplicative F ∧
        (∀ p : ℕ, p.Prime → ‖F p‖ ≤ weightW c ϑ p) ∧
        (∀ s : ℂ, b ≤ s.re → s.re ≤ 1 - b → Λ s ≠ 0) ∧
        (∀ t : ℝ, (Λ (1 / 2 + t * Complex.I)).im = 0 ∧ 0 < (Λ (1 / 2 + t * Complex.I)).re) ∧
        (∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
          (fun T => badZeroCount d Λ (e T) T) =o[atTop] fun T => T * Real.log T) ∧
        (∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 →
          Tendsto (fun T => Real.log (1 + simpleZeroCount g σ T) / Real.log T) atTop
            (𝓝 (min 1 (d * (1 - σ)))) ∧
          Tendsto (fun T => Real.log (1 + zeroCount g σ T) / Real.log T) atTop
            (𝓝 (min 1 (d * (1 - σ))))) := by
  simpa only [CombinedTheorem, and_true] using combined_with_extra

end Selberg
