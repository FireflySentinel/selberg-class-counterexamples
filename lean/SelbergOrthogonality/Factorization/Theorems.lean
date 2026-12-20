module

public import SelbergOrthogonality.Factorization.RHDegree
public import SelbergOrthogonality.Factorization.UFD
public import Theorems.Riemann

@[expose] public section

noncomputable section
open Filter Finset Real
namespace Selberg

theorem rhDegree_proved : RHDegreeTheorem := by
  intro d hd
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (rhdegree_core d hd)
  refine ⟨Q₀, fun Q hQ => ?_⟩
  obtain ⟨F, Λ, A, g, hS, hc, hdeg, hFE, hreal, hcm, hsum, hz⟩ := hQ₀ Q hQ
  exact ⟨F, Λ, hS, ⟨A, g, hc⟩, ⟨A, 0, g, hc, hdeg⟩, hFE, hreal, hcm, hsum, hz⟩

theorem noPrime_proved : NoPrimeTheorem := by
  constructor
  · intro P hP h1
    obtain ⟨_, _, _, A, m, g, hc⟩ := id hP
    obtain ⟨F, G, K, hF, hG, hK, he, hnF, hnG, -, -, -⟩ := noprime_core hP hc h1
    exact ⟨F, G, hF, hG, ⟨K, hK, he⟩, fun ⟨c, hc, h⟩ => hnF c hc h,
      fun ⟨c, hc, h⟩ => hnG c hc h⟩
  · rintro P ⟨hP, A, m, g, hc, hRH⟩ h1
    obtain ⟨F, G, K, hF, hG, hK, he, hnF, hnG, hRG, hRK, hRF⟩ := noprime_core hP hc h1
    exact ⟨F, G, ⟨hF, hRF hRH⟩, ⟨hG, hRG⟩, ⟨K, ⟨hK, hRK⟩, he⟩,
      fun ⟨c, hc, h⟩ => hnF c hc.1 h, fun ⟨c, hc, h⟩ => hnG c hc.1 h⟩

theorem ufd_proved : UFDTheorem :=
  ufd_theorem_of_grh fun _ _ χ _ pos lt_one zero =>
    Theorems.generalizedRiemannHypothesis χ zero pos lt_one

end Selberg
