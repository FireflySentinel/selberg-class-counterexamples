module

public import SelbergOrthogonality.Factorization.Surgery

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

theorem twistI_zero (a : Coeff) : twistI 0 a = a := by
  ext n
  simp

theorem cmult_real (t : ℕ → ℝ) (n : ℕ) : (cmult (fun p => (t p : ℂ)) n).im = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  rw [cmult_apply hn, Finsupp.prod]
  have : (∏ p ∈ n.factorization.support, (t p : ℂ) ^ n.factorization p) =
      ((∏ p ∈ n.factorization.support, t p ^ n.factorization p : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_im]

theorem rhdegree_core (d : ℝ) (hd : 4 < d) : ∀ᶠ Q in atTop, ∃ (F : Coeff) (Λ : ℂ → ℂ)
    (A : Archimedean) (g : ℂ → ℂ), SelbergClass F ∧ Continuation F A 0 g ∧ A.degree = d ∧
    (Differentiable ℂ Λ ∧
      (∀ s : ℂ, 1 < s.re → Λ s = ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s *
        Complex.Gamma ((d / 2 : ℝ) * s) * LSeries F s) ∧
      ∀ s : ℂ, Λ s = Λ (1 - s)) ∧
    (∀ n : ℕ, (F n).im = 0) ∧ (F 1 = 1 ∧ ∀ m n : ℕ, F (m * n) = F m * F n) ∧
    Summable (fun p : Nat.Primes => ‖F p‖ / (p : ℝ)) ∧
    ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0 := by
  have hD2 : 2 < d / 2 := by linarith
  have hD : 0 < d / 2 := by linarith
  filter_upwards [aux_exists hD2 le_rfl (Fin.elim0 : Fin 0 → ℝ) (fun j => j.elim0)] with Q hQ
  obtain ⟨X⟩ := hQ
  have hc := X.continuation rfl le_rfl hD 0
  rw [twistI_zero] at hc
  have h1 : X.coeff 1 = 1 := cmult_one _
  refine ⟨X.coeff, X.Λ, _, _, ⟨h1, X.coeff_ramanujan,
    globalEuler_of_local X.coeff_mult X.coeff_ramanujan X.coeff_euler, _, _, _, hc⟩, hc,
    by rw [AuxProduct.arch_degree]; ring, ⟨X.entire, fun s hs => ?_, fun s => (X.symm s).symm⟩,
    cmult_real X.t, ⟨h1, cmult_mul _⟩, ?_, X.zeros⟩
  · rw [X.series s hs]
    simp [AuxProduct.coeff]
  · convert X.summable using 2 with p
    rw [AuxProduct.coeff, cmult_prime _ p.prop, Complex.norm_real, Real.norm_eq_abs]

end Selberg
