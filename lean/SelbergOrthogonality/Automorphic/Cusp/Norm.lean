module

public import SelbergOrthogonality.Automorphic.Cusp.Scalar

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem IrredPair.pow_scalar {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    {z : GL (Fin n) FiniteAdeles} {χ : ℂ} (hχ : ∀ φ ∈ Z, rightFinite z φ - χ • φ ∈ Y) :
    ∀ j : ℕ, ∀ φ ∈ Z, rightFinite (z ^ j) φ - χ ^ j • φ ∈ Y := by
  intro j
  induction j with
  | zero => intro φ _; simp [rightFinite_one, Y.zero_mem]
  | succ j ih =>
    intro φ hφ
    have e : rightFinite (z ^ (j + 1)) φ - χ ^ (j + 1) • φ =
        (rightFinite z (rightFinite (z ^ j) φ) - χ • rightFinite (z ^ j) φ) +
          χ • (rightFinite (z ^ j) φ - χ ^ j • φ) := by
      rw [rightFinite_rightFinite, ← pow_succ', smul_sub, smul_smul, ← pow_succ']
      abel
    rw [e]
    exact Y.add_mem (hχ _ (hP.stableZ.1 φ hφ _)) (Y.smul_mem χ (ih φ hφ))

theorem IrredPair.exists_unit_scalar {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    (hZ : ∀ φ ∈ Z, IsAutomorphicForm φ) {z : GL (Fin n) FiniteAdeles} (hzK : z ∈ Reduce.Kf n)
    (hz : ∀ h, z * h = h * z) :
    ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ φ ∈ Z, rightFinite z φ - χ • φ ∈ Y := by
  obtain ⟨φ₀, hφ₀Z, hφ₀Y⟩ := IsConcreteLE.exists_of_lt hP.lt
  obtain ⟨U, hU, hinv⟩ := (hZ φ₀ hφ₀Z).locallyConstant
  obtain ⟨N, hN, hzN⟩ := exists_pow_mem hzK hU
  let F : Submodule ℂ (Fn n) :=
    Submodule.span ℂ (Set.range fun j : Fin N => rightFinite (z ^ (j : ℕ)) φ₀)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hFZ : F ≤ Z := Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hP.stableZ.1 φ₀ hφ₀Z _
  have h0F : φ₀ ∈ F := by
    have : rightFinite (z ^ ((⟨0, hN⟩ : Fin N) : ℕ)) φ₀ ∈ F := Submodule.subset_span ⟨⟨0, hN⟩, rfl⟩
    simpa [rightFinite_one] using this
  have hmap : F.map (rightFiniteL z) ≤ F := by
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    show rightFinite z (rightFinite (z ^ (j : ℕ)) φ₀) ∈ F
    rw [rightFinite_rightFinite, ← pow_succ']
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with h | h
    · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, h⟩, rfl⟩
    · rw [show (j : ℕ) + 1 = N from h, hinv _ hzN]
      exact h0F
  have hFT : ∀ φ ∈ F, rightFiniteL z φ ∈ F := fun φ hφ => hmap (Submodule.mem_map_of_mem hφ)
  obtain ⟨ψ, hψY, χ, hχ⟩ := exists_eigen_mod ((rightFiniteL z).restrict hFT)
    (fun x hx => hP.stableY.1 _ hx z) (fun h => hφ₀Y (h h0F))
  have hall := hP.central_scalar hz (hFZ ψ.2) hψY hχ
  refine ⟨χ, ?_, hall⟩
  have hpow := hP.pow_scalar hall N φ₀ hφ₀Z
  rw [hinv _ hzN] at hpow
  have h1 : χ ^ N = 1 := by
    by_contra hne
    apply hφ₀Y
    have e : φ₀ = (1 - χ ^ N)⁻¹ • (φ₀ - χ ^ N • φ₀) := by
      have h2 : φ₀ - χ ^ N • φ₀ = (1 - χ ^ N) • φ₀ := by rw [sub_smul, one_smul]
      rw [h2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul]
    rw [e]
    exact Y.smul_mem _ hpow
  exact Complex.norm_eq_one_of_pow_eq_one h1 hN.ne'

end Selberg.Automorphic.Cusp
