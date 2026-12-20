module

public import SelbergOrthogonality.Automorphic.Local.Equal

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime] {ψ ψ' : AddChar ℚ_[p] ℂ} {E E' : Type*} [AddCommGroup E]
  [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

theorem exists_whittaker_shape (hψ : StdChar ψ) {n : ℕ}
    {M : Submodule ℂ (GL (Fin (n + 1)) ℚ_[p] → E)} (hM : WSpace ψ (n + 1) M) {J : ℕ} (hJ : 1 ≤ J)
    {W₀ : GL (Fin (n + 1)) ℚ_[p] → E} (hW₀ : W₀ ∈ M)
    (hW₀J : ∀ h, ∀ k ∈ congr (n + 1) J, W₀ (h * k) = W₀ h) (hW₀1 : W₀ 1 ≠ 0) :
    ∃ W ∈ M, (∀ h, ∀ k ∈ congr n J, W (emb (h * k)) = W (emb h)) ∧
      (∀ h, W (emb h) ≠ 0 → h ∈ NK n J) ∧ W 1 ≠ 0 ∧ ∃ N : ℕ, N ≠ 0 ∧ W 1 = N • W₀ 1 := by
  classical
  have hK := resSpace_kspace hψ hM (fun h _ => Set.mem_univ h) (fun f hf => by
    convert hf using 1; funext h; simp)
  have hg : (fun h => W₀ (emb h)) ∈ resSpace M Set.univ :=
    ⟨W₀, hW₀, fun h _ => Set.mem_univ h, rfl⟩
  obtain ⟨f, ⟨F, hF, _, rfl⟩, hfinv, hfsupp, hf1, N, hN0, hN⟩ := kirillov hψ n _ hK J hJ _ hg
    (fun h k hk => by simp only [map_mul]; exact hW₀J _ _ (emb_mem_congr hk))
    (by simpa using hW₀1)
  have hN1 : F (emb 1) = N • W₀ (emb 1) := hN
  rw [map_one] at hN1
  refine ⟨F, hF, fun h k hk => hfinv h k hk, fun h hh => ?_, by simpa using hf1, N, hN0, hN1⟩
  obtain ⟨u, k, hu, hk, rfl⟩ := hfsupp h hh
  exact ⟨u, k, hu, hk, rfl⟩

end Selberg.Automorphic.Local
