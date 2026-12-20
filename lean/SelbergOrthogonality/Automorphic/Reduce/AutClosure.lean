module

public import SelbergOrthogonality.Automorphic.Cusp.Intertwine
public import SelbergOrthogonality.Automorphic.Cusp.Reduction
public import SelbergOrthogonality.Automorphic.Reduce.Words

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

theorem foldr_lie (L : List (Fn n → Fn n)) (hL : ∀ D ∈ L, ∃ X, D = lieDeriv X) :
    (∀ f, RealSmooth f → RealSmooth (L.foldr (fun D acc => D ∘ acc) id f)) ∧
    (∀ f g, RealSmooth f → RealSmooth g → L.foldr (fun D acc => D ∘ acc) id (f + g) =
        L.foldr (fun D acc => D ∘ acc) id f + L.foldr (fun D acc => D ∘ acc) id g) ∧
    ∀ (c : ℂ) f, L.foldr (fun D acc => D ∘ acc) id (c • f) =
      c • L.foldr (fun D acc => D ∘ acc) id f := by
  induction L with
  | nil => exact ⟨fun f hf => hf, fun f g _ _ => rfl, fun c f => rfl⟩
  | cons D L ih =>
    obtain ⟨X, rfl⟩ := hL D (by simp)
    obtain ⟨h1, h2, h3⟩ := ih fun D hD => hL D (List.mem_cons_of_mem _ hD)
    simp only [List.foldr_cons, Function.comp_apply]
    refine ⟨fun f hf => (h1 f hf).lieDerivSmooth X, fun f g hf hg => ?_, fun c f => ?_⟩
    · rw [h2 f g hf hg, lieDeriv_add (h1 f hf).lieSmooth (h1 g hg).lieSmooth]
    · rw [h3, lieDeriv_smul]

theorem casimir_lin (k : ℕ) :
    (∀ f : Fn n, RealSmooth f → RealSmooth (casimir k f)) ∧
    (∀ f g : Fn n, RealSmooth f → RealSmooth g → casimir k (f + g) = casimir k f + casimir k g) ∧
    ∀ (c : ℂ) (f : Fn n), casimir k (c • f) = c • casimir k f := by
  have hL : ∀ i : Fin k → Fin n, ∀ D ∈ List.ofFn (fun r : Fin k =>
      lieDeriv (n := n) (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))), ∃ X, D = lieDeriv X := by
    intro i D hD
    rw [List.mem_ofFn] at hD
    obtain ⟨r, rfl⟩ := hD
    exact ⟨_, rfl⟩
  refine ⟨fun f hf => ?_, fun f g hf hg => ?_, fun c f => ?_⟩
  · unfold casimir
    exact realSmooth_sum _ fun i _ => (foldr_lie _ (hL i)).1 f hf
  · unfold casimir
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (foldr_lie _ (hL i)).2.1 f g hf hg
  · unfold casimir
    rw [smul_sum]
    exact sum_congr rfl fun i _ => (foldr_lie _ (hL i)).2.2 c f

def smoothSubC (n : ℕ) : Submodule ℂ (Fn n) where
  carrier := {f | RealSmooth f}
  add_mem' := fun hf hg => RealSmooth.add hf hg
  zero_mem' := realSmooth_zero
  smul_mem' := fun c _ hf => RealSmooth.smul hf c

theorem zFinite_smooth {φ : Fn n} (hφ : RealSmooth φ)
    (hW : ∃ W : Submodule ℂ (Fn n), FiniteDimensional ℂ W ∧ φ ∈ W ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W) :
    ∃ W : Submodule ℂ (Fn n), FiniteDimensional ℂ W ∧ φ ∈ W ∧ W ≤ smoothSubC n ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W := by
  obtain ⟨W, hWf, hφW, hc⟩ := hW
  exact ⟨W ⊓ smoothSubC n, Submodule.finiteDimensional_inf_left _ _, ⟨hφW, hφ⟩, inf_le_right,
    fun k hk hkn ψ hψ => ⟨hc k hk hkn ψ hψ.1, (casimir_lin k).1 ψ hψ.2⟩⟩

theorem moderate_add {φ ψ : Fn n}
    (hφ : ∀ h : GL (Fin n) FiniteAdeles, ∃ (C : ℝ) (N : ℕ), ∀ g, ‖φ (g, h)‖ ≤ C * realHeight g ^ N)
    (hψ : ∀ h : GL (Fin n) FiniteAdeles, ∃ (C : ℝ) (N : ℕ), ∀ g, ‖ψ (g, h)‖ ≤ C * realHeight g ^ N)
    (h : GL (Fin n) FiniteAdeles) :
    ∃ (C : ℝ) (N : ℕ), ∀ g, ‖(φ + ψ) (g, h)‖ ≤ C * realHeight g ^ N := by
  obtain ⟨C₁, N₁, h₁⟩ := hφ h
  obtain ⟨C₂, N₂, h₂⟩ := hψ h
  refine ⟨|C₁| + |C₂|, max N₁ N₂, fun g => ?_⟩
  have hg := one_le_realHeight g
  have hp : 0 ≤ realHeight g ^ max N₁ N₂ := pow_nonneg (by linarith) _
  have e1 : realHeight g ^ N₁ ≤ realHeight g ^ max N₁ N₂ := pow_le_pow_right₀ hg (le_max_left _ _)
  have e2 : realHeight g ^ N₂ ≤ realHeight g ^ max N₁ N₂ := pow_le_pow_right₀ hg (le_max_right _ _)
  calc ‖(φ + ψ) (g, h)‖ ≤ ‖φ (g, h)‖ + ‖ψ (g, h)‖ := norm_add_le _ _
    _ ≤ C₁ * realHeight g ^ N₁ + C₂ * realHeight g ^ N₂ := add_le_add (h₁ g) (h₂ g)
    _ ≤ |C₁| * realHeight g ^ max N₁ N₂ + |C₂| * realHeight g ^ max N₁ N₂ :=
        add_le_add (mul_le_mul (le_abs_self _) e1 (pow_nonneg (by linarith) _) (abs_nonneg _))
          (mul_le_mul (le_abs_self _) e2 (pow_nonneg (by linarith) _) (abs_nonneg _))
    _ = (|C₁| + |C₂|) * realHeight g ^ max N₁ N₂ := by ring

theorem _root_.Selberg.IsAutomorphicForm.add {φ ψ : Fn n} (hφ : IsAutomorphicForm φ)
    (hψ : IsAutomorphicForm ψ) : IsAutomorphicForm (φ + ψ) where
  rational γ g := by simp only [Pi.add_apply, hφ.rational, hψ.rational]
  smooth h := by convert (hφ.realSmooth.add hψ.realSmooth) h
  locallyConstant := by
    obtain ⟨U₁, hU₁, h₁⟩ := hφ.locallyConstant
    obtain ⟨U₂, hU₂, h₂⟩ := hψ.locallyConstant
    refine ⟨U₁ ⊓ U₂, hU₁.inter hU₂, fun h hh => ?_⟩
    have e : rightFinite h (φ + ψ) = rightFinite h φ + rightFinite h ψ := rfl
    rw [e, h₁ h hh.1, h₂ h hh.2]
  kFinite := by
    have := hφ.kFinite
    have := hψ.kFinite
    refine Submodule.finiteDimensional_of_le (S₂ :=
      Submodule.span ℂ {ψ' | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ' = rightReal k φ} ⊔
      Submodule.span ℂ {ψ' | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ' = rightReal k ψ}) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩)
      (Submodule.subset_span ⟨k, hk, rfl⟩)
  zFinite := by
    obtain ⟨W₁, hW₁, hφW, hs₁, hc₁⟩ := zFinite_smooth hφ.realSmooth hφ.zFinite
    obtain ⟨W₂, hW₂, hψW, hs₂, hc₂⟩ := zFinite_smooth hψ.realSmooth hψ.zFinite
    refine ⟨W₁ ⊔ W₂, inferInstance, Submodule.add_mem_sup hφW hψW, fun k hk hkn w hw => ?_⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
    rw [(casimir_lin k).2.1 w₁ w₂ (hs₁ hw₁) (hs₂ hw₂)]
    exact Submodule.add_mem_sup (hc₁ k hk hkn w₁ hw₁) (hc₂ k hk hkn w₂ hw₂)
  moderate := moderate_add hφ.moderate hψ.moderate

theorem _root_.Selberg.IsAutomorphicForm.smul {φ : Fn n} (hφ : IsAutomorphicForm φ) (c : ℂ) :
    IsAutomorphicForm (c • φ) where
  rational γ g := by simp only [Pi.smul_apply, hφ.rational]
  smooth h := by convert (hφ.realSmooth.smul c) h
  locallyConstant := by
    obtain ⟨U, hU, h₁⟩ := hφ.locallyConstant
    refine ⟨U, hU, fun h hh => ?_⟩
    have e : rightFinite h (c • φ) = c • rightFinite h φ := rfl
    rw [e, h₁ h hh]
  kFinite := by
    have := hφ.kFinite
    refine Submodule.finiteDimensional_of_le (S₂ :=
      Submodule.span ℂ {ψ' | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ' = rightReal k φ}) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
  zFinite := by
    obtain ⟨W, hW, hφW, hc⟩ := hφ.zFinite
    exact ⟨W, hW, W.smul_mem c hφW, hc⟩
  moderate h := by
    obtain ⟨C, N, hC⟩ := hφ.moderate h
    refine ⟨‖c‖ * C, N, fun g => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)

theorem _root_.Selberg.isAutomorphicForm_zero : IsAutomorphicForm (0 : Fn n) where
  rational _ _ := rfl
  smooth h := by convert (realSmooth_zero (n := n)) h
  locallyConstant := ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ => rfl⟩
  kFinite := by
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, -, rfl⟩
    exact (⊥ : Submodule ℂ (Fn n)).zero_mem
  zFinite := by
    refine ⟨⊥, inferInstance, Submodule.zero_mem _, fun k _ _ ψ hψ => ?_⟩
    rw [Submodule.mem_bot] at hψ ⊢
    subst hψ
    have h := (casimir_lin (n := n) k).2.2 0 0
    rwa [zero_smul, zero_smul] at h
  moderate _ := ⟨0, 0, fun g => by simp⟩

theorem _root_.Selberg.Automorphic.Cusp.IsCuspForm.add {φ ψ : Fn n} (hφA : IsAutomorphicForm φ)
    (hψA : IsAutomorphicForm ψ) (hφ : IsCuspForm φ) (hψ : IsCuspForm ψ) : IsCuspForm (φ + ψ) :=
  fun a ha han => by rw [ct_add (hφA.nice a) (hψA.nice a), hφ a ha han, hψ a ha han, add_zero]

theorem _root_.Selberg.Automorphic.Cusp.IsCuspForm.smul {φ : Fn n} (hφA : IsAutomorphicForm φ)
    (hφ : IsCuspForm φ) (c : ℂ) : IsCuspForm (c • φ) :=
  fun a ha han => by rw [ct_smul (hφA.nice a), hφ a ha han, smul_zero]

theorem _root_.Selberg.Automorphic.Cusp.isCuspForm_zero : IsCuspForm (0 : Fn n) := by
  intro a _ _
  have h := ct_smul ((isAutomorphicForm_zero (n := n)).nice a) 0
  rwa [smul_zero, zero_smul] at h

end Selberg.Automorphic.Reduce
