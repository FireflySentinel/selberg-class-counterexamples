module

public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

abbrev Fn (n : ℕ) := AdelicGL n → ℂ

theorem rightFinite_add (h : GL (Fin n) FiniteAdeles) (φ ψ : Fn n) :
    rightFinite h (φ + ψ) = rightFinite h φ + rightFinite h ψ := rfl

theorem rightFinite_sub (h : GL (Fin n) FiniteAdeles) (φ ψ : Fn n) :
    rightFinite h (φ - ψ) = rightFinite h φ - rightFinite h ψ := rfl

theorem rightFinite_smul (h : GL (Fin n) FiniteAdeles) (c : ℂ) (φ : Fn n) :
    rightFinite h (c • φ) = c • rightFinite h φ := rfl

theorem rightFinite_zero (h : GL (Fin n) FiniteAdeles) : rightFinite h (0 : Fn n) = 0 := rfl

theorem rightFinite_one (φ : Fn n) : rightFinite 1 φ = φ := by
  funext g; simp [rightFinite]

theorem rightFinite_rightFinite (h₁ h₂ : GL (Fin n) FiniteAdeles) (φ : Fn n) :
    rightFinite h₁ (rightFinite h₂ φ) = rightFinite (h₁ * h₂) φ := by
  funext g; simp [rightFinite, mul_assoc]

def rightFiniteL (h : GL (Fin n) FiniteAdeles) : Fn n →ₗ[ℂ] Fn n where
  toFun := rightFinite h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rightFinite_sum {ι : Type*} (s : Finset ι) (h : GL (Fin n) FiniteAdeles) (φ : ι → Fn n) :
    rightFinite h (∑ i ∈ s, φ i) = ∑ i ∈ s, rightFinite h (φ i) :=
  map_sum (rightFiniteL h) φ s

def FinStable (Z : Submodule ℂ (Fn n)) : Prop := ∀ φ ∈ Z, ∀ h, rightFinite h φ ∈ Z

def Commutes (c : Fn n →ₗ[ℂ] Fn n) (Z : Submodule ℂ (Fn n)) : Prop :=
  ∀ φ ∈ Z, ∀ h, c (rightFinite h φ) = rightFinite h (c φ)

theorem invariantModulo_mono {Y Y' : Submodule ℂ (Fn n)} (hY : Y ≤ Y')
    {S : Set (GL (Fin n) FiniteAdeles)} {φ : Fn n} (h : InvariantModulo Y S φ) :
    InvariantModulo Y' S φ := fun κ hκ => hY (h κ hκ)

theorem unramifiedAt_map {c : Fn n →ₗ[ℂ] Fn n} {Z Y : Submodule ℂ (Fn n)}
    (hc : Commutes c Z) (hker : ∀ z ∈ Z, c z ∈ Y.map c → z ∈ Y) {p : ℕ}
    (h : UnramifiedAt Z Y p) : UnramifiedAt (Z.map c) (Y.map c) p := by
  intro v hv
  obtain ⟨φ, hφZ, hφY, hinv⟩ := h v hv
  refine ⟨c φ, Submodule.mem_map_of_mem hφZ, fun hm => hφY (hker φ hφZ hm), ?_⟩
  intro κ hκ
  rw [← hc φ hφZ κ, ← map_sub]
  exact Submodule.mem_map_of_mem (hinv κ hκ)

theorem satakeAt_map {c : Fn n →ₗ[ℂ] Fn n} {Z Y : Submodule ℂ (Fn n)} (hZ : FinStable Z)
    (hc : Commutes c Z) (hker : ∀ z ∈ Z, c z ∈ Y.map c → z ∈ Y) {p : ℕ} {β : Fin n → ℂ}
    (h : SatakeAt Z Y p β) : SatakeAt (Z.map c) (Y.map c) p β := by
  refine ⟨unramifiedAt_map hc hker h.1, ?_⟩
  intro v hv ψ hψ hinv k hk1 hk2 R hR
  obtain ⟨z, hz, rfl⟩ := hψ
  have hzinv : InvariantModulo Y (localMaximalCompact v) z := by
    intro κ hκ
    have h1 : rightFinite κ z - z ∈ Z := Z.sub_mem (hZ z hz κ) hz
    refine hker _ h1 ?_
    rw [map_sub, hc z hz κ]
    exact hinv κ hκ
  have h2 := h.2 v hv z hz hzinv k hk1 hk2 R hR
  have h3 := Submodule.mem_map_of_mem (f := c) h2
  rw [map_sub, map_smul, map_sum] at h3
  rwa [Finset.sum_congr rfl fun r _ => hc z hz r] at h3

theorem unramifiedAt_restrict {Z Z' Y : Submodule ℂ (Fn n)} (hY : FinStable Y)
    (hZ' : FinStable Z') (hcov : Z ≤ Y ⊔ Z') {p : ℕ}
    (h : UnramifiedAt Z Y p) : UnramifiedAt Z' (Y ⊓ Z') p := by
  intro v hv
  obtain ⟨φ, hφZ, hφY, hinv⟩ := h v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hcov hφZ)
  refine ⟨z, hz, fun hm => hφY (Y.add_mem hy hm.1), ?_⟩
  intro κ hκ
  refine ⟨?_, Z'.sub_mem (hZ' z hz κ) hz⟩
  have e : rightFinite κ z - z = (rightFinite κ (y + z) - (y + z)) - (rightFinite κ y - y) := by
    rw [rightFinite_add]; abel
  rw [e]
  exact Y.sub_mem (hinv κ hκ) (Y.sub_mem (hY y hy κ) hy)

theorem satakeAt_restrict {Z Z' Y : Submodule ℂ (Fn n)} (hY : FinStable Y)
    (hZ' : FinStable Z') (hZ'Z : Z' ≤ Z) (hcov : Z ≤ Y ⊔ Z') {p : ℕ} {β : Fin n → ℂ}
    (h : SatakeAt Z Y p β) : SatakeAt Z' (Y ⊓ Z') p β := by
  refine ⟨unramifiedAt_restrict hY hZ' hcov h.1, ?_⟩
  intro v hv ψ hψ hinv k hk1 hk2 R hR
  have h2 := h.2 v hv ψ (hZ'Z hψ) (invariantModulo_mono inf_le_left hinv) k hk1 hk2 R hR
  refine ⟨h2, Z'.sub_mem (Z'.sum_mem fun r _ => hZ' ψ hψ r) (Z'.smul_mem _ hψ)⟩

end Selberg.Automorphic.Cusp
