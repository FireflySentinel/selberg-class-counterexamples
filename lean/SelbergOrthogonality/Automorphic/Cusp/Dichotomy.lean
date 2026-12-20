module

public import SelbergOrthogonality.Automorphic.Cusp.Transport

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def LieSmooth (φ : Fn n) : Prop :=
  ∀ (X : Matrix (Fin n) (Fin n) ℝ) (g : AdelicGL n),
    DifferentiableAt ℝ (fun t : ℝ => φ (g.1 * expGL (t • X), g.2)) 0

theorem lieDeriv_add {X : Matrix (Fin n) (Fin n) ℝ} {φ ψ : Fn n} (hφ : LieSmooth φ)
    (hψ : LieSmooth ψ) : lieDeriv X (φ + ψ) = lieDeriv X φ + lieDeriv X ψ := by
  funext g
  exact deriv_add (hφ X g) (hψ X g)

theorem lieDeriv_smul (X : Matrix (Fin n) (Fin n) ℝ) (a : ℂ) (φ : Fn n) :
    lieDeriv X (a • φ) = a • lieDeriv X φ := by
  funext g
  exact deriv_const_smul_field (f := fun t : ℝ => φ (g.1 * expGL (t • X), g.2)) a

theorem lieDeriv_zero (X : Matrix (Fin n) (Fin n) ℝ) : lieDeriv X (0 : Fn n) = 0 := by
  funext g; simp [lieDeriv]

theorem lieDeriv_sub {X : Matrix (Fin n) (Fin n) ℝ} {φ ψ : Fn n} (hφ : LieSmooth φ)
    (hψ : LieSmooth ψ) : lieDeriv X (φ - ψ) = lieDeriv X φ - lieDeriv X ψ := by
  funext g
  exact deriv_sub (hφ X g) (hψ X g)

structure IrredPair (Z Y : Submodule ℂ (Fn n)) : Prop where
  stableZ : IsStable Z
  stableY : IsStable Y
  lt : Y < Z
  irred : ∀ U : Submodule ℂ (Fn n), IsStable U → Y ≤ U → U ≤ Z → U = Y ∨ U = Z
  smooth : ∀ φ ∈ Z, LieSmooth φ

theorem IrredPair.of_automorphicRep {V W : Submodule ℂ (Fn n)} (h : IsAutomorphicRep V W)
    (hs : ∀ φ ∈ V, LieSmooth φ) : IrredPair V W :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hs⟩

structure Intertwines (c : Fn n →ₗ[ℂ] Fn n) (Z : Submodule ℂ (Fn n)) : Prop where
  fin : ∀ φ ∈ Z, ∀ h, c (rightFinite h φ) = rightFinite h (c φ)
  real : ∀ φ ∈ Z, ∀ k, IsOrthogonal k → c (rightReal k φ) = rightReal k (c φ)
  lie : ∀ φ ∈ Z, ∀ X, c (lieDeriv X φ) = lieDeriv X (c φ)
  smooth : ∀ φ ∈ Z, LieSmooth (c φ)

theorem Intertwines.commutes {c : Fn n →ₗ[ℂ] Fn n} {Z : Submodule ℂ (Fn n)}
    (h : Intertwines c Z) : Commutes c Z := h.fin

theorem stable_inf {Y Z : Submodule ℂ (Fn n)} (hY : IsStable Y) (hZ : IsStable Z) :
    IsStable (Y ⊓ Z) :=
  ⟨fun φ hφ h => ⟨hY.1 φ hφ.1 h, hZ.1 φ hφ.2 h⟩,
    fun φ hφ k hk => ⟨hY.2.1 φ hφ.1 k hk, hZ.2.1 φ hφ.2 k hk⟩,
    fun φ hφ X => ⟨hY.2.2 φ hφ.1 X, hZ.2.2 φ hφ.2 X⟩⟩

theorem stable_sup {Y U Z : Submodule ℂ (Fn n)} (hY : IsStable Y) (hU : IsStable U)
    (hYZ : Y ≤ Z) (hUZ : U ≤ Z) (hs : ∀ φ ∈ Z, LieSmooth φ) : IsStable (Y ⊔ U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ h
    obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hφ
    rw [rightFinite_add]
    exact Submodule.add_mem_sup (hY.1 y hy h) (hU.1 u hu h)
  · intro φ hφ k hk
    obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hφ
    exact Submodule.add_mem_sup (hY.2.1 y hy k hk) (hU.2.1 u hu k hk)
  · intro φ hφ X
    obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hφ
    rw [lieDeriv_add (hs y (hYZ hy)) (hs u (hUZ hu))]
    exact Submodule.add_mem_sup (hY.2.2 y hy X) (hU.2.2 u hu X)

theorem stable_ker {c : Fn n →ₗ[ℂ] Fn n} {Z : Submodule ℂ (Fn n)} (hZ : IsStable Z)
    (hc : Intertwines c Z) : IsStable (Z ⊓ LinearMap.ker c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ h
    refine ⟨hZ.1 φ hφ.1 h, ?_⟩
    show c _ = 0
    rw [hc.fin φ hφ.1 h, LinearMap.mem_ker.mp hφ.2]
    rfl
  · intro φ hφ k hk
    refine ⟨hZ.2.1 φ hφ.1 k hk, ?_⟩
    show c _ = 0
    rw [hc.real φ hφ.1 k hk, LinearMap.mem_ker.mp hφ.2]
    rfl
  · intro φ hφ X
    refine ⟨hZ.2.2 φ hφ.1 X, ?_⟩
    show c _ = 0
    rw [hc.lie φ hφ.1 X, LinearMap.mem_ker.mp hφ.2, lieDeriv_zero]

theorem stable_map {c : Fn n →ₗ[ℂ] Fn n} {Z : Submodule ℂ (Fn n)}
    (hc : Intertwines c Z) {U : Submodule ℂ (Fn n)} (hUZ : U ≤ Z) (hU : IsStable U) :
    IsStable (U.map c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ h
    rw [← hc.fin u (hUZ hu) h]
    exact Submodule.mem_map_of_mem (hU.1 u hu h)
  · rintro _ ⟨u, hu, rfl⟩ k hk
    rw [← hc.real u (hUZ hu) k hk]
    exact Submodule.mem_map_of_mem (hU.2.1 u hu k hk)
  · rintro _ ⟨u, hu, rfl⟩ X
    rw [← hc.lie u (hUZ hu) X]
    exact Submodule.mem_map_of_mem (hU.2.2 u hu X)

theorem stable_comap {c : Fn n →ₗ[ℂ] Fn n} {Z : Submodule ℂ (Fn n)} (hZ : IsStable Z)
    (hc : Intertwines c Z) {U : Submodule ℂ (Fn n)} (hU : IsStable U) :
    IsStable (Z ⊓ U.comap c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ h
    refine ⟨hZ.1 φ hφ.1 h, ?_⟩
    show c _ ∈ U
    rw [hc.fin φ hφ.1 h]
    exact hU.1 _ hφ.2 h
  · intro φ hφ k hk
    refine ⟨hZ.2.1 φ hφ.1 k hk, ?_⟩
    show c _ ∈ U
    rw [hc.real φ hφ.1 k hk]
    exact hU.2.1 _ hφ.2 k hk
  · intro φ hφ X
    refine ⟨hZ.2.2 φ hφ.1 X, ?_⟩
    show c _ ∈ U
    rw [hc.lie φ hφ.1 X]
    exact hU.2.2 _ hφ.2 X

theorem IrredPair.dichotomy {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    {c : Fn n →ₗ[ℂ] Fn n} (hc : Intertwines c Z) :
    (IrredPair (Z ⊓ LinearMap.ker c) (Y ⊓ (Z ⊓ LinearMap.ker c)) ∧
        Z ≤ Y ⊔ (Z ⊓ LinearMap.ker c)) ∨
      (IrredPair (Z.map c) (Y.map c) ∧ ∀ z ∈ Z, c z ∈ Y.map c → z ∈ Y) := by
  have hYZ : Y ≤ Z := hP.lt.le
  set K := Z ⊓ LinearMap.ker c with hKdef
  have hK : IsStable K := stable_ker hP.stableZ hc
  have hKZ : K ≤ Z := inf_le_left
  rcases hP.irred (Y ⊔ K) (stable_sup hP.stableY hK hYZ hKZ hP.smooth) le_sup_left
      (sup_le hYZ hKZ) with h | h
  · right
    have hker : ∀ z ∈ Z, c z ∈ Y.map c → z ∈ Y := by
      intro z hz hcz
      obtain ⟨y, hy, hyz⟩ := hcz
      have hk : z - y ∈ K := ⟨Z.sub_mem hz (hYZ hy), by
        show c (z - y) = 0
        rw [map_sub, hyz, sub_self]⟩
      have : z - y ∈ Y := by
        rw [← h]; exact Submodule.mem_sup_right hk
      simpa using Y.add_mem this hy
    refine ⟨⟨stable_map hc le_rfl hP.stableZ,
      stable_map hc hYZ hP.stableY, ?_, ?_, ?_⟩, hker⟩
    · refine lt_of_le_of_ne (Submodule.map_mono hYZ) ?_
      intro heq
      obtain ⟨z, hz, hzY⟩ := IsConcreteLE.exists_of_lt hP.lt
      exact hzY (hker z hz (heq ▸ Submodule.mem_map_of_mem hz))
    · intro U hU hYU hUZ
      rcases hP.irred (Z ⊓ U.comap c) (stable_comap hP.stableZ hc hU)
          (le_inf hYZ fun y hy => hYU (Submodule.mem_map_of_mem hy)) inf_le_left with h' | h'
      · left
        refine le_antisymm ?_ hYU
        intro u hu
        obtain ⟨z, hz, rfl⟩ := hUZ hu
        have : z ∈ Z ⊓ U.comap c := ⟨hz, hu⟩
        rw [h'] at this
        exact Submodule.mem_map_of_mem this
      · right
        refine le_antisymm hUZ ?_
        rintro _ ⟨z, hz, rfl⟩
        have : z ∈ Z ⊓ U.comap c := by rw [h']; exact hz
        exact this.2
    · rintro _ ⟨z, hz, rfl⟩
      exact hc.smooth z hz
  · left
    have hcov : Z ≤ Y ⊔ K := h.ge
    refine ⟨⟨hK, stable_inf hP.stableY hK, ?_, ?_, fun φ hφ => hP.smooth φ hφ.1⟩, hcov⟩
    · refine lt_of_le_of_ne inf_le_right ?_
      intro heq
      have : Y ⊔ K = Y := by
        refine le_antisymm (sup_le le_rfl ?_) le_sup_left
        rw [← heq]; exact inf_le_left
      exact hP.lt.ne (this ▸ h)
    · intro U hU hYU hUK
      rcases hP.irred (Y ⊔ U) (stable_sup hP.stableY hU hYZ (hUK.trans hKZ) hP.smooth)
          le_sup_left (sup_le hYZ (hUK.trans hKZ)) with h' | h'
      · left
        exact le_antisymm (le_inf (h' ▸ le_sup_right) hUK) hYU
      · right
        refine le_antisymm hUK ?_
        intro z hz
        have hzZ : z ∈ Z := hKZ hz
        rw [← h'] at hzZ
        obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hzZ
        have hyK : y ∈ K := by
          have : y = (y + u) - u := by abel
          rw [this]; exact K.sub_mem hz (hUK hu)
        exact U.add_mem (hYU ⟨hy, hyK⟩) hu

end Selberg.Automorphic.Cusp
