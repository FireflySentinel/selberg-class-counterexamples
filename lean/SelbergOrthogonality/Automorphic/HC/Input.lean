module

public import SelbergOrthogonality.Automorphic.HC.Real
public import SelbergOrthogonality.Automorphic.Cusp.ConstantTerm
public import SelbergOrthogonality.Automorphic.Cusp.SliceSmooth
public import SelbergOrthogonality.Automorphic.Cusp.CtInv
public import SelbergOrthogonality.Automorphic.Cusp.Intertwine

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

def smPer (n a : ℕ) : Submodule ℂ (Fn n) where
  carrier := {φ | RealSmooth φ ∧ ∀ h, ∃ L, 0 < L ∧ Per a φ h L}
  add_mem' hφ hψ :=
    ⟨hφ.1.add hψ.1, ((hφ.1.nice hφ.2).add (hψ.1.nice hψ.2)).per⟩
  zero_mem' := ⟨realSmooth_zero, (nice_zero a).per⟩
  smul_mem' c _ hφ := ⟨hφ.1.smul c, ((hφ.1.nice hφ.2).smul c).per⟩

theorem smPer_nice {a : ℕ} {φ : Fn n} (hφ : φ ∈ smPer n a) : Nice a φ := hφ.1.nice hφ.2

theorem smPer_lieDeriv {a : ℕ} {φ : Fn n} (hφ : φ ∈ smPer n a) (X : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv X φ ∈ smPer n a :=
  ⟨hφ.1.lieDerivSmooth X, fun h => by
    obtain ⟨L, hL, hP⟩ := hφ.2 h
    exact ⟨L, hL, hP.lieDeriv X⟩⟩

theorem foldr_mem {a : ℕ} : ∀ (l : List (Fn n → Fn n)), (∀ D ∈ l, ∃ X, D = lieDeriv X) →
    ∀ φ ∈ smPer n a, l.foldr (fun D acc => D ∘ acc) id φ ∈ smPer n a
  | [], _, φ, hφ => hφ
  | D :: l, hl, φ, hφ => by
    obtain ⟨X, rfl⟩ := hl D (List.mem_cons_self ..)
    exact smPer_lieDeriv (foldr_mem l (fun D' hD' => hl D' (List.mem_cons_of_mem _ hD')) φ hφ) X

theorem ct_foldr {a : ℕ} : ∀ (l : List (Fn n → Fn n)), (∀ D ∈ l, ∃ X, D = lieDeriv X) →
    ∀ φ ∈ smPer n a, ct a (l.foldr (fun D acc => D ∘ acc) id φ) =
      l.foldr (fun D acc => D ∘ acc) id (ct a φ)
  | [], _, _, _ => rfl
  | D :: l, hl, φ, hφ => by
    obtain ⟨X, rfl⟩ := hl D (List.mem_cons_self ..)
    have hl' : ∀ D' ∈ l, ∃ X, D' = lieDeriv X := fun D' hD' => hl D' (List.mem_cons_of_mem _ hD')
    have hm := foldr_mem l hl' φ hφ
    simp only [List.foldr_cons, Function.comp_apply]
    rw [ct_lieDeriv hm.1 hm.2 X, ct_foldr l hl' φ hφ]

theorem casimir_terms (k : ℕ) (i : Fin k → Fin n) :
    ∀ D ∈ List.ofFn (fun r : Fin k =>
      lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ)) : Fin k → Fn n → Fn n),
      ∃ X, D = lieDeriv X := by
  intro D hD
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hD
  exact ⟨_, rfl⟩

theorem casimir_smPer {a : ℕ} (k : ℕ) {φ : Fn n} (hφ : φ ∈ smPer n a) : casimir k φ ∈ smPer n a :=
  Submodule.sum_mem _ fun i _ => foldr_mem _ (casimir_terms k i) φ hφ

theorem ct_casimir {a : ℕ} (k : ℕ) {φ : Fn n} (hφ : φ ∈ smPer n a) :
    ct a (casimir k φ) = casimir k (ct a φ) := by
  rw [← ctL_apply (smPer_nice (casimir_smPer k hφ))]
  unfold casimir
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ctL_apply (smPer_nice (foldr_mem _ (casimir_terms k i) φ hφ)),
    ct_foldr _ (casimir_terms k i) φ hφ]

end Selberg.Automorphic.HC
