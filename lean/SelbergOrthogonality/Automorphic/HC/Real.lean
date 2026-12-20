module

public import SelbergOrthogonality.Automorphic.HC.Cas
public import SelbergOrthogonality.Automorphic.HC.Extract
public import SelbergOrthogonality.Automorphic.Cusp.Calculus
public import SelbergOrthogonality.Automorphic.Cusp.Unip
public import SelbergOrthogonality.Automorphic.Cusp.Dichotomy

@[expose] public section

noncomputable section

open Finset Filter
open scoped ContDiff Topology

namespace Selberg.Automorphic.HC

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

def NInv (a : ℕ) (φ : Fn n) : Prop :=
  ∀ (y : Idx n → ℝ) (g : AdelicGL n), φ (unip a y * g.1, g.2) = φ g

def SS (n a : ℕ) : Submodule ℂ (Fn n) where
  carrier := {φ | RealSmooth φ ∧ NInv a φ}
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1, fun y g => by
    simp only [Pi.add_apply, hφ.2 y g, hψ.2 y g]⟩
  zero_mem' := ⟨realSmooth_zero, fun _ _ => rfl⟩
  smul_mem' c φ hφ := ⟨hφ.1.smul c, fun y g => by simp only [Pi.smul_apply, hφ.2 y g]⟩

theorem NInv.lieDeriv {a : ℕ} {φ : Fn n} (h : NInv a φ) (X : Matrix (Fin n) (Fin n) ℝ) :
    NInv a (lieDeriv X φ) := by
  intro y g
  simp only [Selberg.lieDeriv]
  congr 1
  funext t
  show φ (unip a y * g.1 * expGL (t • X), g.2) = φ (g.1 * expGL (t • X), g.2)
  rw [mul_assoc]
  exact h y (g.1 * expGL (t • X), g.2)

def Dop (a : ℕ) (i j : Fin n) : Module.End ℂ (SS n a) where
  toFun φ := ⟨lieDeriv (Matrix.single i j (1 : ℝ)) φ, φ.2.1.lieDerivSmooth _, φ.2.2.lieDeriv _⟩
  map_add' φ ψ := Subtype.ext (lieDeriv_add φ.2.1.lieSmooth ψ.2.1.lieSmooth)
  map_smul' c _ := Subtype.ext (lieDeriv_smul _ c _)

theorem Dop_apply (a : ℕ) (i j : Fin n) (φ : SS n a) :
    (Dop a i j φ : Fn n) = lieDeriv (Matrix.single i j (1 : ℝ)) φ := rfl

theorem foldr_eq (a : ℕ) : ∀ (L : List (Fin n × Fin n)) (φ : SS n a),
    (L.map fun p => lieDeriv (Matrix.single p.1 p.2 (1 : ℝ))).foldr (fun D acc => D ∘ acc) id
      (φ : Fn n) = ((L.map fun p => Dop a p.1 p.2).prod φ : Fn n)
  | [], _ => rfl
  | p :: L, φ => by
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, Function.comp_apply,
      Module.End.mul_apply, Dop_apply]
    rw [foldr_eq a L φ]

def blkCas {m : ℕ} (σ : Fin m → Fin n) (k : ℕ) (φ : Fn n) : Fn n :=
  ∑ i : Fin k → Fin m,
    (List.ofFn fun r : Fin k => lieDeriv (Matrix.single (σ (i r)) (σ (i (finRotate k r))) (1 : ℝ))).foldr
      (fun D acc => D ∘ acc) id φ

theorem casimir_eq_blkCas (k : ℕ) (φ : Fn n) : casimir k φ = blkCas id k φ := rfl

theorem blkCas_eq {m : ℕ} (a : ℕ) (σ : Fin m → Fin n) (k : ℕ) (φ : SS n a) :
    blkCas σ (k + 1) φ = ((gtr (fun i j => Dop a (σ i) (σ j)) univ (k + 1)) φ : Fn n) := by
  rw [gtr_eq_sum_cterm, LinearMap.sum_apply, Submodule.coe_sum, blkCas]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (List.ofFn fun r : Fin (k + 1) =>
      lieDeriv (Matrix.single (σ (i r)) (σ (i (finRotate (k + 1) r))) (1 : ℝ))) =
      (List.ofFn fun r : Fin (k + 1) => (σ (i r), σ (i (finRotate (k + 1) r)))).map
        fun p => lieDeriv (Matrix.single p.1 p.2 (1 : ℝ)) := by
    rw [List.map_ofFn]; rfl
  have h2 : cterm (fun i j => Dop a (σ i) (σ j)) (k + 1) i =
      ((List.ofFn fun r : Fin (k + 1) => (σ (i r), σ (i (finRotate (k + 1) r)))).map
        fun p => Dop a p.1 p.2).prod := by
    rw [List.map_ofFn]; rfl
  rw [h1, h2, foldr_eq]

end Selberg.Automorphic.HC
