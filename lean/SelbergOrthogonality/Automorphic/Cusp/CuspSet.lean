module

public import SelbergOrthogonality.Automorphic.Cusp.SatakeNorm

@[expose] public section

noncomputable section

open Finset Filter

namespace Selberg.Automorphic.Cusp

open Selberg

def CuspSet (n : ℕ) : Set (ℕ → Multiset ℂ) :=
  {σ | 1 ≤ n ∧ (∃ V W : Submodule ℂ (Fn n), IsAutomorphicRep V W ∧ (∀ φ ∈ V, IsCuspForm φ) ∧
      ∃ s : ℂ, ∀ᶠ p in atTop, p.Prime →
        ∃ β : Fin n → ℂ, SatakeAt V W p β ∧ σ p = (univ.val.map β).map (· * (p : ℂ) ^ s)) ∧
    ∀ᶠ p in atTop, p.Prime → ‖(σ p).prod‖ = 1}

theorem prod_map_mul_const (m : Multiset ℂ) (c : ℂ) :
    (m.map (· * c)).prod = m.prod * c ^ Multiset.card m := by
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate]

theorem map_mul_map_mul (m : Multiset ℂ) (a b : ℂ) :
    (m.map (· * a)).map (· * b) = m.map (· * (a * b)) := by
  rw [Multiset.map_map]
  congr 1
  funext x
  simp [mul_assoc]

theorem cpow_mul_cpow_of_prime {p : ℕ} (hp : p.Prime) (s t : ℂ) :
    (p : ℂ) ^ s * (p : ℂ) ^ t = (p : ℂ) ^ (s + t) :=
  (Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)).symm

theorem cusp_branch {n : ℕ} (hn : 1 ≤ n) {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    (hZ : ∀ φ ∈ Z, IsAutomorphicForm φ) (hc : ∀ φ ∈ Z, IsCuspForm φ) {S : ℕ → Multiset ℂ}
    (hS : ∀ᶠ p in atTop, p.Prime → ∃ β : Fin n → ℂ, univ.val.map β = S p ∧ SatakeAt Z Y p β) :
    ∃ σ ∈ CuspSet n, ∃ s : ℂ, ∀ᶠ p in atTop, p.Prime → S p = (σ p).map (· * (p : ℂ) ^ (-s)) := by
  obtain ⟨c, hcn⟩ := hP.satake_norm hZ hn
  set s₀ : ℂ := ((-c / n : ℝ) : ℂ)
  refine ⟨fun p => (S p).map (· * (p : ℂ) ^ s₀), ⟨hn, ⟨Z, Y,
    ⟨hZ, hP.stableZ, hP.stableY, hP.lt, hP.irred⟩, hc, s₀, ?_⟩, ?_⟩, s₀, ?_⟩
  · filter_upwards [hS] with p hp hpr
    obtain ⟨β, e, hβ⟩ := hp hpr
    exact ⟨β, hβ, by rw [e]⟩
  · filter_upwards [hS] with p hp hpr
    obtain ⟨β, e, hβ⟩ := hp hpr
    have hcard : Multiset.card (S p) = n := by rw [← e]; simp
    rw [prod_map_mul_const, norm_mul, norm_pow, ← e, hcn p hpr β hβ, e, hcard,
      Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.ofReal_re, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_add (by exact_mod_cast hpr.pos)]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [show c + -c / n * n = 0 by field_simp; ring, Real.rpow_zero]
  · filter_upwards with p hpr
    rw [map_mul_map_mul, cpow_mul_cpow_of_prime hpr, add_neg_cancel, Complex.cpow_zero]
    simp

end Selberg.Automorphic.Cusp
