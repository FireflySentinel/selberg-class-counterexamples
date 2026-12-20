module

public import SelbergDefinitions.Artin.LocalTypes
public import SelbergDefinitions.Reflection.Setup

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Selberg.Artin
open Prescription

structure Types (d : ℕ) where
  Zs : List (List ℂ)
  Zf : ℕ → List ℂ
  B : ℕ → Multiset ℂ
  mem : ∀ p, Zf p ∈ Zs
  norm_lt : ∀ Z ∈ Zs, ∀ z ∈ Z, ‖z‖ < 1
  len : ∀ Z ∈ Zs, Z.length + 5 ≤ d
  conj_perm : ∀ Z ∈ Zs, (Z.map (starRingEnd ℂ)).Perm Z
  B_card : ∀ p, Multiset.card (B p) ≤ 2
  B_norm : ∀ p, ∀ b ∈ B p, ‖b‖ ≤ 1
  B_conj : ∀ p, (B p).map (starRingEnd ℂ) = B p
  psum_eq : ∀ p, p.Prime → ∀ k, 1 ≤ k → k ≤ 3 → psum (Zf p) k = ((B p).map fun b => b ^ k).sum

namespace Types
variable {d : ℕ} (T : Types d)

def n (p : ℕ) : ℕ := d - (T.Zf p).length - 1

def ε (d : ℕ) : ℂ := (-1) ^ d

def Q (p : ℕ) (t : ℝ) : ℂ[X] := bQ (T.n p) (ε d) ((t : ℂ) :: T.Zf p)

def S (p k : ℕ) (t : ℝ) : ℂ := recipPowerSum (T.Q p t) k

def bpow (p k : ℕ) : ℂ := ((T.B p).map fun b => b ^ k).sum

def CLval : ℝ :=
  (d + 2 : ℝ) + (2 * d + 3 : ℝ) +
    (T.Zs.map fun Z => bK (d - Z.length - 1) (ε d) Z).sum * (2 ^ d + 1)

end Types
end Selberg.Artin
