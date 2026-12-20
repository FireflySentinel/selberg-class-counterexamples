module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import SelbergDefinitions.Positive.Bump

@[expose] public section

noncomputable section
open Real Set Finset Filter Topology
open scoped Matrix

namespace Selberg.Positive

def ex88 : ℝ := 22/25

def Xs (L : ℝ) : ℕ → ℝ
  | 0 => L
  | i + 1 => Xs L i + Xs L i ^ ex88

def Hs (L : ℝ) (i : ℕ) : ℝ := Xs L i ^ ex88

def idx (L x : ℝ) : ℕ :=
  if 1 ≤ L then sInf {i : ℕ | x < Xs L (i + 1)} else 0

def primesIn (L : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈Xs L i⌉₊ ⌈Xs L (i + 1)⌉₊).filter Nat.Prime

def vv (L : ℝ) (i : ℕ) (x : ℝ) : ℝ := (x - Xs L i) / Hs L i

def Gm (L : ℝ) (i : ℕ) : Matrix (Fin JJ) (Fin JJ) ℝ :=
  Matrix.of fun r r' => ∑ p ∈ primesIn L i, vv L i p ^ ((r : ℕ) + r')

def zm (L : ℝ) (i : ℕ) (g : ℝ → ℝ) : Fin JJ → ℝ := fun r => ∑ p ∈ primesIn L i, vv L i p ^ (r : ℕ) * g p

def Dz (L : ℝ) (i : ℕ) (z : Fin JJ → ℝ) (x : ℝ) : ℝ := ∑ r, ((Gm L i)⁻¹ *ᵥ z) r * vv L i x ^ (r : ℕ)

def Hil : Matrix (Fin JJ) (Fin JJ) ℝ := momentMatrix (fun _ => 1) JJ

def InvBound (ε C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ M : Matrix (Fin JJ) (Fin JJ) ℝ, (∀ i j, |M i j - Hil i j| < ε) →
    M.det ≠ 0 ∧ ∀ i j, |M⁻¹ i j| ≤ C

def epsH : ℝ := Classical.epsilon fun ε => 0 < ε ∧ ∃ C, InvBound ε C

def CH : ℝ := Classical.epsilon (InvBound epsH)

def Good (L : ℝ) (i : ℕ) : Prop :=
  ∀ r r' : Fin JJ, |Real.log (Xs L i) / Hs L i * Gm L i r r' - Hil r r'| < epsH

def cD : ℝ := 1 + (JJ:ℝ) ^ 2 * CH * (1 + epsH)

end Selberg.Positive
