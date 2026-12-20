module

public import SelbergDefinitions.RadialEuler.JointFixed.Defs
public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main
public import SelbergOrthogonality.RadialEuler.JointSpace
public import SelbergOrthogonality.RadialEuler.WeightedSolve
public import SelbergOrthogonality.Radial.GridLemma
public import SelbergOrthogonality.Radial.Linear
public import SelbergOrthogonality.Radial.CellGeom
public import SelbergOrthogonality.Radial.Strip.Joint
public import SelbergOrthogonality.Radial.Strip.Grid
public import SelbergOrthogonality.Factorization.Basic

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset
open scoped Classical

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

def jS {d b : ℝ} (gp : GridParams d b) (hd : 1 ≤ d) {Q : ℝ} (hQ : 0 < Q) (h2 : 2 ≤ pstar Q)
    (hinit : InitAdm gp.D (pstar Q)) (hlev : LevelAdm gp.D (pstar Q)) :
    Scheme d Q gp.D.k (Idx gp.D (pstar Q)) :=
  gscheme gp.D (pstar Q) hd hQ (by have := gp.D.two_le; omega) h2 hinit hlev

def gDen (d cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (Sr : ℝ) (dd : ℤ → ℝ) (r : ℝ) :
    ℝ :=
  if 0 ≤ r then Sr * (gTilde (d / 2) cW ϑ k₀ ys r + hPacket (d / 2) cW ϑ dd r) else 0

def bndP (b cW ϑ Q : ℝ) (n : ℕ) : ℝ := Q ^ (-(b / 8)) * wDecay cW ϑ n

def capT (κ η C₂ Q : ℝ) (i : ℕ) : ℝ := C₂ * Q ^ (-κ) * (2 ^ i : ℝ) ^ (1 / 2 - η)

def kJ (b cW ϑ Q κ η C₂ : ℝ) : Set (ℕ ⊕ ℤ → ℝ) :=
  jointK (goodP Q) (bndP b cW ϑ Q) rngT (capT κ η C₂ Q)

def xb (x : ℕ ⊕ ℤ → ℝ) (n : ℕ) : ℝ := x (.inl n)

def xd (x : ℕ ⊕ ℤ → ℝ) (j : ℤ) : ℝ := x (.inr j)

def tDy (j : ℤ) : ℕ := Nat.log 2 (1 + |j|).toNat

section State

variable (U : Setup) (ξ : ℝ) {Q : ℝ} {ι : Type*} (σ : Scheme U.d Q U.gp.D.k ι) (x : ℕ ⊕ ℤ → ℝ)

def Setup.hp (x : ℕ ⊕ ℤ → ℝ) : ℝ → ℝ := hPacket (U.d / 2) U.cW U.ϑ (xd x)

def Setup.G (Q : ℝ) (x : ℕ ⊕ ℤ → ℝ) : ℝ → ℝ :=
  gDen U.d U.cW U.ϑ U.k₀ U.ys (sR U.b Q) (xd x)

def Setup.f : ℝ → ℝ := solJ σ ξ (U.G Q x) (cMeas (xb x))

def Setup.gL : ℝ → ℝ := fun s => -(U.f ξ σ x s + U.G Q x s)

def Setup.bNew (p : ℕ) : ℝ :=
  if goodP Q p then σ.Dr (fun s => U.f ξ σ x s + U.G Q x s) (fun n => -cMeas (xb x) n) p else 0

def Setup.a0 : ℕ → ℂ := Radial.a0 U.gp.D (i0 Q) U.d Q (U.gL ξ σ x) (cMeas (xb x))

def Setup.v0 : ℝ → ℂ := Radial.v0 (i0 Q) U.d Q (U.gL ξ σ x)

def Setup.ba : ℕ → Fin (U.gp.D.M + 1) → ℕ → ℂ :=
  Radial.ba U.gp.D (i0 Q) U.d Q (U.gL ξ σ x) (cMeas (xb x))

def Setup.bv : ℕ → Fin (U.gp.D.M + 1) → ℝ → ℂ := Radial.bv U.gp.D (i0 Q) U.d Q (U.gL ξ σ x)

def Setup.blk (i : ℕ) (l : Fin (U.gp.D.M + 1)) (s : ℂ) : ℂ :=
  blockE (2 ^ i) (U.ba ξ σ x i l) (U.bv ξ σ x i l) s

def Setup.dNew (j : ℤ) : ℝ :=
  16 * ∑ il ∈ incl U.gp.D U.gp.η0 (i0 Q) (tDy j),
    max 0 (excessU Q U.d U.cW U.ϑ U.b (U.blk ξ σ x il.1 il.2) j -
      thT (cOne U.gp.D U.gp.η0) (tDy j))

def Setup.Φ : ℕ ⊕ ℤ → ℝ
  | .inl p => U.bNew ξ σ x p
  | .inr j => U.dNew ξ σ x j

def Setup.InputOK (Q : ℝ) (x : ℕ ⊕ ℤ → ℝ) : Prop :=
  (∀ n, ¬ goodP Q n → xb x n = 0) ∧ (∀ n, |xb x n| ≤ bndP U.b U.cW U.ϑ Q n) ∧
    (∀ j, xd x (-j) = xd x j) ∧ (∀ j, 0 ≤ xd x j) ∧
    Summable (fun j : ℤ => |xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) ∧
    WBound ξ 1 (U.hp x)

def Setup.SolOK : Prop :=
  Continuous (U.f ξ σ x) ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ξ * |U.f ξ σ x t| ≤ sR U.b Q

end State

def lvOf {d b : ℝ} (gp : GridParams d b) : JointLevels where
  L := gp.D.M + 1
  u l := gp.D.u l
  rho l := min 1 (gp.c1 * gp.D.u l)
  k := gp.D.k
  eta0 := gp.η0
  c1 := gp.c1
  u0 := gp.D.u 0
  delta0 := gp.δ

def jData (U : Setup) (ξ : ℝ) {Q : ℝ} {ι : Type*} (σ : Scheme U.d Q U.gp.D.k ι)
    (x : ℕ ⊕ ℤ → ℝ) : JointData (lvOf U.gp).L where
  F := bCoef (xb x)
  Λ := Lnu U.d Q (0, fun n => (bCoef (xb x) n).re)
  g s := Lnu U.d Q (0, fun n => (bCoef (xb x) n).re) s *
    ((Q * Real.pi ^ (-(U.d / 2)) : ℝ) : ℂ) ^ (-s) * (Complex.Gamma ((U.d / 2 : ℝ) * s))⁻¹
  k₀ := U.k₀
  ys := U.ys
  dd := xd x
  i₀ := i0 Q
  a₀ := U.a0 ξ σ x
  v₀ := U.v0 ξ σ x
  ba := U.ba ξ σ x
  bv := U.bv ξ σ x

def InnerOK (U : Setup) (ξ : ℝ) {Q : ℝ} {ι : Type*} (σ : Scheme U.d Q U.gp.D.k ι) : Prop :=
  (∀ x, U.InputOK ξ Q x →
    (∀ t, U.f ξ σ x t = jker U.d (rad U.d Q 1 * t) + σ.T (U.gL ξ σ x) (cMeas (xb x)) t) ∧
    (∃ (N : ι → ℝ → ℝ) (γ : ℝ → ℝ), σ.Dom ξ N γ (U.gL ξ σ x) (cMeas (xb x))) ∧
    U.SolOK ξ σ x ∧
    ∀ p, goodP Q p →
      |σ.Dr (fun s => U.f ξ σ x s + U.G Q x s) (fun n => -cMeas (xb x) n) p| ≤
        bndP U.b U.cW U.ϑ Q p) ∧
  ∃ KL : ℝ, ∀ x x', U.InputOK ξ Q x → U.InputOK ξ Q x' → ∀ δ ε : ℝ,
    (∀ t, 0 ≤ t → (1 + t) ^ ξ * |U.hp x t - U.hp x' t| ≤ δ) →
    (∀ n : ℕ, |cMeas (xb x) n - cMeas (xb x') n| ≤ ε * (n : ℝ) ^ ξ) →
    ∀ t, 0 ≤ t → (1 + t) ^ ξ * |U.f ξ σ x t - U.f ξ σ x' t| ≤ KL * (δ + ε)

def BlockSpec (b : ℝ) (lv : JointLevels) (K : ℝ → ℝ) (Q : ℝ) (X : JointData lv.L) : Prop :=
  ((∀ n, ‖X.a₀ n‖ ≤ K 0 * Q ^ (-(b / 4)) * Real.log (2 ^ X.i₀)) ∧
    (∀ y, ‖X.v₀ y‖ ≤ K 0 * Q ^ (-(b / 4))) ∧ Measurable X.v₀) ∧
  (∀ i l, X.i₀ ≤ i →
    (((Finset.Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => X.ba i l n ≠ 0).card : ℝ) ≤
        K 0 * (2 ^ i : ℝ) ^ lv.rho l ∧
      volume.real ({y | X.bv i l y ≠ 0} ∩ Set.Icc (2 ^ i : ℝ) (2 * 2 ^ i)) ≤
        K 0 * (2 ^ i : ℝ) ^ lv.rho l) ∧
  (∀ i l, X.i₀ ≤ i →
    (∀ n, ‖X.ba i l n‖ ≤ K 0 * Q ^ (-(b / 4)) * Real.log (2 * 2 ^ i)) ∧
      (∀ y, ‖X.bv i l y‖ ≤ K 0 * Q ^ (-(b / 4))) ∧ Measurable (X.bv i l)) ∧
  (∀ σ₁ : ℝ, 0 < σ₁ → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 - σ₁ →
    ‖eZero X.i₀ X.a₀ X.v₀ s‖ ≤ K σ₁ * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ (1 - s.re)) ∧
  ∀ σ₁ : ℝ, 0 < σ₁ → ∀ i l, X.i₀ ≤ i → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 - σ₁ →
    ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ ≤
      K σ₁ * Q ^ (-(b / 4)) * (2 ^ i : ℝ) ^ (lv.rho l - s.re) *
        min 1 (((2 + |s.im|) * (2 ^ i : ℝ) ^ (-lv.u l)) ^ lv.k)

end Selberg.RadialEuler
