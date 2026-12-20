module

public import SelbergDefinitions.RadialEuler.CostBlock
public import SelbergDefinitions.RadialEuler.Gtilde
public import SelbergDefinitions.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Complex Finset MeasureTheory
open scoped Classical

namespace Selberg.RadialEuler

def cFac (d Q : ℝ) (s : ℂ) : ℂ :=
  ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s * Complex.Gamma ((d / 2 : ℝ) * s)

def xFac (d Q : ℝ) (s : ℂ) : ℂ := cFac d Q (1 - s) / cFac d Q s

def sConst (b Q : ℝ) : ℂ := ((Q ^ (1 - b / 4) : ℝ) : ℂ)

def eZero (i₀ : ℕ) (a : ℕ → ℂ) (v : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 (2 ^ i₀), a n * (n : ℂ) ^ (-s) + ∫ y in (0 : ℝ)..(2 ^ i₀ : ℝ), v y * (y : ℂ) ^ (-s)

def eFull {L : ℕ} (i₀ : ℕ) (a₀ : ℕ → ℂ) (v₀ : ℝ → ℂ) (ba : ℕ → Fin L → ℕ → ℂ)
    (bv : ℕ → Fin L → ℝ → ℂ) (s : ℂ) : ℂ :=
  1 + eZero i₀ a₀ v₀ s +
    ∑' i : ℕ, if i₀ ≤ i then ∑ l : Fin L, blockE (2 ^ i) (ba i l) (bv i l) s else 0

structure JointLevels where
  L : ℕ
  u : Fin L → ℝ
  rho : Fin L → ℝ
  k : ℕ
  eta0 : ℝ
  c1 : ℝ
  u0 : ℝ
  delta0 : ℝ

structure LevelProps (d b : ℝ) (lv : JointLevels) : Prop where
  u_ge : ∀ l, lv.u0 ≤ lv.u l
  u_lt : ∀ l, lv.u l < 1
  u0_range : 2 / 5 ≤ lv.u0 ∧ lv.u0 < 1 / 2
  c1_gt : 1 < lv.c1
  rho_eq : ∀ l, lv.rho l = min 1 (lv.c1 * lv.u l)
  eta0_pos : 0 < lv.eta0
  delta0_pos : 0 < lv.delta0
  margin1 : (1 + lv.eta0) * lv.c1 / d < 1 / 2
  margin2 : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    -(d / 2) + v / 2 + (1 + lv.eta0) * ((1 - 2 * v / d) / (2 * lv.u0) + lv.c1 / 2) < 0
  grid : ∀ l, ∀ x : ℝ, b - lv.delta0 ≤ x → x ≤ 1 - b + lv.delta0 →
    1 - d * (1 - x) + (1 + lv.eta0) * (1 + lv.rho l - 2 * x) / lv.u l < 1 / 2
  k_large : (1 + lv.eta0) / lv.u0 + 3 < lv.k * lv.eta0

structure JointData (L : ℕ) where
  F : ArithmeticFunction ℂ
  Λ : ℂ → ℂ
  g : ℂ → ℂ
  k₀ : ℕ
  ys : ℕ → ℕ → Fin 2 → ℕ → ℝ
  dd : ℤ → ℝ
  i₀ : ℕ
  a₀ : ℕ → ℂ
  v₀ : ℝ → ℂ
  ba : ℕ → Fin L → ℕ → ℂ
  bv : ℕ → Fin L → ℝ → ℂ

structure JointSpec (d b cW ϑ Q κ η C₂ Cls : ℝ) (K : ℝ → ℝ) (lv : JointLevels) (X : JointData lv.L) :
    Prop where
  selberg : SelbergClass X.F ∧ IsEntire X.F ∧ HasDegree X.F d ∧ OurFE d Q X.F X.Λ ∧
    RealCoeff X.F ∧ CompletelyMultiplicative X.F
  lfun : Differentiable ℂ X.g ∧ (∀ s : ℂ, 1 < s.re → LSeriesHasSum X.F s (X.g s)) ∧
    ∀ s : ℂ, 0 < s.re → X.Λ s = cFac d Q s * X.g s
  coeff_prime : ∀ p : ℕ, p.Prime → ‖X.F p‖ ≤ Q ^ (-(b / 8)) * wDecay cW ϑ p
  coeff_le : ∀ n : ℕ, 2 ≤ n → ‖X.F n‖ ≤ Q ^ (-(b / 8))
  no_zero : ∀ s : ℂ, b ≤ s.re → s.re ≤ 1 - b → X.Λ s ≠ 0
  critical : ∀ t : ℝ, (X.Λ (1 / 2 + t * I)).im = 0 ∧ 0 < (X.Λ (1 / 2 + t * I)).re
  decomp : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    X.g s = sConst b Q * mMain Q (d / 2) cW ϑ s *
        (1 + zZero (d / 2) cW ϑ X.k₀ X.ys s + zPacket X.dd s) +
      eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s + xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s)
  heights_mem : ∀ k j u g, Chosen X.k₀ k j u → X.ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g)
  heights_iso : ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ k j g, X.k₀ ≤ k → 1 ≤ j →
    j < mScale k →
      (((range (uCount k j)).filter fun u => ¬ Isolated X.ys X.k₀ k j g u).card : ℝ) ≤
        ε k * uCount k j
  heights_ls : ∀ k j g, X.k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ i : ℕ, 2 ^ i ≤ scaleR k →
    ∀ c : ℕ → ℂ,
      ∑ u ∈ range (uCount k j),
          ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((X.ys k j g u : ℂ) * I))‖ ^ 2 ≤
        Cls * (uCount k j + 2 ^ i * Real.log (scaleR k)) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2
  dd_symm : ∀ j, X.dd (-j) = X.dd j
  dd_nonneg : ∀ j, 0 ≤ X.dd j
  sumd : ∀ i : ℕ, ∑ j ∈ dyadicRange (2 ^ i), X.dd j ≤ C₂ * Q ^ (-κ) * (2 ^ i : ℝ) ^ (1 / 2 - η)
  pstar : X.i₀ = ⌊(4 / 5) * Real.logb 2 Q⌋₊
  atoms_initial : X.a₀ 1 = 0 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ X.i₀ → X.a₀ n = X.F n
  atoms_blocks : ∀ i : ℕ, X.i₀ ≤ i → ∀ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ∑ l, X.ba i l n = X.F n
  initial_bound : (∀ n, ‖X.a₀ n‖ ≤ K 0 * Q ^ (-(b / 4)) * Real.log (2 ^ X.i₀)) ∧
    (∀ y, ‖X.v₀ y‖ ≤ K 0 * Q ^ (-(b / 4))) ∧ Measurable X.v₀
  block_support : ∀ i l, X.i₀ ≤ i →
    (((Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => X.ba i l n ≠ 0).card : ℝ) ≤
        K 0 * (2 ^ i : ℝ) ^ lv.rho l ∧
      volume.real ({y | X.bv i l y ≠ 0} ∩ Set.Icc (2 ^ i : ℝ) (2 * 2 ^ i)) ≤
        K 0 * (2 ^ i : ℝ) ^ lv.rho l
  block_bound : ∀ i l, X.i₀ ≤ i →
    (∀ n, ‖X.ba i l n‖ ≤ K 0 * Q ^ (-(b / 4)) * Real.log (2 * 2 ^ i)) ∧
      (∀ y, ‖X.bv i l y‖ ≤ K 0 * Q ^ (-(b / 4))) ∧ Measurable (X.bv i l)
  efirst : ∀ σ₁ : ℝ, 0 < σ₁ → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 - σ₁ →
    ‖eZero X.i₀ X.a₀ X.v₀ s‖ ≤ K σ₁ * Q ^ (-(b / 4)) * (2 ^ X.i₀ : ℝ) ^ (1 - s.re)
  etail : ∀ σ₁ : ℝ, 0 < σ₁ → ∀ i l, X.i₀ ≤ i → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 - σ₁ →
    ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ ≤
      K σ₁ * Q ^ (-(b / 4)) * (2 ^ i : ℝ) ^ (lv.rho l - s.re) *
        min 1 (((2 + |s.im|) * (2 ^ i : ℝ) ^ (-lv.u l)) ^ lv.k)

end Selberg.RadialEuler
