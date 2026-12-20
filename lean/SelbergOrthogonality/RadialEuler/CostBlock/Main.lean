module

public import SelbergOrthogonality.RadialEuler.CostBlock.Cont
public import SelbergOrthogonality.RadialEuler.CostBlock.Long
public import SelbergOrthogonality.RadialEuler.CostBlock.Pointwise
public import SelbergOrthogonality.RadialEuler.CostBlock.Sum

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Finset

namespace Selberg.RadialEuler.CostBlock

theorem psi_sq_le {Q T P d b : ℝ} (hQ : 1 ≤ Q) (hT : 0 < T) (hP : 0 < P) (hb : b ≤ 1 / 2) :
    (Q ^ (b - 1) * T ^ (1 / 2 - d / 2 * (1 - b)) * P ^ (-b) +
        Q ^ (-b) * T ^ (1 / 2 - d / 2 * b) * P ^ (-(1 - b))) ^ 2 ≤
      2 * Q ^ (-(2 * b)) * (T ^ (1 - d * (1 - b)) * P ^ (-(2 * b)) +
        T ^ (1 - d * b) * P ^ (-(2 * (1 - b)))) := by
  have hQ0 : 0 < Q := by linarith
  set x := Q ^ (b - 1) * T ^ (1 / 2 - d / 2 * (1 - b)) * P ^ (-b) with hxd
  set y := Q ^ (-b) * T ^ (1 / 2 - d / 2 * b) * P ^ (-(1 - b)) with hyd
  have hx : x ^ 2 ≤ Q ^ (-(2 * b)) * (T ^ (1 - d * (1 - b)) * P ^ (-(2 * b))) := by
    have e : x ^ 2 = Q ^ ((b - 1) + (b - 1)) *
        (T ^ ((1 / 2 - d / 2 * (1 - b)) + (1 / 2 - d / 2 * (1 - b))) * P ^ (-b + -b)) := by
      rw [Real.rpow_add hQ0, Real.rpow_add hT, Real.rpow_add hP, hxd]
      ring
    rw [e, show (1 / 2 - d / 2 * (1 - b)) + (1 / 2 - d / 2 * (1 - b)) = 1 - d * (1 - b) by ring,
      show -b + -b = -(2 * b) by ring]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) (by positivity)
  have hy : y ^ 2 = Q ^ (-(2 * b)) * (T ^ (1 - d * b) * P ^ (-(2 * (1 - b)))) := by
    have e : y ^ 2 = Q ^ (-b + -b) *
        (T ^ ((1 / 2 - d / 2 * b) + (1 / 2 - d / 2 * b)) * P ^ (-(1 - b) + -(1 - b))) := by
      rw [Real.rpow_add hQ0, Real.rpow_add hT, Real.rpow_add hP, hyd]
      ring
    rw [e, show -b + -b = -(2 * b) by ring,
      show (1 / 2 - d / 2 * b) + (1 / 2 - d / 2 * b) = 1 - d * b by ring,
      show -(1 - b) + -(1 - b) = -(2 * (1 - b)) by ring]
  have h0 := sq_nonneg (x - y)
  nlinarith [hx, hy]

theorem gram_sum_le {C₁ C₂ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : 0 ≤ ε)
    (hgram : ∀ L x u : ℝ, 0 ≤ L → 0 ≤ x → x ≤ 2 →
      ‖gramD L x u‖ ≤ C₁ * Real.exp L * Real.exp (-(1 / 4) * u ^ 2) +
        C₂ * Real.exp ((1 / 2 + ε) * L) * (1 + |u|) ^ ε)
    {P T : ℝ} (hP : 1 ≤ P) (S : Finset ℤ) (σ t : ℤ → ℝ) (hσ0 : ∀ j ∈ S, 0 ≤ σ j)
    (hσ1 : ∀ j ∈ S, σ j ≤ 1) (ht : ∀ j ∈ S, |t j - j| ≤ 1 / 2)
    (htT : ∀ j ∈ S, |t j| ≤ 2 * T) :
    ∀ j ∈ S, ∑ j' ∈ S, ‖gramD (Real.log P) (σ j + σ j') (t j - t j')‖ ≤
      C₁ * P * spConst + C₂ * P ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε * S.card := by
  intro j hj
  have hP0 : 0 < P := by linarith
  have hL : 0 ≤ Real.log P := Real.log_nonneg hP
  calc ∑ j' ∈ S, ‖gramD (Real.log P) (σ j + σ j') (t j - t j')‖
      ≤ ∑ j' ∈ S, (C₁ * Real.exp (Real.log P) * Real.exp (-(1 / 4) * (t j - t j') ^ 2) +
          C₂ * Real.exp ((1 / 2 + ε) * Real.log P) * (1 + |t j - t j'|) ^ ε) :=
        sum_le_sum fun j' hj' => hgram _ _ _ hL (by linarith [hσ0 j hj, hσ0 j' hj'])
          (by linarith [hσ1 j hj, hσ1 j' hj'])
    _ = C₁ * P * ∑ j' ∈ S, Real.exp (-(1 / 4) * (t j - t j') ^ 2) +
          ∑ j' ∈ S, C₂ * P ^ (1 / 2 + ε) * (1 + |t j - t j'|) ^ ε := by
        rw [sum_add_distrib, mul_sum, Real.exp_log hP0, Real.rpow_def_of_pos hP0]
        congr 1
        refine sum_congr rfl fun j' _ => ?_
        rw [mul_comm (Real.log P)]
    _ ≤ C₁ * P * spConst + ∑ j' ∈ S, C₂ * P ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (spacing_sum S t ht (t j) j (ht j hj)) (by positivity)) (sum_le_sum fun j' hj' => ?_)
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hε)
          (by positivity)
        have := abs_sub (t j) (t j')
        linarith [htT j hj, htT j' hj']
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem gramC_sum_le {P : ℝ} (hP : 0 ≤ P) (S : Finset ℤ) (σ t : ℤ → ℝ)
    (hσ0 : ∀ j ∈ S, 0 ≤ σ j) (hσ1 : ∀ j ∈ S, σ j ≤ 1) (ht : ∀ j ∈ S, |t j - j| ≤ 1 / 2) :
    ∀ j ∈ S, ∑ j' ∈ S, P * (Real.sqrt Real.pi *
      Real.exp (((σ j + σ j') ^ 2 - (t j - t j') ^ 2) / 4)) ≤
      P * (Real.sqrt Real.pi * Real.exp 1 * spConst) := by
  intro j hj
  calc ∑ j' ∈ S, P * (Real.sqrt Real.pi * Real.exp (((σ j + σ j') ^ 2 - (t j - t j') ^ 2) / 4))
      ≤ ∑ j' ∈ S, P * (Real.sqrt Real.pi * Real.exp 1) *
          Real.exp (-(1 / 4) * (t j - t j') ^ 2) := by
        refine sum_le_sum fun j' hj' => ?_
        rw [show P * (Real.sqrt Real.pi * Real.exp 1) * Real.exp (-(1 / 4) * (t j - t j') ^ 2) =
          P * (Real.sqrt Real.pi * Real.exp (1 + -(1 / 4) * (t j - t j') ^ 2)) by
            rw [Real.exp_add]; ring]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)) hP
        have h1 := hσ0 j hj
        have h2 := hσ0 j' hj'
        have h3 := hσ1 j hj
        have h4 := hσ1 j' hj'
        nlinarith
    _ = P * (Real.sqrt Real.pi * Real.exp 1) * ∑ j' ∈ S, Real.exp (-(1 / 4) * (t j - t j') ^ 2) := by
        rw [mul_sum]
    _ ≤ P * (Real.sqrt Real.pi * Real.exp 1) * spConst :=
        mul_le_mul_of_nonneg_left (spacing_sum S t ht (t j) j (ht j hj)) (by positivity)
    _ = _ := by ring

theorem tau_pow {T ν : ℝ} (hT : 0 ≤ T) (n : ℕ) : (T ^ ν) ^ n = T ^ (ν * n) := by
  rw [Real.rpow_mul hT, Real.rpow_natCast]

theorem pt_sq {F k m q x1 x2 : ℝ} (hF0 : 0 ≤ F) (hW : F ≤ k * m * (q * x1 + q * x2)) :
    F ^ 2 ≤ 2 * k ^ 2 * m ^ 2 * (q ^ 2 * x1 ^ 2 + q ^ 2 * x2 ^ 2) := by
  have h1 := pow_le_pow_left₀ hF0 hW 2
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg m)) (sq_nonneg (q * x1 - q * x2))
  nlinarith [h1, h2]

private theorem mixed_sum_bound {P : ℕ} {b d cW ϑ Q T Λ cp Ψ qb K ρ : ℝ}
    (a : ℕ → ℂ) (v : ℝ → ℂ) (hv : Measurable v) (J : Finset ℤ)
    (hb0 : 0 < b) (hPr0 : 0 < (P : ℝ)) (hΛ0 : 0 ≤ Λ) (hcp : 0 < cp)
    (hΨ0 : 0 ≤ Ψ) (hqb0 : 0 < qb) (hK : 0 < K) (hsp : 0 ≤ spConst)
    (hvb : ∀ y, ‖v y‖ ≤ K * Q ^ (-(b / 4)))
    (hvsupp : volume.real ({y | v y ≠ 0} ∩ Set.Icc (P : ℝ) (2 * P)) ≤ K * (P : ℝ) ^ ρ)
    (hqq : qb * Q ^ (-(b / 4)) = 1)
    (hJt : ∀ j ∈ J, ∀ t : ℝ, |t - j| ≤ 1 / 2 → T ≤ 2 + |t| ∧ 2 + |t| ≤ 4 * T ∧ |t| ≤ 2 * T)
    (hpw : ∀ s : ℂ, b ≤ s.re → s.re ≤ 1 - b → T ≤ 2 + |s.im| → 2 + |s.im| ≤ 4 * T →
      ∀ E : ℂ, ‖E / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖ ≤
        Λ / cp * qb * Ψ * ‖(Real.exp (s.re * Real.log P) : ℂ) * E‖)
    (s : ℤ → ℂ)
    (hs : ∀ j ∈ J, b ≤ (s j).re ∧ (s j).re ≤ 1 - b ∧ |(s j).im - j| ≤ 1 / 2) :
    let Pr : ℝ := P
    let L := Real.log Pr
    let Mc := Pr * (Real.sqrt Real.pi * Real.exp 1 * spConst)
    let Gc := 2 * Real.exp 1 * K ^ 3 * Pr ^ ρ * Mc
    ∑ j ∈ J, ‖(∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j))) /
        ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ (s j))‖ ^ 2 ≤
      2 * (Λ / cp) ^ 2 * Ψ ^ 2 *
        (qb ^ 2 * ∑ j ∈ J, ‖(Real.exp ((s j).re * L) : ℂ) * ∑ n ∈ Finset.Ioc P (2 * P),
            a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 + Gc) := by
  let Pr : ℝ := P
  let L := Real.log Pr
  let Mc := Pr * (Real.sqrt Real.pi * Real.exp 1 * spConst)
  let Gc := 2 * Real.exp 1 * K ^ 3 * Pr ^ ρ * Mc
  have hMc0 : 0 ≤ Mc := by positivity
  have hGc0 : 0 ≤ Gc := by positivity
  have hXc : qb ^ 2 * ∑ j ∈ J, ‖(Real.exp ((s j).re * L) : ℂ) *
      ∫ y in Pr..2 * Pr, v y * (y : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 ≤ Gc := by
    have hc := chm hPr0 v hv hvb J (fun j => (s j).re) (fun j => (s j).im)
      (fun j hj => by linarith [(hs j hj).1]) (by positivity)
      (gramC_sum_le hPr0.le J (fun j => (s j).re) (fun j => (s j).im)
        (fun j hj => by linarith [(hs j hj).1]) (fun j hj => by linarith [(hs j hj).2.1])
        (fun j hj => (hs j hj).2.2))
    have hcc := coeff_cont_le hPr0 v hv hvb
    have hint0 : 0 ≤ ∫ y in Set.Ioc Pr (2 * Pr), ‖v y‖ ^ 2 *
        (y / Pr * Real.exp ((Real.log y - Real.log Pr) ^ 2)) := by
      refine setIntegral_nonneg measurableSet_Ioc fun y hy => ?_
      have : 0 < y := lt_trans hPr0 hy.1
      positivity
    calc qb ^ 2 * ∑ j ∈ J, _ ≤ qb ^ 2 * ((2 * Real.exp 1 * (K * Q ^ (-(b / 4))) ^ 2 *
          volume.real ({y | v y ≠ 0} ∩ Set.Icc Pr (2 * Pr))) * Mc) :=
        mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hcc hMc0))
          (by positivity)
      _ ≤ qb ^ 2 * ((2 * Real.exp 1 * (K * Q ^ (-(b / 4))) ^ 2 * (K * Pr ^ ρ)) * Mc) := by
        gcongr
      _ = (qb * Q ^ (-(b / 4))) ^ 2 * Gc := by dsimp [Gc]; ring
      _ = Gc := by rw [hqq, one_pow, one_mul]
  have hpt : ∀ j ∈ J, ‖(∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j))) /
        ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ (s j))‖ ^ 2 ≤
      2 * (Λ / cp) ^ 2 * Ψ ^ 2 *
        (qb ^ 2 * ‖(Real.exp ((s j).re * L) : ℂ) * ∑ n ∈ Finset.Ioc P (2 * P),
            a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 +
         qb ^ 2 * ‖(Real.exp ((s j).re * L) : ℂ) *
            ∫ y in Pr..2 * Pr, v y * (y : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hs j hj
    obtain ⟨hX1, hX2, _⟩ := hJt j hj (s j).im h3
    have hp := hpw (s j) h1 h2 hX1 hX2
      (∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j)))
    have hsj : s j = ((s j).re : ℂ) + (s j).im * I := (Complex.re_add_im (s j)).symm
    have hsplit : ‖(Real.exp ((s j).re * Real.log Pr) : ℂ) *
        (∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
          ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j)))‖ ≤
        ‖(Real.exp ((s j).re * L) : ℂ) * ∑ n ∈ Finset.Ioc P (2 * P),
            a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ +
        ‖(Real.exp ((s j).re * L) : ℂ) *
            ∫ y in Pr..2 * Pr, v y * (y : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ := by
      rw [mul_add, ← hsj]
      exact norm_add_le _ _
    set x1 := ‖(Real.exp ((s j).re * L) : ℂ) * ∑ n ∈ Finset.Ioc P (2 * P),
            a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖
    set x2 := ‖(Real.exp ((s j).re * L) : ℂ) *
            ∫ y in Pr..2 * Pr, v y * (y : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖
    have hF0 : 0 ≤ ‖(∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j))) /
        ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ (s j))‖ := norm_nonneg _
    have hW : ‖(∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j))) /
        ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ (s j))‖ ≤
        Λ / cp * Ψ * (qb * x1 + qb * x2) := by
      refine hp.trans ?_
      calc Λ / cp * qb * Ψ * ‖(Real.exp ((s j).re * Real.log Pr) : ℂ) *
            (∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
              ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j)))‖
          ≤ Λ / cp * qb * Ψ * (x1 + x2) :=
            mul_le_mul_of_nonneg_left hsplit (by positivity)
        _ = Λ / cp * Ψ * (qb * x1 + qb * x2) := by ring
    exact pt_sq hF0 hW
  calc _ ≤ ∑ j ∈ J, 2 * (Λ / cp) ^ 2 * Ψ ^ 2 *
        (qb ^ 2 * ‖(Real.exp ((s j).re * L) : ℂ) * ∑ n ∈ Finset.Ioc P (2 * P),
            a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 +
         qb ^ 2 * ‖(Real.exp ((s j).re * L) : ℂ) *
            ∫ y in Pr..2 * Pr, v y * (y : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2) :=
        sum_le_sum hpt
    _ = 2 * (Λ / cp) ^ 2 * Ψ ^ 2 *
        (qb ^ 2 * ∑ j ∈ J, ‖(Real.exp ((s j).re * L) : ℂ) * ∑ n ∈ Finset.Ioc P (2 * P),
            a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 +
         qb ^ 2 * ∑ j ∈ J, ‖(Real.exp ((s j).re * L) : ℂ) *
            ∫ y in Pr..2 * Pr, v y * (y : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
        gcongr

private theorem main_cost_log_bound
    {A Cmain Q T Pr d b μ ν β m₃ m₄ ρ Φ Ψ Λ cp K cX cM CΛ CL τ : ℝ}
    (hT : 1 ≤ T) (hT0 : 0 < T) (hPr1 : 1 ≤ Pr) (hPr0 : 0 < Pr) (hPT : Pr ≤ T ^ β)
    (hd0 : 0 < d) (hb₃ : b < 1 / 2) (hμ1 : μ ≤ d * b - 1) (hμ3 : μ ≤ m₃) (hμ4 : μ ≤ m₄)
    (hm₃ : m₃ = 1 / 2 - (1 - d * (1 - b) + β * (1 + ρ - 2 * b)))
    (hm₄ : m₄ = 1 / 2 - (1 - d * b + β * (1 + ρ - 2 * (1 - b))))
    (hν : ν = μ / 32) (hμ0 : 0 < μ) (hτ : τ = T ^ ν) (hτ1 : 1 ≤ τ)
    (hΦ : Φ = T ^ (1 - d * (1 - b)) * Pr ^ (-(2 * b)) +
      T ^ (1 - d * b) * Pr ^ (-(2 * (1 - b))))
    (hΨsq : Ψ ^ 2 ≤ 2 * Q ^ (-(2 * b)) * Φ) (hQ0 : 0 < Q)
    (hΛ0 : 0 ≤ Λ) (hΛτ : Λ ≤ CΛ * τ) (hCΛ : 0 < CΛ) (hCL : 0 < CL)
    (hcp : 0 < cp) (hK : 0 < K) (hcX0 : 0 ≤ cX) (hcM0 : 0 ≤ cM) (hβ0 : 0 ≤ β)
    (hl2P0 : 0 ≤ Real.log (2 * Pr)) (hl2P : Real.log (2 * Pr) ≤ (1 + β) * (CL * τ))
    (hl2T0 : 0 ≤ Real.log (2 * T)) (hl2T : Real.log (2 * T) ≤ CL * τ)
    (hA : A = 2 * (Λ / cp) ^ 2 * Ψ ^ 2 * K ^ 3 * Pr ^ (1 + ρ) *
      (cX * Real.log (2 * Pr) ^ 2 + cM))
    (hCmain : Cmain = 16 / cp ^ 2 * CΛ ^ 2 * K ^ 3 * (cX * ((1 + β) * CL) ^ 2 + cM) * CL) :
    A * Real.log (2 * T) ≤ Cmain * Q ^ (-(2 * b)) * T ^ (1 / 2 - μ / 2) := by
  have hph : Φ * Pr ^ (1 + ρ) ≤ 4 * T ^ (1 / 2 - μ) := by
    have e : Φ * Pr ^ (1 + ρ) = T ^ (1 - d * (1 - b)) * Pr ^ (1 + ρ - 2 * b) +
        T ^ (1 - d * b) * Pr ^ (1 + ρ - 2 * (1 - b)) := by
      rw [hΦ, add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hPr0, ← Real.rpow_add hPr0]
      ring_nf
    rw [e]
    have hd12 := mul_nonneg hd0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * b)
    refine two_term hT hPr1 hPT (by linarith only [hd12, hμ1]) (by linarith only [hμ1]) ?_ ?_
    · have : 1 - d * (1 - b) + β * (1 + ρ - 2 * b) = 1 / 2 - m₃ := by
        rw [hm₃]; ring
      linarith
    · have : 1 - d * b + β * (1 + ρ - 2 * (1 - b)) = 1 / 2 - m₄ := by
        rw [hm₄]; ring
      linarith
  have hcp2 : 0 < cp ^ 2 := by positivity
  have hQ2 : 0 ≤ Q ^ (-(2 * b)) := Real.rpow_nonneg hQ0.le _
  have hlog2 : cX * Real.log (2 * Pr) ^ 2 + cM ≤ (cX * ((1 + β) * CL) ^ 2 + cM) * τ ^ 2 := by
    have h1 : Real.log (2 * Pr) ^ 2 ≤ ((1 + β) * (CL * τ)) ^ 2 :=
      pow_le_pow_left₀ hl2P0 hl2P 2
    have h2 : 1 ≤ τ ^ 2 := one_le_pow₀ hτ1
    have h3 := mul_le_mul_of_nonneg_left h1 hcX0
    have h4 := mul_le_mul_of_nonneg_left h2 hcM0
    linarith only [h3, h4]
  have hpow : τ ^ 5 * T ^ (1 / 2 - μ) ≤ T ^ (1 / 2 - μ / 2) := by
    rw [hτ, tau_pow hT0.le, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  calc A * Real.log (2 * T)
      = 2 / cp ^ 2 * K ^ 3 * (Λ ^ 2 * (Ψ ^ 2 * Pr ^ (1 + ρ)) *
          (cX * Real.log (2 * Pr) ^ 2 + cM) * Real.log (2 * T)) := by
        rw [hA]; ring
    _ ≤ 2 / cp ^ 2 * K ^ 3 * ((CΛ * τ) ^ 2 * (2 * Q ^ (-(2 * b)) * (4 * T ^ (1 / 2 - μ))) *
          ((cX * ((1 + β) * CL) ^ 2 + cM) * τ ^ 2) * (CL * τ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hΨP : Ψ ^ 2 * Pr ^ (1 + ρ) ≤ 2 * Q ^ (-(2 * b)) * (4 * T ^ (1 / 2 - μ)) := by
          calc Ψ ^ 2 * Pr ^ (1 + ρ) ≤ 2 * Q ^ (-(2 * b)) * Φ * Pr ^ (1 + ρ) :=
                mul_le_mul_of_nonneg_right hΨsq (by positivity)
            _ = 2 * Q ^ (-(2 * b)) * (Φ * Pr ^ (1 + ρ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hph (by positivity)
        have hΛ2 : Λ ^ 2 ≤ (CΛ * τ) ^ 2 := pow_le_pow_left₀ hΛ0 hΛτ 2
        gcongr
    _ = 16 / cp ^ 2 * CΛ ^ 2 * K ^ 3 * (cX * ((1 + β) * CL) ^ 2 + cM) * CL *
          Q ^ (-(2 * b)) * (τ ^ 5 * T ^ (1 / 2 - μ)) := by ring
    _ ≤ 16 / cp ^ 2 * CΛ ^ 2 * K ^ 3 * (cX * ((1 + β) * CL) ^ 2 + cM) * CL *
          Q ^ (-(2 * b)) * T ^ (1 / 2 - μ / 2) := by
        gcongr
    _ = Cmain * Q ^ (-(2 * b)) * T ^ (1 / 2 - μ / 2) := by rw [hCmain]

private theorem short_cost_log_bound
    {B Cabs Sa' Q T Pr d b μ ν ε ρ Φ Ψ Λ cp K C₂ CΛ CL τ c₀ : ℝ}
    (hT : 1 ≤ T) (hT0 : 0 < T) (hPr1 : 1 ≤ Pr) (hPr0 : 0 < Pr) (hshort : Pr ≤ T)
    (hd0 : 0 < d) (hb0 : 0 < b) (hb₃ : b < 1 / 2) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ d * b - 1) (hμ2 : μ ≤ (d - 2) * b - 1 / 2)
    (hμ5 : μ ≤ d - 5 / 2 - (d - 2) * b) (hρ₁ : ρ ≤ 1)
    (hν : ν = μ / 32) (hτ : τ = T ^ ν) (hτ1 : 1 ≤ τ) (hε0 : 0 < ε) (hεμ : ε ≤ μ / 8)
    (hΦ : Φ = T ^ (1 - d * (1 - b)) * Pr ^ (-(2 * b)) +
      T ^ (1 - d * b) * Pr ^ (-(2 * (1 - b))))
    (hΨsq : Ψ ^ 2 ≤ 2 * Q ^ (-(2 * b)) * Φ) (hQ0 : 0 < Q)
    (hQ' : (2 * Cabs / c₀ ^ 2) ^ (1 / (2 * b)) ≤ Q)
    (hΛ0 : 0 ≤ Λ) (hΛτ : Λ ≤ CΛ * τ) (hCΛ : 0 < CΛ) (hCL : 0 < CL)
    (hcp : 0 < cp) (hK : 0 < K) (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀)
    (hl2P0 : 0 ≤ Real.log (2 * Pr)) (hl2P' : Real.log (2 * Pr) ≤ CL * τ)
    (hl2T0 : 0 ≤ Real.log (2 * T)) (hl2T : Real.log (2 * T) ≤ CL * τ)
    (hB : B = 2 * (Λ / cp) ^ 2 * Ψ ^ 2 *
      (Real.exp 1 * Sa' * (C₂ * Pr ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε)))
    (hSa' : Sa' = K ^ 3 * Real.log (2 * Pr) ^ 2 * Pr ^ ρ) (hCabs0 : 0 < Cabs)
    (hCabs : Cabs = 16 / cp ^ 2 * CΛ ^ 2 * Real.exp 1 * K ^ 3 * C₂ * CL ^ 4 * 5 ^ ε + 1) :
    B * Real.log (2 * T) ^ 2 ≤ c₀ ^ 2 / 2 := by
  have hph : Φ * Pr ^ (1 / 2 + ρ + ε) ≤ 4 * T ^ (-(μ / 2)) := by
    have e : Φ * Pr ^ (1 / 2 + ρ + ε) = T ^ (1 - d * (1 - b)) * Pr ^ (1 / 2 + ρ + ε - 2 * b) +
        T ^ (1 - d * b) * Pr ^ (1 / 2 + ρ + ε - 2 * (1 - b)) := by
      rw [hΦ, add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hPr0, ← Real.rpow_add hPr0]
      ring_nf
    rw [e]
    have hd12 := mul_nonneg hd0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * b)
    refine two_term (β := 1) hT hPr1 (by rwa [Real.rpow_one])
      (by linarith only [hd12, hμ1, hμ0]) (by linarith only [hμ1, hμ0]) ?_ ?_
    · linarith only [hρ₁, hμ5, hεμ, hμ0]
    · linarith only [hρ₁, hμ2, hεμ, hμ0]
  have h4T : (1 + 4 * T) ^ ε ≤ 5 ^ ε * T ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hT0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hε0.le
  have hpow : τ ^ 6 * T ^ ε * T ^ (-(μ / 2)) ≤ 1 := by
    rw [hτ, tau_pow hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hT (by push_cast; linarith)
  have hQ2 : Q ^ (-(2 * b)) ≤ c₀ ^ 2 / (2 * Cabs) := by
    have h1 : 2 * Cabs / c₀ ^ 2 ≤ Q ^ (2 * b) := by
      have := Real.rpow_le_rpow (by positivity) hQ' (by positivity : (0 : ℝ) ≤ 2 * b)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
        Real.rpow_one] at this
    rw [Real.rpow_neg hQ0.le, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hcp2 : 0 < cp ^ 2 := by positivity
  calc B * Real.log (2 * T) ^ 2
      = 2 / cp ^ 2 * Real.exp 1 * K ^ 3 * C₂ * (Λ ^ 2 * (Ψ ^ 2 * Pr ^ (1 / 2 + ρ + ε)) *
          Real.log (2 * Pr) ^ 2 * (1 + 4 * T) ^ ε * Real.log (2 * T) ^ 2) := by
        rw [hB, hSa']
        have e : Pr ^ ρ * Pr ^ (1 / 2 + ε) = Pr ^ (1 / 2 + ρ + ε) := by
          rw [← Real.rpow_add hPr0]; ring_nf
        rw [← e]
        ring
    _ ≤ 2 / cp ^ 2 * Real.exp 1 * K ^ 3 * C₂ * ((CΛ * τ) ^ 2 *
          (2 * Q ^ (-(2 * b)) * (4 * T ^ (-(μ / 2)))) * (CL * τ) ^ 2 *
          (5 ^ ε * T ^ ε) * (CL * τ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hΨP : Ψ ^ 2 * Pr ^ (1 / 2 + ρ + ε) ≤
            2 * Q ^ (-(2 * b)) * (4 * T ^ (-(μ / 2))) := by
          calc Ψ ^ 2 * Pr ^ (1 / 2 + ρ + ε) ≤ 2 * Q ^ (-(2 * b)) * Φ *
                Pr ^ (1 / 2 + ρ + ε) := mul_le_mul_of_nonneg_right hΨsq (by positivity)
            _ = 2 * Q ^ (-(2 * b)) * (Φ * Pr ^ (1 / 2 + ρ + ε)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hph (by positivity)
        have hΛ2 : Λ ^ 2 ≤ (CΛ * τ) ^ 2 := pow_le_pow_left₀ hΛ0 hΛτ 2
        have hlP2 : Real.log (2 * Pr) ^ 2 ≤ (CL * τ) ^ 2 := pow_le_pow_left₀ hl2P0 hl2P' 2
        have hlT2 : Real.log (2 * T) ^ 2 ≤ (CL * τ) ^ 2 := pow_le_pow_left₀ hl2T0 hl2T 2
        gcongr
    _ = 16 / cp ^ 2 * CΛ ^ 2 * Real.exp 1 * K ^ 3 * C₂ * CL ^ 4 * 5 ^ ε *
          Q ^ (-(2 * b)) * (τ ^ 6 * T ^ ε * T ^ (-(μ / 2))) := by ring
    _ ≤ 16 / cp ^ 2 * CΛ ^ 2 * Real.exp 1 * K ^ 3 * C₂ * CL ^ 4 * 5 ^ ε *
          Q ^ (-(2 * b)) * 1 := by gcongr
    _ ≤ Cabs * Q ^ (-(2 * b)) := by
        rw [mul_one, hCabs]
        have : 0 ≤ Q ^ (-(2 * b)) := Real.rpow_nonneg hQ0.le _
        linarith
    _ ≤ Cabs * (c₀ ^ 2 / (2 * Cabs)) := mul_le_mul_of_nonneg_left hQ2 hCabs0.le
    _ = c₀ ^ 2 / 2 := by field_simp

private theorem short_discrete_sum_bound {P : ℕ} {C₁ C₂ ε qb Sa Sa' b T : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε0 : 0 < ε) (hsp : 0 ≤ spConst)
    (hgram : ∀ L x u : ℝ, 0 ≤ L → 0 ≤ x → x ≤ 2 →
      ‖gramD L x u‖ ≤ C₁ * Real.exp L * Real.exp (-(1 / 4) * u ^ 2) +
        C₂ * Real.exp ((1 / 2 + ε) * L) * (1 + |u|) ^ ε)
    (hP1 : 1 ≤ P) (hT : 1 ≤ T) (hb0 : 0 < b) (a : ℕ → ℂ) (J : Finset ℤ) (s : ℤ → ℂ)
    (hs : ∀ j ∈ J, b ≤ (s j).re ∧ (s j).re ≤ 1 - b ∧ |(s j).im - j| ≤ 1 / 2)
    (htT : ∀ j ∈ J, |(s j).im| ≤ 2 * T)
    (hSa : Sa = ∑ n ∈ Ioc P (2 * P), ‖a n‖ ^ 2) (hSaq : qb ^ 2 * Sa ≤ Sa') :
    let Pr : ℝ := P
    let L := Real.log Pr
    qb ^ 2 * ∑ j ∈ J, ‖(Real.exp ((s j).re * L) : ℂ) *
        ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 ≤
      Real.exp 1 * Sa' * (C₁ * Pr * spConst + C₂ * Pr ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε * J.card) := by
  let Pr : ℝ := P
  let L := Real.log Pr
  have hPr1 : 1 ≤ Pr := by
    change (1 : ℝ) ≤ (P : ℝ)
    exact_mod_cast hP1
  have hPr0 : 0 ≤ Pr := zero_le_one.trans hPr1
  have hM := gram_sum_le hC₁ hC₂ hε0.le hgram hPr1 J (fun j => (s j).re)
    (fun j => (s j).im) (fun j hj => hb0.le.trans (hs j hj).1)
    (fun j hj => (hs j hj).2.1.trans (sub_le_self _ hb0.le)) (fun j hj => (hs j hj).2.2)
    htT
  have hd := dhm L (Finset.Ioc P (2 * P)) a J (fun j => (s j).re) (fun j => (s j).im)
    (fun j hj => hb0.trans_le (hs j hj).1) (fun j hj => (hs j hj).2.1.trans (sub_le_self _ hb0.le))
    (by positivity) hM
  have hw : ∑ n ∈ Finset.Ioc P (2 * P), ‖a n‖ ^ 2 * Real.exp ((Real.log n - L) ^ 2) ≤
      Real.exp 1 * Sa := by
    rw [hSa, mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (logratio_sq_le hP1 hn))
      (by positivity)
  have hMd0 : 0 ≤ C₁ * Pr * spConst + C₂ * Pr ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε * J.card := by
    positivity
  calc qb ^ 2 * ∑ j ∈ J, _ ≤ qb ^ 2 * ((Real.exp 1 * Sa) * (C₁ * Pr * spConst +
        C₂ * Pr ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε * J.card)) :=
      mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right hw hMd0))
        (by positivity)
    _ = Real.exp 1 * (qb ^ 2 * Sa) * (C₁ * Pr * spConst +
        C₂ * Pr ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε * J.card) := by ring
    _ ≤ _ := by gcongr

private theorem long_discrete_sum_bound {P : ℕ} {T Cl qb Sa Sa' : ℝ}
    (a : ℕ → ℂ) (J : Finset ℤ) (s : ℤ → ℂ) (hT : 1 ≤ T) (hlongc : T < (P : ℝ))
    (hCl : 0 ≤ Cl) (hSa0 : 0 ≤ Sa) (hSaq : qb ^ 2 * Sa ≤ Sa')
    (hJcard : (J.card : ℝ) ≤ 7 * T)
    (hlong : ∑ j ∈ J, ‖(Real.exp ((s j).re * Real.log P) : ℂ) *
        ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 ≤
      Cl * (2 * T + P + J.card * Real.exp (-((2 * T) ^ 2 / 8)) * P) * Sa) :
    qb ^ 2 * ∑ j ∈ J, ‖(Real.exp ((s j).re * Real.log P) : ℂ) *
        ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(((s j).re : ℂ) + (s j).im * I))‖ ^ 2 ≤
      10 * Cl * P * Sa' := by
  let Pr : ℝ := P
  have hPr0 : 0 < Pr := lt_of_lt_of_le zero_lt_one (hT.trans hlongc.le)
  have hexp : (J.card : ℝ) * Real.exp (-((2 * T) ^ 2 / 8)) ≤ 7 := by
    have h1 := T_exp_le hT
    have e : (2 * T) ^ 2 / 8 = T ^ 2 / 2 := by ring
    rw [e]
    have h2 : 0 ≤ Real.exp (-(T ^ 2 / 2)) := (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_right hJcard h2
    linarith only [h1, h3]
  have hbr : 2 * T + Pr + J.card * Real.exp (-((2 * T) ^ 2 / 8)) * Pr ≤ 10 * Pr := by
    have h3 := mul_le_mul_of_nonneg_right hexp hPr0.le
    linarith only [h3, hlongc]
  calc qb ^ 2 * ∑ j ∈ J, _ ≤ qb ^ 2 * (Cl * (2 * T + Pr + J.card *
        Real.exp (-((2 * T) ^ 2 / 8)) * Pr) * Sa) :=
      mul_le_mul_of_nonneg_left hlong (by positivity)
    _ ≤ qb ^ 2 * (Cl * (10 * Pr) * Sa) := by gcongr
    _ = 10 * Cl * Pr * (qb ^ 2 * Sa) := by ring
    _ ≤ 10 * Cl * Pr * Sa' := by gcongr

private theorem combine_cost_bounds {Pr K ρ c cX cM x k R : ℝ}
    (hPr : 0 < Pr) (hK : 0 < K) (hρ₀ : 0 ≤ ρ) (hcx : c ≤ cX) (hk : 0 ≤ k)
    (hx : x ≤ c * (K ^ 3 * Real.log (2 * Pr) ^ 2 * Pr ^ ρ) * Pr + R) :
    k * (x + cM * (K ^ 3 * (Pr ^ ρ * Pr))) ≤
      k * K ^ 3 * Pr ^ (1 + ρ) * (cX * Real.log (2 * Pr) ^ 2 + cM) + k * R := by
  have hp : Pr ^ ρ * Pr = Pr ^ (1 + ρ) := by
    rw [mul_comm, ← Real.rpow_one_add' hPr.le (by linarith only [hρ₀])]
  have hprod : c * (K ^ 3 * Real.log (2 * Pr) ^ 2 * Pr ^ ρ) * Pr ≤
      cX * (K ^ 3 * Real.log (2 * Pr) ^ 2 * Pr ^ (1 + ρ)) := by
    rw [mul_assoc c, mul_assoc (K ^ 3 * Real.log (2 * Pr) ^ 2), hp]
    exact mul_le_mul_of_nonneg_right hcx (by positivity)
  calc k * (x + cM * (K ^ 3 * (Pr ^ ρ * Pr)))
      ≤ k * (cX * (K ^ 3 * Real.log (2 * Pr) ^ 2 * Pr ^ (1 + ρ)) + R +
        cM * (K ^ 3 * Pr ^ (1 + ρ))) := by
          rw [hp]
          exact mul_le_mul_of_nonneg_left (add_le_add (hx.trans (add_le_add hprod le_rfl)) le_rfl) hk
    _ = _ := by ring

theorem key_bound (hRH : RiemannHypothesis) {d b cW ϑ u ρ η₀ δ₀ c₀ K : ℝ} (hd : 3 < d)
    (hb₁ : 1 / d < b) (hb₂ : 1 / (2 * (d - 2)) < b) (hb₃ : b < 1 / 2)
    (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hu₀ : 2 / 5 ≤ u)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hgrid : ∀ x : ℝ, b - δ₀ ≤ x → x ≤ 1 - b + δ₀ →
      1 - d * (1 - x) + (1 + η₀) * (1 + ρ - 2 * x) / u < 1 / 2)
    (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ η C Q₀ : ℝ, 0 < η ∧ 0 ≤ C ∧ 1 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ P : ℕ, 1 ≤ P → (P : ℝ) ≤ T ^ ((1 + η₀) / u) →
      ∀ (a : ℕ → ℂ) (v : ℝ → ℂ), Measurable v →
        (∀ n, ‖a n‖ ≤ K * Q ^ (-(b / 4)) * Real.log (2 * P)) →
        (((Finset.Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) ≤ K * (P : ℝ) ^ ρ →
        (∀ y, ‖v y‖ ≤ K * Q ^ (-(b / 4))) →
        volume.real ({y | v y ≠ 0} ∩ Set.Icc (P : ℝ) (2 * P)) ≤ K * (P : ℝ) ^ ρ →
        ∀ J : Finset ℤ, (∀ j ∈ J, T ≤ 1 + |(j : ℝ)| ∧ 1 + |(j : ℝ)| < 2 * T) →
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
          A * Real.log (2 * T) ≤ C * Q ^ (-(2 * b)) * T ^ (1 / 2 - η) ∧
          B * Real.log (2 * T) ^ 2 ≤ c₀ ^ 2 / 2 ∧
          ∀ s : ℤ → ℂ, (∀ j ∈ J, b ≤ (s j).re ∧ (s j).re ≤ 1 - b ∧ |(s j).im - j| ≤ 1 / 2) →
            ∑ j ∈ J, ‖(∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(s j)) +
                ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(s j))) /
                ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ (s j))‖ ^ 2 ≤
              A + B * J.card := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb₁
  have hdb : 1 < d * b := by
    have := (div_lt_iff₀ hd0).mp hb₁
    linarith
  have hd2 : 0 < d - 2 := by linarith
  have hd2b : 1 < 2 * (d - 2) * b := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (d - 2))).mp hb₂
    linarith
  have hu0 : 0 < u := by linarith
  set β := (1 + η₀) / u with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hg₁ := hgrid b (by linarith) (by linarith)
  have hg₂ := hgrid (1 - b) (by linarith) (by linarith)
  set m₃ := 1 / 2 - (1 - d * (1 - b) + (1 + η₀) * (1 + ρ - 2 * b) / u) with hm₃
  set m₄ := 1 / 2 - (1 - d * (1 - (1 - b)) + (1 + η₀) * (1 + ρ - 2 * (1 - b)) / u) with hm₄
  set μ := min (min (d * b - 1) m₃) (min m₄ (min ((d - 2) * b - 1 / 2)
    (d - 5 / 2 - (d - 2) * b))) with hμ
  have hm5 : 0 < d - 5 / 2 - (d - 2) * b := by
    linarith [mul_lt_mul_of_pos_left hb₃ hd2]
  have hμ0 : 0 < μ := by
    simp only [hμ, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, hm5⟩
  have hμ1 : μ ≤ d * b - 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ m₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ4 : μ ≤ m₄ := (min_le_right _ _).trans (min_le_left _ _)
  have hμ2 : μ ≤ (d - 2) * b - 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ5 : μ ≤ d - 5 / 2 - (d - 2) * b :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set ν := μ / 32 with hν
  have hν0 : 0 < ν := by positivity
  set ε := min (μ / 8) (1 / 4)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  have hεμ : ε ≤ μ / 8 := min_le_left _ _
  obtain ⟨cp, hcp, hpw⟩ := pointwise_bound hd hb₁ hb₃ hcW hϑ0 hϑ1
  obtain ⟨C₁, C₂, hC₁, hC₂, hgram⟩ := gram_bound hRH hε0 hε1
  obtain ⟨Cl, hCl, hlong⟩ := dlong
  obtain ⟨CΛ, hCΛ, hΛ⟩ := lam_le (D := d / 2) (by linarith) hcW.le hϑ0 hϑ1 hν0
  obtain ⟨CL, hCL, hlog⟩ := log_le_rpow hν0
  have hsp : 0 ≤ spConst := spConst_nonneg
  set cX := max (10 * Cl) (Real.exp 1 * C₁ * spConst)
  have hcX0 : 0 ≤ cX := le_max_of_le_left (by positivity)
  set cM := 2 * Real.exp 1 * (Real.sqrt Real.pi * Real.exp 1 * spConst) with hcM
  have hcM0 : 0 ≤ cM := by positivity
  set Cmain := 16 / cp ^ 2 * CΛ ^ 2 * K ^ 3 * (cX * ((1 + β) * CL) ^ 2 + cM) * CL with hCmain
  have hCmain0 : 0 ≤ Cmain := by positivity
  set Cabs := 16 / cp ^ 2 * CΛ ^ 2 * Real.exp 1 * K ^ 3 * C₂ * CL ^ 4 * 5 ^ ε + 1 with hCabs
  have hCabs0 : 0 < Cabs := by positivity
  set Q₀ := max 1 ((2 * Cabs / c₀ ^ 2) ^ (1 / (2 * b)))
  refine ⟨μ / 2, Cmain, Q₀, by positivity, hCmain0, le_max_left _ _, ?_⟩
  intro Q hQ T hT P hP1 hPT a v hv ha hacard hvb hvsupp J hJ
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 < T := by linarith
  set Pr : ℝ := (P : ℝ) with hPr
  have hPr1 : 1 ≤ Pr := by rw [hPr]; exact_mod_cast hP1
  have hPr0 : 0 < Pr := by linarith
  set Λ := Real.exp (aDecay cW ϑ (d / 2 * Real.log (4 * T))) * (1 + Real.log (4 * T))
  have hl4 : 0 ≤ Real.log (4 * T) := Real.log_nonneg (by linarith)
  have hΛ0 : 0 ≤ Λ := by positivity
  set Ψ := Q ^ (b - 1) * T ^ (1 / 2 - d / 2 * (1 - b)) * Pr ^ (-b) +
    Q ^ (-b) * T ^ (1 / 2 - d / 2 * b) * Pr ^ (-(1 - b))
  have hΨ0 : 0 ≤ Ψ := by positivity
  set Φ := T ^ (1 - d * (1 - b)) * Pr ^ (-(2 * b)) + T ^ (1 - d * b) * Pr ^ (-(2 * (1 - b)))
    with hΦ
  have hΨsq : Ψ ^ 2 ≤ 2 * Q ^ (-(2 * b)) * Φ := psi_sq_le hQ1 hT0 hPr0 hb₃.le
  set qb := Q ^ (b / 4) with hqb
  have hqb0 : 0 < qb := Real.rpow_pos_of_pos hQ0 _
  have hqq : qb * Q ^ (-(b / 4)) = 1 := by
    rw [hqb, Real.rpow_neg hQ0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hQ0 _).ne']
  have hl2P0 : 0 ≤ Real.log (2 * Pr) := Real.log_nonneg (by linarith)
  set Sa := ∑ n ∈ Finset.Ioc P (2 * P), ‖a n‖ ^ 2 with hSa
  have hSa0 : 0 ≤ Sa := sum_nonneg fun _ _ => by positivity
  set Sa' := K ^ 3 * Real.log (2 * Pr) ^ 2 * Pr ^ ρ with hSa'
  have hSa'0 : 0 ≤ Sa' := by positivity
  have hSaq : qb ^ 2 * Sa ≤ Sa' := by
    have h := coeff_disc_le ha hacard
    calc qb ^ 2 * Sa ≤ qb ^ 2 * ((K * Q ^ (-(b / 4)) * Real.log (2 * P)) ^ 2 * (K * Pr ^ ρ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (qb * Q ^ (-(b / 4))) ^ 2 * Sa' := by rw [hSa']; ring
      _ = Sa' := by rw [hqq, one_pow, one_mul]
  set Mc := Pr * (Real.sqrt Real.pi * Real.exp 1 * spConst) with hMc
  set Gc := 2 * Real.exp 1 * K ^ 3 * Pr ^ ρ * Mc with hGc
  have hJt : ∀ j ∈ J, ∀ t : ℝ, |t - j| ≤ 1 / 2 → T ≤ 2 + |t| ∧ 2 + |t| ≤ 4 * T ∧ |t| ≤ 2 * T := by
    intro j hj t ht
    have h1 := (hJ j hj).1
    have h2 := (hJ j hj).2
    have h3 := abs_sub_abs_le_abs_sub t (j : ℝ)
    have h4 := abs_sub_abs_le_abs_sub (j : ℝ) t
    rw [abs_sub_comm] at h4
    refine ⟨by linarith, by linarith, by linarith⟩
  have hJcard : (J.card : ℝ) ≤ 7 * T := card_le_of_dyadic hT J fun j hj => (hJ j hj).2
  have hmainF := mixed_sum_bound a v hv J hb0 hPr0 hΛ0 hcp hΨ0 hqb0 hK hsp
    hvb hvsupp hqq hJt (hpw Q hQ1 T hT Pr hPr0)
  set τ := T ^ ν with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hT hν0.le
  have hΛτ : Λ ≤ CΛ * τ := hΛ T hT
  have hl2T : Real.log (2 * T) ≤ CL * τ :=
    (Real.log_le_log (by linarith) (by linarith)).trans (hlog T hT)
  have hl2T0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hl2P : Real.log (2 * Pr) ≤ (1 + β) * (CL * τ) := by
    have hlP : Real.log Pr ≤ β * Real.log T := by
      have := Real.log_le_log hPr0 hPT
      rwa [Real.log_rpow hT0] at this
    have hlT : Real.log T ≤ Real.log (4 * T) := Real.log_le_log hT0 (by linarith)
    have hl2 : Real.log 2 ≤ Real.log (4 * T) := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_mul (by norm_num) hPr0.ne']
    have h4 := hlog T hT
    have h5 := mul_le_mul_of_nonneg_left (hlT.trans h4) hβ0
    linarith only [hlP, h5, hl2, h4]
  set A := 2 * (Λ / cp) ^ 2 * Ψ ^ 2 * K ^ 3 * Pr ^ (1 + ρ) * (cX * Real.log (2 * Pr) ^ 2 + cM)
    with hA
  have hA0 : 0 ≤ A := by positivity
  have hAlog := main_cost_log_bound hT hT0 hPr1 hPr0 hPT hd0 hb₃ hμ1 hμ3 hμ4
    (by rw [hm₃, hβ]; ring) (by rw [hm₄, hβ]; ring) hν hμ0 hτ hτ1 hΦ hΨsq hQ0
    hΛ0 hΛτ hCΛ hCL hcp hK hcX0 hcM0 hβ0 hl2P0 hl2P hl2T0 hl2T hA hCmain
  have hscale0 : 0 ≤ 2 * (Λ / cp) ^ 2 * Ψ ^ 2 := by positivity
  have hGc' : Gc = cM * (K ^ 3 * (Pr ^ ρ * Pr)) := by rw [hGc, hMc, hcM]; ring
  rcases le_or_gt Pr T with hshort | hlongc
  · set B := 2 * (Λ / cp) ^ 2 * Ψ ^ 2 * (Real.exp 1 * Sa' * (C₂ * Pr ^ (1 / 2 + ε) *
      (1 + 4 * T) ^ ε)) with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨A, B, hA0, hB0, hAlog, ?_, ?_⟩
    · have hl2P' : Real.log (2 * Pr) ≤ CL * τ :=
        (Real.log_le_log (by linarith) (by linarith)).trans (hlog T hT)
      exact short_cost_log_bound hT hT0 hPr1 hPr0 hshort hd0 hb0 hb₃ hμ0 hμ1 hμ2 hμ5 hρ₁
        hν hτ hτ1 hε0 hεμ hΦ hΨsq hQ0 ((le_max_right _ _).trans hQ) hΛ0 hΛτ hCΛ hCL hcp hK
        hC₂ hc₀ hl2P0 hl2P' hl2T0 hl2T hB hSa' hCabs0 hCabs
    · intro s hs
      refine (hmainF s hs).trans ?_
      have hdisc := short_discrete_sum_bound hC₁ hC₂ hε0 hsp hgram hP1 hT hb0 a J s hs
        (fun j hj => (hJt j hj (s j).im (hs j hj).2.2).2.2) hSa hSaq
      have hcx : Real.exp 1 * C₁ * spConst ≤ cX := le_max_right _ _
      have hbound := combine_cost_bounds (cM := cM) hPr0 hK hρ₀ hcx hscale0
        (R := Real.exp 1 * Sa' * (C₂ * Pr ^ (1 / 2 + ε) * (1 + 4 * T) ^ ε) * J.card)
        (hdisc.trans_eq (by rw [← hPr, hSa']; ring))
      rw [← hGc'] at hbound
      exact hbound.trans_eq (by rw [hA, hB, hSa']; ring)
  · refine ⟨A, 0, hA0, le_rfl, hAlog, by simp; positivity, ?_⟩
    intro s hs
    refine (hmainF s hs).trans ?_
    have hdisc := long_discrete_sum_bound a J s hT hlongc hCl hSa0 hSaq hJcard
      (hlong P hP1 a J (fun j => (s j).re) (fun j => (s j).im)
        (fun j hj => hb0.le.trans (hs j hj).1)
        (fun j hj => (hs j hj).2.1.trans (sub_le_self _ hb0.le)) (fun j hj => (hs j hj).2.2)
        (2 * T) (by linarith only [hT]) (fun j hj => (hJt j hj (s j).im (hs j hj).2.2).2.2))
    have hcx : 10 * Cl ≤ cX := le_max_left _ _
    have hbound := combine_cost_bounds (cM := cM) hPr0 hK hρ₀ hcx hscale0
      (R := 0) (hdisc.trans_eq (by rw [← hPr, hSa']; ring))
    rw [← hGc'] at hbound
    exact hbound.trans_eq (by rw [hA]; ring)

end Selberg.RadialEuler.CostBlock
