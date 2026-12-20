module

public import SelbergOrthogonality.DegreeOne.DegOneB
public import SelbergOrthogonality.GlobalLog
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

noncomputable section

open Complex Filter Set Metric
open scoped Topology

namespace Selberg.DegreeOne

theorem localLog_diffOn {p : ℕ} (hp : p.Prime) {θ C : ℝ} {b : ℕ → ℂ} (hC : 0 ≤ C)
    (hb : ∀ j : ℕ, 0 < j → ‖b j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < (p : ℝ) ^ (-θ)) : DifferentiableOn ℂ (localLog b) (ball 0 ρ) := by
  have hp' : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans hp'
  set q := (p : ℝ) ^ θ * ρ with hqdef
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos hp₀ _) hρ0
  have hq' : q < 1 := by
    rw [Real.rpow_neg hp₀.le] at hρ
    exact (mul_lt_mul_of_pos_left hρ (Real.rpow_pos_of_pos hp₀ _)).trans_eq
      (mul_inv_cancel₀ (Real.rpow_pos_of_pos hp₀ _).ne')
  let u (j : ℕ) := C * q ^ (j + 1)
  have hu : Summable u := by
    simp only [u, pow_succ]
    exact ((summable_geometric_of_lt_one hq.le hq').mul_right _).mul_left _
  let f (j : ℕ) (z : ℂ) := b (j + 1) * z ^ (j + 1)
  have hf (j : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : ‖f j z‖ ≤ u j := by
    unfold f u
    have hb' := hb (j + 1) (Nat.succ_pos _)
    rw [mul_comm ((↑(j + 1 : ℕ)) : ℝ), Real.rpow_mul hp₀.le, Real.rpow_natCast] at hb'
    rw [norm_mul, norm_pow, hqdef, mul_pow, ← mul_assoc]
    exact mul_le_mul hb' (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _)
      (by positivity) (by positivity)
  exact Complex.differentiableOn_tsum_of_summable_norm (F := f) hu
    (fun j => by unfold f; fun_prop) isOpen_ball hf

theorem complete_eq_of_global {a : Coeff} (hr : Ramanujan a) {θ C : ℝ} {b : ℕ → ℕ → ℂ}
    (hθ : θ < 1 / 2) (hC : 0 < C)
    (hb : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ))
    (he : ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧
      LSeries a s = Complex.exp (∑' i, logTerm b s i)) :
    complete (fun p => logCoeff (b p)) = a := by
  have ht (p : ℕ) (hp : p.Prime) : LogBound p θ C (b p) := ⟨hp, hθ, hC, hb p hp⟩
  let c := fun p => logCoeff (b p)
  let f := complete c
  obtain ⟨d, hd⟩ := complete_growth (c := c) (by positivity : 0 < 2 * C)
    (fun p hp => (ht p hp).coefficient)
  have hsum (s : ℂ) (hs : d + 1 < s.re) : LSeriesSummable f s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    exact ⟨1, fun n hn => by rw [add_sub_cancel_right, one_mul]; exact hd n hn⟩
  have hep (s : ℂ) (hs : 1 < s.re) (hs' : d + 1 < s.re) : LSeries f s = LSeries a s := by
    obtain ⟨h₁, h₂⟩ := he s hs
    rw [h₂]
    have hh : Summable (LSeries.term f s) := hsum s hs'
    apply (hasProd_of_LSeries (complete_mult c) (s := s) hh.hasSum).unique
    apply (exp_log_product h₁).congr_fun
    intro p
    rw [← localSeries_eval, localSeries]
    have hz := (ht _ p.property).series (prime_power_lt p.property hs)
    simp_rw [complete_pp p.property (show c p.val 0 = 1 from logCoeff_zero _)]
    exact hz.tsum_eq
  have h₁ : LSeries.abscissaOfAbsConv f < ⊤ :=
    (hsum ((d + 2 : ℝ) : ℂ) (by simp)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h₂ : LSeries.abscissaOfAbsConv a < ⊤ :=
    (hr.summable (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  apply LSeries.eq_of_LSeries_eventually_eq h₁ h₂ _ hn
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (d + 1)] with x hx hd
  exact hep x hx hd

theorem logFactor_geom {b : Coeff} (hr : Ramanujan b) {θ C : ℝ} {β : ℕ → ℕ → ℂ}
    (hθ : θ < 1 / 2) (hC : 0 < C)
    (hβ : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖β p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ))
    (he : ∀ s : ℂ, 1 < s.re → Summable (logTerm β s) ∧
      LSeries b s = Complex.exp (∑' i, logTerm β s i))
    {N : ℕ} (ψ : DirichletCharacter ℂ N) (hψ : ∀ n : ℕ, 0 < n → n.Coprime N → b n = ψ n)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) {z : ℂ} (hz : ‖z‖ < (p : ℝ)⁻¹) :
    logFactor (β p) z = (1 - ψ p * z)⁻¹ := by
  have hcomp := complete_eq_of_global hr hθ hC hβ he
  have hs := (LogBound.series ⟨hp, hθ, hC, hβ p hp⟩ hz)
  have hco : ∀ j : ℕ, logCoeff (β p) j = (ψ p) ^ j := by
    intro j
    have h1 := complete_pp (c := fun p => logCoeff (β p)) hp (logCoeff_zero _) j
    rw [hcomp, hψ _ (pow_pos hp.pos j) (Nat.Coprime.pow_left j hpN)] at h1
    rw [← h1, Nat.cast_pow, map_pow]
  simp_rw [hco, ← mul_pow] at hs
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hlt : ‖ψ p * z‖ < 1 := by
    rw [norm_mul]
    calc ‖ψ p‖ * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one ψ _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hz.trans hp1
  exact hs.unique (hasSum_geometric_of_norm_lt_one hlt)

def Eloc (β : ℕ → ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ (N.primeFactors.subtype Nat.Prime : Finset Nat.Primes), logFactor (β p) ((p : ℕ) ^ (-s) : ℂ)

theorem LSeries_eq_Eloc {b : Coeff} (hr : Ramanujan b) {θ C : ℝ} {β : ℕ → ℕ → ℂ}
    (hθ : θ < 1 / 2) (hC : 0 < C)
    (hβ : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖β p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ))
    (he : ∀ s : ℂ, 1 < s.re → Summable (logTerm β s) ∧
      LSeries b s = Complex.exp (∑' i, logTerm β s i))
    {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ∀ n : ℕ, 0 < n → n.Coprime N → b n = ψ n)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries b s = Eloc β N s * DirichletCharacter.LFunction ψ s := by
  classical
  set S : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime
  have hf := exp_log_product (he s hs).1
  rw [(he s hs).2]
  have hh := DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs
  have hg : HasProd (fun p : Nat.Primes =>
      if p ∈ S then logFactor (β p) ((p : ℕ) ^ (-s) : ℂ) else 1) (Eloc β N s) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional Nat.Primes) (s := S) (f := fun p : Nat.Primes =>
      if p ∈ S then logFactor (β p) ((p : ℕ) ^ (-s) : ℂ) else 1)
      (fun p hp => by simp only [hp, ite_false])
    rw [Finset.prod_congr rfl (fun p hp => ite_eq_left hp)] at this
    exact this
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
  refine hf.unique ((hg.mul hh).congr_fun fun p => ?_)
  have hpp := p.property
  by_cases hpS : p ∈ S
  · have hdvd : (p : ℕ) ∣ N := (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hpS)).2.1
    have hψp : ψ (p : ℕ) = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hdvd)
    simp only [hpS, ite_true, hψp, zero_mul, sub_zero, inv_one, mul_one]
  · have hcop : (p : ℕ).Coprime N := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd
      exact hpS (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨hpp, hd, NeZero.ne N⟩))
    simp only [hpS, ite_false, one_mul]
    exact logFactor_geom hr hθ hC hβ he ψ hψ hpp hcop (prime_power_lt hpp hs)

theorem zero_of_dirichlet {b : Coeff} (hb : SelbergClass b) {A : Archimedean} {m : ℕ}
    {g : ℂ → ℂ} (h : Continuation b A m g) {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (hψ : ∀ n : ℕ, 0 < n → n.Coprime N → b n = ψ n) {t : ℝ} (ht : 1 / 2 < t)
    (hg : g ((1 / 2 : ℂ) + t * I) = 0) :
    DirichletCharacter.LFunction ψ ((1 / 2 : ℂ) + t * I) = 0 := by
  obtain ⟨-, hr, ⟨θ, C, β, hθ, hC, hβ, he⟩, -⟩ := hb
  set σ₁ : ℝ := (θ + 1 / 2) / 2 with hσ₁
  set V : Set ℂ := {s | σ₁ < s.re} ∩ {s | 1 / 2 < s.im} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hconn : IsPreconnected V :=
    ((convex_halfSpace_re_gt σ₁).inter (convex_halfSpace_im_gt (1 / 2))).isPreconnected
  have hne1 : ∀ s ∈ V, s ≠ 1 := fun s hs h1 => by
    have := hs.2
    rw [h1] at this
    simp at this
    linarith
  have hEd : ∀ s ∈ V, DifferentiableAt ℂ (Eloc β N) s := by
    intro s hs
    have hall : ∀ p ∈ (N.primeFactors.subtype Nat.Prime : Finset Nat.Primes),
        DifferentiableAt ℂ (fun w : ℂ => logFactor (β p) (((p : ℕ) : ℂ) ^ (-w))) s := by
      intro p _
      have hp := p.property
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
      have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
      have hpc : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      set ρ : ℝ := ((p : ℕ) : ℝ) ^ (-σ₁)
      have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hp0 _
      have hρ : ρ < ((p : ℕ) : ℝ) ^ (-θ) :=
        Real.rpow_lt_rpow_of_exponent_lt hp1 (by rw [hσ₁]; linarith)
      have hD := localLog_diffOn hp hC.le (hβ p hp) hρ0 hρ
      have hz : ((p : ℕ) : ℂ) ^ (-s) ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, Complex.norm_natCast_cpow_of_pos hp.pos]
        have hs1 : σ₁ < s.re := hs.1
        exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by simp only [Complex.neg_re]; linarith)
      have h1 : DifferentiableAt ℂ (localLog (β p)) (((p : ℕ) : ℂ) ^ (-s)) :=
        hD.differentiableAt (isOpen_ball.mem_nhds hz)
      have h2 : DifferentiableAt ℂ (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-s)) s :=
        (differentiableAt_id.neg).const_cpow (Or.inl hpc)
      exact (h1.comp s h2).cexp
    have := DifferentiableAt.finsetProd (u := (N.primeFactors.subtype Nat.Prime : Finset Nat.Primes))
      (x := s) (f := fun (p : Nat.Primes) (w : ℂ) => logFactor (β p) (((p : ℕ) : ℂ) ^ (-w))) hall
    convert this using 1
    funext w
    simp [Eloc, Finset.prod_apply]
  have hLd : ∀ s ∈ V, DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s := fun s hs =>
    DirichletCharacter.differentiableAt_LFunction ψ s (Or.inl (hne1 s hs))
  have hf : AnalyticOnNhd ℂ (Lreg m g) V := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hVo
    have : z.im ≠ 0 := by have := hz.2; simp only [mem_ofPred_eq] at this; linarith
    exact (Lreg_diffAt h.entire m this).differentiableWithinAt
  have hk : AnalyticOnNhd ℂ (fun s => Eloc β N s * DirichletCharacter.LFunction ψ s) V := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hVo
    exact ((hEd z hz).mul (hLd z hz)).differentiableWithinAt
  set s₀ : ℂ := 2 + I
  have hs₀ : s₀ ∈ V :=
    ⟨show σ₁ < s₀.re by simp [s₀]; linarith, show (1 / 2 : ℝ) < s₀.im by simp [s₀]; norm_num⟩
  have hev : Lreg m g =ᶠ[𝓝 s₀] fun s => Eloc β N s * DirichletCharacter.LFunction ψ s := by
    have hS : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hS.mem_nhds (by simp [s₀] : s₀ ∈ {s : ℂ | 1 < s.re})] with s hs
    rw [← LSeries_eq_Eloc hr hθ hC hβ he ψ hψ hs]
    exact ((h.series s hs).LSeries_eq).symm
  set u : ℂ := (1 / 2 : ℂ) + t * I
  have hu : u ∈ V :=
    ⟨show σ₁ < u.re by simp [u]; linarith, show (1 / 2 : ℝ) < u.im by simp [u]; linarith⟩
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hk hconn hs₀ hev hu
  have hz : Lreg m g u = 0 := by
    show g u / (u - 1) ^ m = 0
    rw [show g u = 0 from hg, zero_div]
  rw [hz] at heq
  have hE0 : Eloc β N u ≠ 0 := by
    unfold Eloc logFactor
    exact Finset.prod_ne_zero_iff.mpr fun p _ => Complex.exp_ne_zero _
  exact (mul_eq_zero.mp heq.symm).resolve_left hE0

end Selberg.DegreeOne
