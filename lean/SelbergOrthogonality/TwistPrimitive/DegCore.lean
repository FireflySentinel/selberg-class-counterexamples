module

public import SelbergOrthogonality.TwistPrimitive.Isolate
public import SelbergOrthogonality.TwistPrimitive.GammaDiff
public import SelbergOrthogonality.TwistPrimitive.ZeroDiff

@[expose] public section

noncomputable section

open Complex Complex.Hadamard Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

lemma explicit_hS {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hC : Continuation a A m g) (hE : GlobalEuler a)
    (hrep : ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧ LSeries a s = cexp (∑' i, logTerm b s i))
    {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W)
    {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) (β : Nat.Primes → ℝ)
    (hδ : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ / W < |Real.log m - shf k ε|) :
    (∀ p : divisorZeroIndex₀ (xi A m g) univ, xi A m g (divisorZeroIndex₀_val p) = 0) ∧
    Summable (fun p : divisorZeroIndex₀ (xi A m g) univ =>
      lap (hS W (W ^ 4) S k β) (divisorZeroIndex₀_val p)) ∧
    2 * Real.pi * ((analyticOrderNatAt (xi A m g) 0 : ℂ) * lap (hS W (W ^ 4) S k β) 0 +
        ∑' p : divisorZeroIndex₀ (xi A m g) univ,
          lap (hS W (W ^ 4) S k β) (divisorZeroIndex₀_val p) -
        (m : ℂ) * (lap (hS W (W ^ 4) S k β) 0 + lap (hS W (W ^ 4) S k β) 1)).re =
      (∫ t : ℝ, qline ((t - W ^ 4) / W) * (∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1))) *
        (2 * Lr A t)) -
      W * (∫ u, qline u) * ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) *
        (coef b (p, k - 1) * cexp (β p * I)).re := by
  obtain ⟨hz, hs, heq⟩ := explicit_formula hC hE hrep (hS_bump hW (W ^ 4) S k β)
  refine ⟨hz, hs, ?_⟩
  rw [prime_hS hρ hW (W ^ 4) hk β hδ b, auto_zero] at heq
  have hint : ∀ t : ℝ, lap (hS W (W ^ 4) S k β) ((1 / 2 : ℝ) + t * I) *
      ((2 * (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ) =
      ((qline ((t - W ^ 4) / W) * (∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1))) *
        (2 * Lr A t) : ℝ) : ℂ) := by
    intro t
    rw [hS_line hW]
    simp only [Lr]
    push_cast
    ring
  simp_rw [hint] at heq
  rw [integral_complex_ofReal] at heq
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e2 : 2 * (Real.pi : ℂ) * ((W : ℂ) * (((∫ u, qline u) / (2 * Real.pi) : ℝ) : ℂ) *
      ∑ p ∈ S, ((Real.exp (-(freq (p, k - 1) / 2)) *
        (coef b (p, k - 1) * cexp (β p * I)).re : ℝ) : ℂ)) =
      ((W * (∫ u, qline u) * ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) *
        (coef b (p, k - 1) * cexp (β p * I)).re : ℝ) : ℂ) := by
    have hc0 : 2 * (Real.pi : ℂ) * ((W : ℂ) * (((∫ u, qline u) / (2 * Real.pi) : ℝ) : ℂ)) =
        ((W * ∫ u, qline u : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [← mul_assoc, hc0, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [e2, ← Complex.ofReal_sub] at heq
  have hre := congrArg Complex.re heq
  have e1 : ∀ w : ℂ, (2 * (Real.pi : ℂ) * w).re = 2 * Real.pi * w.re := fun w => by
    simp [Complex.mul_re]
  rw [e1, Complex.ofReal_re] at hre
  exact hre

theorem core {a1 a2 : Coeff} {A1 A2 : Archimedean} {m1 m2 : ℕ} {g1 g2 : ℂ → ℂ}
    {b1 b2 : ℕ → ℕ → ℂ}
    (h1 : Continuation a1 A1 m1 g1) (h1E : GlobalEuler a1)
    (hr1 : ∀ s : ℂ, 1 < s.re → Summable (logTerm b1 s) ∧
      LSeries a1 s = cexp (∑' i, logTerm b1 s i))
    (h1l : ∀ s, xi A1 m1 g1 s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (h2 : Continuation a2 A2 m2 g2) (h2E : GlobalEuler a2)
    (hr2 : ∀ s : ℂ, 1 < s.re → Summable (logTerm b2 s) ∧
      LSeries a2 s = cexp (∑' i, logTerm b2 s i))
    (h2l : ∀ s, xi A2 m2 g2 s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (h2s : Summable fun ρ : {ρ : ℂ // xi A2 m2 g2 ρ = 0} =>
      (analyticOrderNatAt (xi A2 m2 g2) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (S : Finset Nat.Primes) {k : ℕ} (hk : 1 ≤ k) (β : Nat.Primes → ℝ) :
    ∃ W₀ C : ℝ, ∀ W : ℝ, W₀ ≤ W →
      (∀ t : ℝ, |t - W ^ 4| ≤ W ^ 2 / 4 →
        analyticOrderNatAt (xi A2 m2 g2) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≤
          analyticOrderNatAt (xi A1 m1 g1) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) →
      ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) *
          ((coef b1 (p, k - 1) - coef b2 (p, k - 1)) * cexp (β p * I)).re ≤
        2 * Lr A1 (W ^ 4) - 2 * Lr A2 (W ^ 4) + C / W := by
  obtain ⟨ρ₁, hρ₁0, hρ₁⟩ := auto_support
  obtain ⟨δ, hδ0, hδ⟩ := sep (sgns S) (shf k)
  obtain ⟨C₄, hC₄0, hC₄⟩ := auto_bump.decay_poly 4 (1 / 2)
  obtain ⟨C₁₀, hC₁₀0, hC₁₀⟩ := qline_decay 10
  obtain ⟨K1, hK1, hG1⟩ := Lr_bound A1
  obtain ⟨K2, hK2, hG2⟩ := Lr_bound A2
  obtain ⟨L1, T1, hL1, hT1, hLip1⟩ := Lr_lip A1
  obtain ⟨L2, T2, hL2, hT2, hLip2⟩ := Lr_lip A2
  set K := 2 * (K1 + K2 + L1 + L2) with hK
  have hK0 : 0 ≤ K := by positivity
  set T₀ := max T1 T2 with hT₀
  set P : ℝ → ℝ := fun t => ∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1)) with hP
  set B : ℝ := 2 ^ S.card with hB
  have hB0 : 0 ≤ B := by positivity
  set E : ℝ := C₄ * ∏ p : S, (1 + Real.exp (lom k p.1 / 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  set Q₀ := ∫ u, qline u with hQ₀
  have hQ₀0 : 0 < Q₀ := qline_integral_pos
  set QP := ∫ u, qline u * (1 + u ^ 2) ^ 2 with hQP
  have hQP0 : 0 ≤ QP := integral_nonneg fun u => mul_nonneg (qline_nonneg u) (by positivity)
  set Sg2 := ∑' ρ : {ρ : ℂ // xi A2 m2 g2 ρ = 0},
    (analyticOrderNatAt (xi A2 m2 g2) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 with hSg2
  have hSg20 : 0 ≤ Sg2 := tsum_nonneg fun ρ => by positivity
  set N₀ : ℝ := (analyticOrderNatAt (xi A1 m1 g1) 0 : ℝ) + analyticOrderNatAt (xi A2 m2 g2) 0 +
    analyticOrderNatAt (xi A1 m1 g1) 1 + analyticOrderNatAt (xi A2 m2 g2) 1 + 2 * m1 + 2 * m2
    with hN₀
  have hN₀0 : 0 ≤ N₀ := by positivity
  refine ⟨max (max 1 T₀) (ρ₁ / δ + 1),
    (B * (64 * K) * QP + 2 * Real.pi * (N₀ * E) +
      2 * Real.pi * (B * (16 * 261 ^ 2 * C₁₀) * Sg2)) / Q₀, fun W hW hdom => ?_⟩
  rw [max_le_iff, max_le_iff] at hW
  obtain ⟨⟨hW1, hWT⟩, hWδ⟩ := hW
  have hW0 : 0 < W := by linarith
  have hW4 : W ≤ W ^ 4 := le_self_pow₀ hW1 (by norm_num)
  have hWT4 : T₀ ≤ W ^ 4 := le_trans hWT hW4
  have hδW : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ₁ / W < |Real.log m - shf k ε| := by
    intro ε hε m hm
    refine lt_of_lt_of_le ?_ (hδ ε hε m hm)
    rw [div_lt_iff₀ hW0]
    have e : δ * (ρ₁ / δ + 1) = ρ₁ + δ := by field_simp
    have := mul_le_mul_of_nonneg_left hWδ hδ0.le
    linarith
  obtain ⟨hz1, hs1, he1⟩ := explicit_hS h1 h1E hr1 hρ₁ hW0 hk β hδW
  obtain ⟨hz2, hs2, he2⟩ := explicit_hS h2 h2E hr2 hρ₁ hW0 hk β hδW
  set H := lap (hS W (W ^ 4) S k β) with hHdef
  have hH0 : ‖H 0‖ ≤ E := norm_lap_hS_le hC₄ hW1 _ S k β (by norm_num)
  have hH1 : ‖H 1‖ ≤ E := norm_lap_hS_le hC₄ hW1 _ S k β (by norm_num)
  set g : ℝ → ℝ := fun t => 2 * Lr A1 t - 2 * Lr A2 t with hg
  have hgc : Continuous g :=
    (continuous_const.mul (Lr_continuous A1)).sub (continuous_const.mul (Lr_continuous A2))
  have hG0 : ∀ t, |g t| ≤ K * (2 + |t|) := by
    intro t
    have a1 := hG1 t
    have a2 := hG2 t
    have h2t : 0 ≤ 2 + |t| := by positivity
    calc |g t| ≤ 2 * |Lr A1 t| + 2 * |Lr A2 t| := by
          simp only [hg]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * (K1 * (2 + |t|)) + 2 * (K2 * (2 + |t|)) := by linarith
      _ ≤ K * (2 + |t|) := by
          have : 0 ≤ 2 * (L1 + L2) * (2 + |t|) := by positivity
          rw [hK]
          linarith
  have hG2' : ∀ Y, T₀ ≤ Y → ∀ t, |t - Y| ≤ Y / 2 → |g t - g Y| ≤ K * |t - Y| / Y := by
    intro Y hY t ht
    have hY1 : T1 ≤ Y := le_trans (le_max_left _ _) hY
    have hY2 : T2 ≤ Y := le_trans (le_max_right _ _) hY
    have hY0 : 0 < Y := lt_of_lt_of_le hT1 hY1
    have a1 := hLip1 Y hY1 t ht
    have a2 := hLip2 Y hY2 t ht
    have hx : 0 ≤ |t - Y| / Y := by positivity
    calc |g t - g Y| ≤ 2 * |Lr A1 t - Lr A1 Y| + 2 * |Lr A2 t - Lr A2 Y| := by
          simp only [hg]
          have e : 2 * Lr A1 t - 2 * Lr A2 t - (2 * Lr A1 Y - 2 * Lr A2 Y) =
              2 * (Lr A1 t - Lr A1 Y) - 2 * (Lr A2 t - Lr A2 Y) := by ring
          rw [e]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * (L1 * |t - Y| / Y) + 2 * (L2 * |t - Y| / Y) := by linarith
      _ ≤ K * |t - Y| / Y := by
          rw [hK]
          have e1 : L1 * |t - Y| / Y = L1 * (|t - Y| / Y) := by ring
          have e2 : L2 * |t - Y| / Y = L2 * (|t - Y| / Y) := by ring
          have e3 : 2 * (K1 + K2 + L1 + L2) * |t - Y| / Y =
              2 * (K1 + K2 + L1 + L2) * (|t - Y| / Y) := by ring
          rw [e1, e2, e3]
          have : 0 ≤ 2 * (K1 + K2) * (|t - Y| / Y) := by positivity
          linarith
  have hPc : Continuous P := continuous_finsetProd _ fun p _ =>
    continuous_const.add (Real.continuous_cos.comp ((continuous_id.mul continuous_const).add
      continuous_const))
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun p _ => by
    linarith [Real.neg_one_le_cos (t * lom k p.1 + β p.1)]
  have hPB : ∀ t, P t ≤ B := fun t => by
    calc P t ≤ ∏ _p : S, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun p _ => by linarith [Real.neg_one_le_cos (t * lom k p.1 + β p.1)])
            (fun p _ => by linarith [Real.cos_le_one (t * lom k p.1 + β p.1)])
      _ = B := by simp [hB]
  obtain ⟨hIg, hIr, hGerr⟩ := gamma_err hgc hK0 hG0 hG2' hPc hP0 hPB hW1 hWT4
  have hcomp : ∀ (A : Archimedean) (KA L T : ℝ), 0 ≤ KA → 0 ≤ L → 0 < T →
      (∀ t, |Lr A t| ≤ KA * (2 + |t|)) →
      (∀ Y, T ≤ Y → ∀ t, |t - Y| ≤ Y / 2 → |Lr A t - Lr A Y| ≤ L * |t - Y| / Y) →
      T ≤ W ^ 4 →
      Integrable fun t => qline ((t - W ^ 4) / W) * P t * (2 * Lr A t) := by
    intro A KA L T hKA hL hT hb hl hTW
    have hc : Continuous fun t => 2 * Lr A t := continuous_const.mul (Lr_continuous A)
    refine (gamma_err (g := fun t => 2 * Lr A t) hc (K := 2 * (KA + L)) (T₀ := T) (by positivity)
      (fun t => ?_) (fun Y hY t ht => ?_) hPc hP0 hPB hW1 hTW).1
    · rw [abs_mul, abs_two]
      have := hb t
      have : 0 ≤ L * (2 + |t|) := by positivity
      linarith
    · have hY0 : 0 < Y := lt_of_lt_of_le hT hY
      have := hl Y hY t ht
      have e : 2 * Lr A t - 2 * Lr A Y = 2 * (Lr A t - Lr A Y) := by ring
      rw [e, abs_mul, abs_two]
      have hx : 0 ≤ |t - Y| / Y := by positivity
      have e1 : L * |t - Y| / Y = L * (|t - Y| / Y) := by ring
      have e3 : 2 * (KA + L) * |t - Y| / Y = 2 * (KA + L) * (|t - Y| / Y) := by ring
      rw [e1] at this
      rw [e3]
      have : 0 ≤ KA * (|t - Y| / Y) := by positivity
      linarith
  have hI1 := hcomp A1 K1 L1 T1 hK1 hL1 hT1 hG1 hLip1 (le_trans (le_max_left _ _) hWT4)
  have hI2 := hcomp A2 K2 L2 T2 hK2 hL2 hT2 hG2 hLip2 (le_trans (le_max_right _ _) hWT4)
  have hIsub : (∫ t, qline ((t - W ^ 4) / W) * P t * (2 * Lr A1 t)) -
      (∫ t, qline ((t - W ^ 4) / W) * P t * (2 * Lr A2 t)) =
      ∫ t, qline ((t - W ^ 4) / W) * P t * g t := by
    rw [← integral_sub hI1 hI2]
    congr 1
    funext t
    simp only [hg]
    ring
  have hrint : ∫ t, qline ((t - W ^ 4) / W) * P t = W * Q₀ := by
    have h := integral_hS_line hρ₁ hW0 (W ^ 4) hk β hδW
    have e : ∀ t : ℝ, lap (hS W (W ^ 4) S k β) ((1 / 2 : ℝ) + t * I) =
        ((qline ((t - W ^ 4) / W) * P t : ℝ) : ℂ) := fun t => hS_line hW0 _ S k β t
    simp_rw [e] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hzd := zero_diff_lower (xi_differentiable h1) (xi_differentiable h2) hs1 hs2 h1l h2l hW1
    (R := fun t => qline ((t - W ^ 4) / W) * P t) (fun t => hS_line hW0 _ S k β t) hB0
    (fun t => (hS_line_bound W (W ^ 4) S k β t).2) (fun t => (hS_line_bound W (W ^ 4) S k β t).1)
    hH1 hdom h2s hC₁₀
  set Z1 := (analyticOrderNatAt (xi A1 m1 g1) 0 : ℂ) * H 0 +
    ∑' p : divisorZeroIndex₀ (xi A1 m1 g1) univ, H (divisorZeroIndex₀_val p) -
    (m1 : ℂ) * (H 0 + H 1) with hZ1
  set Z2 := (analyticOrderNatAt (xi A2 m2 g2) 0 : ℂ) * H 0 +
    ∑' p : divisorZeroIndex₀ (xi A2 m2 g2) univ, H (divisorZeroIndex₀_val p) -
    (m2 : ℂ) * (H 0 + H 1) with hZ2
  have hZre : Z1.re - Z2.re = ((∑' p : divisorZeroIndex₀ (xi A1 m1 g1) univ,
      H (divisorZeroIndex₀_val p)) - ∑' p : divisorZeroIndex₀ (xi A2 m2 g2) univ,
        H (divisorZeroIndex₀_val p)).re +
      ((analyticOrderNatAt (xi A1 m1 g1) 0 : ℝ) - analyticOrderNatAt (xi A2 m2 g2) 0) * (H 0).re -
      ((m1 : ℝ) - m2) * ((H 0).re + (H 1).re) := by
    simp only [hZ1, hZ2, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im]
    ring
  have hr0 := abs_le.1 ((Complex.abs_re_le_norm (H 0)).trans hH0)
  have hr1 := abs_le.1 ((Complex.abs_re_le_norm (H 1)).trans hH1)
  have ho10 : (0 : ℝ) ≤ analyticOrderNatAt (xi A1 m1 g1) 0 := Nat.cast_nonneg _
  have ho20 : (0 : ℝ) ≤ analyticOrderNatAt (xi A2 m2 g2) 0 := Nat.cast_nonneg _
  have ho11 : (0 : ℝ) ≤ analyticOrderNatAt (xi A1 m1 g1) 1 := Nat.cast_nonneg _
  have ho21 : (0 : ℝ) ≤ analyticOrderNatAt (xi A2 m2 g2) 1 := Nat.cast_nonneg _
  have hm1 : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
  have hm2 : (0 : ℝ) ≤ m2 := Nat.cast_nonneg _
  have hq1 : -(((analyticOrderNatAt (xi A1 m1 g1) 0 : ℝ) - analyticOrderNatAt (xi A2 m2 g2) 0) *
      (H 0).re) ≤ ((analyticOrderNatAt (xi A1 m1 g1) 0 : ℝ) + analyticOrderNatAt (xi A2 m2 g2) 0) *
        E := by
    have := mul_le_mul_of_nonneg_left (show -(H 0).re ≤ E by linarith) ho10
    have := mul_le_mul_of_nonneg_left hr0.2 ho20
    linarith
  have hq2 : ((m1 : ℝ) - m2) * ((H 0).re + (H 1).re) ≤ ((m1 : ℝ) + m2) * (2 * E) := by
    have := mul_le_mul_of_nonneg_left (show (H 0).re + (H 1).re ≤ 2 * E by linarith) hm1
    have := mul_le_mul_of_nonneg_left (show -((H 0).re + (H 1).re) ≤ 2 * E by linarith) hm2
    linarith
  have hzlow : -(Z1.re - Z2.re) ≤ N₀ * E + B * (16 * 261 ^ 2 * C₁₀) / W ^ 2 * Sg2 := by
    rw [hZre]
    have : N₀ * E = ((analyticOrderNatAt (xi A1 m1 g1) 1 : ℝ) + analyticOrderNatAt (xi A2 m2 g2) 1) * E +
        ((analyticOrderNatAt (xi A1 m1 g1) 0 : ℝ) + analyticOrderNatAt (xi A2 m2 g2) 0) * E +
        ((m1 : ℝ) + m2) * (2 * E) := by rw [hN₀]; ring
    linarith
  set s1 := ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) * (coef b1 (p, k - 1) * cexp (β p * I)).re
  set s2 := ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) * (coef b2 (p, k - 1) * cexp (β p * I)).re
  have hT : ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) *
      ((coef b1 (p, k - 1) - coef b2 (p, k - 1)) * cexp (β p * I)).re = s1 - s2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sub_mul, Complex.sub_re]
    ring
  rw [hT]
  have hmain : W * Q₀ * (s1 - s2) =
      (∫ t, qline ((t - W ^ 4) / W) * P t * g t) - 2 * Real.pi * (Z1.re - Z2.re) := by
    rw [← hIsub]
    linarith [he1, he2]
  set gY := 2 * Lr A1 (W ^ 4) - 2 * Lr A2 (W ^ 4) with hgY
  rw [hrint] at hGerr
  have hgerr := (abs_le.1 hGerr).2
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
  have hpi := Real.pi_pos
  have hX1 : B * (64 * K) * QP / W ^ 2 ≤ B * (64 * K) * QP :=
    div_le_self (by positivity) hW2
  have hX2 : B * (16 * 261 ^ 2 * C₁₀) / W ^ 2 * Sg2 ≤ B * (16 * 261 ^ 2 * C₁₀) * Sg2 := by
    gcongr
    exact div_le_self (by positivity) hW2
  have key : W * Q₀ * (s1 - s2 - gY) ≤ Q₀ * ((B * (64 * K) * QP + 2 * Real.pi * (N₀ * E) +
      2 * Real.pi * (B * (16 * 261 ^ 2 * C₁₀) * Sg2)) / Q₀) := by
    rw [mul_div_cancel₀ _ hQ₀0.ne']
    have h3 : W * Q₀ * (s1 - s2 - gY) = W * Q₀ * (s1 - s2) - gY * (W * Q₀) := by ring
    rw [h3, hmain]
    have h4 := mul_le_mul_of_nonneg_left hzlow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h5 := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hgg : g (W ^ 4) = gY := rfl
    rw [hgg] at hgerr
    linarith
  have key2 : W * (s1 - s2 - gY) ≤ (B * (64 * K) * QP + 2 * Real.pi * (N₀ * E) +
      2 * Real.pi * (B * (16 * 261 ^ 2 * C₁₀) * Sg2)) / Q₀ := by
    have : Q₀ * (W * (s1 - s2 - gY)) ≤ Q₀ * ((B * (64 * K) * QP + 2 * Real.pi * (N₀ * E) +
        2 * Real.pi * (B * (16 * 261 ^ 2 * C₁₀) * Sg2)) / Q₀) := by
      have e : Q₀ * (W * (s1 - s2 - gY)) = W * Q₀ * (s1 - s2 - gY) := by ring
      rw [e]
      exact key
    exact le_of_mul_le_mul_left this hQ₀0
  have : s1 - s2 - gY ≤ (B * (64 * K) * QP + 2 * Real.pi * (N₀ * E) +
      2 * Real.pi * (B * (16 * 261 ^ 2 * C₁₀) * Sg2)) / Q₀ / W := by
    rw [le_div_iff₀ hW0]
    linarith
  linarith

end Selberg.Explicit
