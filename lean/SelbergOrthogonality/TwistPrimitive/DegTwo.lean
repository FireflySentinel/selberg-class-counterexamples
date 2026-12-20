module

public import SelbergOrthogonality.TwistPrimitive.DegBound
public import SelbergOrthogonality.TwistPrimitive.DegOrder

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

theorem coef_re_eq {aM b : Coeff} {AM Ab : Archimedean} {mM mb : ℕ} {gM gb : ℂ → ℂ}
    {bM bb : ℕ → ℕ → ℂ}
    (hM : Continuation aM AM mM gM) (hME : GlobalEuler aM)
    (hrM : ∀ s : ℂ, 1 < s.re → Summable (logTerm bM s) ∧
      LSeries aM s = cexp (∑' i, logTerm bM s i))
    (hMl : ∀ s, xi AM mM gM s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hMs : Summable fun ρ : {ρ : ℂ // xi AM mM gM ρ = 0} =>
      (analyticOrderNatAt (xi AM mM gM) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hb : Continuation b Ab mb gb) (hbE : GlobalEuler b)
    (hrb : ∀ s : ℂ, 1 < s.re → Summable (logTerm bb s) ∧
      LSeries b s = cexp (∑' i, logTerm bb s i))
    (hbl : ∀ s, xi Ab mb gb s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hbs : Summable fun ρ : {ρ : ℂ // xi Ab mb gb ρ = 0} =>
      (analyticOrderNatAt (xi Ab mb gb) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hord : ∀ t : ℝ, analyticOrderNatAt (xi AM mM gM) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      analyticOrderNatAt (xi Ab mb gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
    (p : Nat.Primes) {k : ℕ} (hk : 1 ≤ k) (β₀ : ℝ) :
    ((coef bM (p, k - 1) - coef bb (p, k - 1)) * cexp ((β₀ : ℂ) * I)).re = 0 := by
  have hπ : ∀ w : ℂ, (w * cexp (((β₀ + Real.pi : ℝ) : ℂ) * I)).re =
      -(w * cexp ((β₀ : ℂ) * I)).re := by
    intro w
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      show w * (cexp (↑β₀ * I) * -1) = -(w * cexp (↑β₀ * I)) by ring, Complex.neg_re]
  have hneg : ∀ u v c : ℂ, ((u - v) * c).re = -((v - u) * c).re := by
    intro u v c
    rw [← neg_sub, neg_mul, Complex.neg_re]
  obtain ⟨W1, C1, h1⟩ := core hM hME hrM hMl hb hbE hrb hbl hbs {p} hk (fun _ => β₀)
  obtain ⟨W2, C2, h2⟩ := core hM hME hrM hMl hb hbE hrb hbl hbs {p} hk
    (fun _ => β₀ + Real.pi)
  obtain ⟨W3, C3, h3⟩ := core hb hbE hrb hbl hM hME hrM hMl hMs {p} hk (fun _ => β₀)
  obtain ⟨W4, C4, h4⟩ := core hb hbE hrb hbl hM hME hrM hMl hMs {p} hk
    (fun _ => β₀ + Real.pi)
  set e := Real.exp (-(freq (p, k - 1) / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  set y := ((coef bM (p, k - 1) - coef bb (p, k - 1)) * cexp ((β₀ : ℂ) * I)).re with hy
  set A := |C1| + |C2| + |C3| + |C4| with hA
  have key : ∀ W : ℝ, max (max (max W1 W2) (max W3 W4)) 1 ≤ W → |e * y| ≤ A / W := by
    intro W hW
    simp only [max_le_iff] at hW
    obtain ⟨⟨⟨hW1, hW2⟩, hW3, hW4⟩, hW0⟩ := hW
    have hWp : 0 < W := by linarith
    have i1 := h1 W hW1 (fun t _ => (hord t).ge)
    have i2 := h2 W hW2 (fun t _ => (hord t).ge)
    have i3 := h3 W hW3 (fun t _ => (hord t).le)
    have i4 := h4 W hW4 (fun t _ => (hord t).le)
    simp only [Finset.sum_singleton] at i1 i2 i3 i4
    rw [hπ] at i2
    rw [hneg] at i3
    rw [hneg, hπ] at i4
    have c1 : C1 / W ≤ |C1| / W := div_le_div_of_nonneg_right (le_abs_self _) hWp.le
    have c2 : C2 / W ≤ |C2| / W := div_le_div_of_nonneg_right (le_abs_self _) hWp.le
    have c3 : C3 / W ≤ |C3| / W := div_le_div_of_nonneg_right (le_abs_self _) hWp.le
    have c4 : C4 / W ≤ |C4| / W := div_le_div_of_nonneg_right (le_abs_self _) hWp.le
    have d1 : 0 ≤ |C1| / W := by positivity
    have d2 : 0 ≤ |C2| / W := by positivity
    have d3 : 0 ≤ |C3| / W := by positivity
    have d4 : 0 ≤ |C4| / W := by positivity
    have hAW : A / W = |C1| / W + |C2| / W + |C3| / W + |C4| / W := by
      rw [hA]
      ring
    rw [abs_le, hAW]
    constructor <;> nlinarith
  have hey : e * y = 0 := by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
    set W := max (max (max (max W1 W2) (max W3 W4)) 1) (A / η) with hWdef
    have hW := key W (le_max_left _ _)
    have hW1 : 1 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
    have hWp : 0 < W := by linarith
    have hA0 : 0 ≤ A := by positivity
    have : A / W ≤ η := by
      rw [div_le_iff₀ hWp]
      have := (div_le_iff₀ hη).1 (le_max_right _ _ : A / η ≤ W)
      linarith
    linarith
  rcases mul_eq_zero.1 hey with h | h
  · exact absurd h he0.ne'
  · exact h

theorem coef_eq {aM b : Coeff} {AM Ab : Archimedean} {mM mb : ℕ} {gM gb : ℂ → ℂ}
    {bM bb : ℕ → ℕ → ℂ}
    (hM : Continuation aM AM mM gM) (hME : GlobalEuler aM)
    (hrM : ∀ s : ℂ, 1 < s.re → Summable (logTerm bM s) ∧
      LSeries aM s = cexp (∑' i, logTerm bM s i))
    (hMl : ∀ s, xi AM mM gM s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hMs : Summable fun ρ : {ρ : ℂ // xi AM mM gM ρ = 0} =>
      (analyticOrderNatAt (xi AM mM gM) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hb : Continuation b Ab mb gb) (hbE : GlobalEuler b)
    (hrb : ∀ s : ℂ, 1 < s.re → Summable (logTerm bb s) ∧
      LSeries b s = cexp (∑' i, logTerm bb s i))
    (hbl : ∀ s, xi Ab mb gb s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hbs : Summable fun ρ : {ρ : ℂ // xi Ab mb gb ρ = 0} =>
      (analyticOrderNatAt (xi Ab mb gb) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hord : ∀ t : ℝ, analyticOrderNatAt (xi AM mM gM) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      analyticOrderNatAt (xi Ab mb gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
    (p : Nat.Primes) (n : ℕ) : bM p (n + 1) = bb p (n + 1) := by
  have hk : 1 ≤ n + 1 := by omega
  have r0 := coef_re_eq hM hME hrM hMl hMs hb hbE hrb hbl hbs hord p hk 0
  have r1 := coef_re_eq hM hME hrM hMl hMs hb hbE hrb hbl hbs hord p hk (Real.pi / 2)
  have hI : cexp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [hI, Complex.mul_I_re, neg_eq_zero] at r1
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at r0
  have hz : coef bM (p, n + 1 - 1) - coef bb (p, n + 1 - 1) = 0 := Complex.ext (by simpa using r0)
    (by simpa using r1)
  simp only [Nat.add_sub_cancel, coef] at hz
  have hf : (freq (p, n) : ℂ) ≠ 0 := by
    have := log_two_le_freq (p, n)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact_mod_cast (show freq (p, n) ≠ 0 by linarith)
  rw [← sub_mul] at hz
  exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right hf)

theorem deg_two {aM b : Coeff} {AM Ab : Archimedean} {mM mb : ℕ} {gM gb : ℂ → ℂ}
    (hM : Continuation aM AM mM gM) (hME : GlobalEuler aM)
    (hMl : ∀ s, xi AM mM gM s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hMs : Summable fun ρ : {ρ : ℂ // xi AM mM gM ρ = 0} =>
      (analyticOrderNatAt (xi AM mM gM) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hb : Continuation b Ab mb gb) (hbE : GlobalEuler b)
    (hbl : ∀ s, xi Ab mb gb s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hbs : Summable fun ρ : {ρ : ℂ // xi Ab mb gb ρ = 0} =>
      (analyticOrderNatAt (xi Ab mb gb) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hd : Ab.degree = AM.degree)
    (hw : ∀ W₀ : ℝ, ∃ W, W₀ ≤ W ∧ ∀ t : ℝ, |t - W ^ 4| ≤ W ^ 2 / 4 →
      analyticOrderNatAt (xi Ab mb gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≤
        analyticOrderNatAt (xi AM mM gM) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :
    b = aM := by
  obtain ⟨θM, CM, bM, hθM, -, hbndM, hrM⟩ := id hME
  obtain ⟨θb, Cb, bb, hθb, -, hbndb, hrb⟩ := id hbE
  obtain ⟨B, hB⟩ := fiber_bound hM hME hrM hMl hb hbE hrb hbl hbs hd hw
  have hsum := summable_diff hθM hθb hbndM hbndb hB
  have hord : ∀ t : ℝ, analyticOrderNatAt (xi AM mM gM) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      analyticOrderNatAt (xi Ab mb gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := fun t =>
    ord_line hM hME hrM hb hbE hrb hsum _ (by simp)
  have hbeq := coef_eq hM hME hrM hMl hMs hb hbE hrb hbl hbs hord
  have hlog : ∀ s, logTerm bM s = logTerm bb s := by
    intro s
    funext i
    simp only [logTerm]
    rw [hbeq i.1 i.2]
  have h₁ : LSeries.abscissaOfAbsConv b < ⊤ :=
    (LSeriesSummable.abscissaOfAbsConv_le (s := 2) (hb.series 2 (by norm_num)).summable).trans_lt
      (EReal.coe_lt_top _)
  have h₂ : LSeries.abscissaOfAbsConv aM < ⊤ :=
    (LSeriesSummable.abscissaOfAbsConv_le (s := 2) (hM.series 2 (by norm_num)).summable).trans_lt
      (EReal.coe_lt_top _)
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  apply LSeries.eq_of_LSeries_eventually_eq h₁ h₂ _ hn
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hs : 1 < ((x : ℂ)).re := by simpa using hx
  rw [(hrb _ hs).2, (hrM _ hs).2, hlog]

end Selberg.Explicit
