module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Theorems.Riemann
public import SelbergOrthogonality.NearOne.StartZeros
public import SelbergOrthogonality.NearOne.StartSel
public import SelbergOrthogonality.NearOne.StartReal
public import SelbergOrthogonality.NearOne.StartPos
public import SelbergOrthogonality.NearOne.TraceLoc
public import SelbergOrthogonality.Positive.Band
public import SelbergOrthogonality.Positive.Phi
public import SelbergOrthogonality.Positive.FEPhi
public import SelbergOrthogonality.Positive.Kernel
public import SelbergOrthogonality.TwistThetaTests
public import SelbergOrthogonality.Positive.R0Inst
public import SelbergOrthogonality.Positive.R0Rho
public import SelbergOrthogonality.Positive.BuSum
public import SelbergOrthogonality.Positive.ThetaInst
public import SelbergOrthogonality.Positive.RhoPoly

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexConjugate

namespace Selberg.Positive

def HSym (a : Coeff) (d k : ℕ) (Q : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ y > 0, twistTheta a (Phi d) Q y -
      ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ) =
    ((y⁻¹ : ℝ) : ℂ) * (twistTheta a (Phi d) Q y⁻¹ -
      ((y * ∑ j ∈ Finset.range k, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ))

theorem exists_large {θ β C M : ℝ} (hβθ : β < θ) (hC : 0 ≤ C) :
    ∃ P : ℝ, 3 ≤ P ∧ ∀ x : ℝ, P ≤ x →
      16 * C * (1 + Real.log x) ^ 6 * x ^ (-θ) ≤ x ^ (-β) ∧ 4 * M * x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  set κ := θ - β with hκ
  have hκ0 : 0 < κ := by linarith
  set a := κ / 12 with ha
  have ha0 : 0 < a := by positivity
  set K := 16 * C * (1 + 1 / a) ^ 6 with hK
  have hK0 : 0 ≤ K := by positivity
  set M' := max 0 (4 * M) with hM'
  have hM'0 : 0 ≤ M' := le_max_left _ _
  refine ⟨max 3 (max (K ^ (2 / κ)) (M' ^ 2)), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  constructor
  · have hlog : 1 + Real.log x ≤ (1 + 1 / a) * x ^ a := by
      have h1 := Real.log_le_rpow_div hx0.le ha0
      have h2 : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha0.le
      have h3 : (1 + 1 / a) * x ^ a = x ^ a + x ^ a / a := by field_simp
      linarith
    have hlog0 : 0 ≤ 1 + Real.log x := by
      have := Real.log_nonneg hx1
      linarith
    have h6 : (1 + Real.log x) ^ 6 ≤ (1 + 1 / a) ^ 6 * x ^ (κ / 2) := by
      calc (1 + Real.log x) ^ 6 ≤ ((1 + 1 / a) * x ^ a) ^ 6 := pow_le_pow_left₀ hlog0 hlog 6
        _ = (1 + 1 / a) ^ 6 * x ^ (κ / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ a) 6, ← Real.rpow_mul hx0.le, ha]
          congr 2
          push_cast
          ring
    have hKx : K ≤ x ^ (κ / 2) := by
      have hP : K ^ (2 / κ) ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      calc K = (K ^ (2 / κ)) ^ (κ / 2) := by
            rw [← Real.rpow_mul hK0, show 2 / κ * (κ / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ x ^ (κ / 2) := Real.rpow_le_rpow (by positivity) hP (by positivity)
    calc 16 * C * (1 + Real.log x) ^ 6 * x ^ (-θ)
        ≤ 16 * C * ((1 + 1 / a) ^ 6 * x ^ (κ / 2)) * x ^ (-θ) := by gcongr
      _ = K * (x ^ (κ / 2) * x ^ (-θ)) := by rw [hK]; ring
      _ ≤ x ^ (κ / 2) * (x ^ (κ / 2) * x ^ (-θ)) := by gcongr
      _ = x ^ (-β) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          rw [hκ]
          ring
  · have hP : M' ^ 2 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hM'x : M' ≤ x ^ (1 / 2 : ℝ) := by
      calc M' = (M' ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM'0]
            norm_num
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hP (by norm_num)
    have h4 : 4 * M ≤ x ^ (1 / 2 : ℝ) := (le_max_right 0 (4 * M)).trans hM'x
    have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one hpos]
    exact h4

theorem L_bounds {ℓ n m : ℕ} (hℓ : 2 ≤ ℓ) (hn3 : 3 ≤ n) (hnm : 3 * m ≤ n) :
    (ℓ : ℝ) < ((ℓ : ℝ) ^ n) ^ (7 / 20 : ℝ) ∧ (2 : ℝ) ^ m ≤ ((ℓ : ℝ) ^ n) ^ (7 / 20 : ℝ) := by
  have hℓ1 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  rw [← Real.rpow_natCast (ℓ : ℝ) n, ← Real.rpow_mul hℓ0]
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnm' : (3 : ℝ) * m ≤ n := by exact_mod_cast hnm
  have hx1 : (1 : ℝ) < (n : ℝ) * (7 / 20) := by linarith
  have hxm : (m : ℝ) ≤ (n : ℝ) * (7 / 20) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  constructor
  · calc (ℓ : ℝ) = ℓ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < ℓ ^ ((n : ℝ) * (7 / 20)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hx1
  · calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (ℓ : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow (by norm_num) hℓ1 (by positivity)
      _ ≤ ℓ ^ ((n : ℝ) * (7 / 20)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hxm

theorem trace_im {k : ℕ} {Z : Finset ℂ} (hZ : ∀ z ∈ Z, conj z ∈ Z) (p : ℕ) :
    (NearOne.trace k Z p).im = 0 := by
  have hs : conj (∑ z ∈ Z, (p : ℂ) ^ (-z)) = ∑ z ∈ Z, (p : ℂ) ^ (-z) := by
    rw [map_sum]
    have e : ∀ z : ℂ, conj ((p : ℂ) ^ (-z)) = (p : ℂ) ^ (-conj z) := fun z => NearOne.cz_conj z p
    simp_rw [e]
    exact Finset.sum_nbij' (fun z => conj z) (fun z => conj z) (fun z hz => hZ z hz)
      (fun z hz => hZ z hz) (fun z _ => Complex.conj_conj z) (fun z _ => Complex.conj_conj z)
      (fun z _ => rfl)
  have him := Complex.conj_eq_iff_im.mp hs
  simp [NearOne.trace, him]

theorem norm_trace_le {k N : ℕ} {Z : Finset ℂ} (hN : Z.card ≤ N) (hZ : ∀ z ∈ Z, 0 ≤ z.re)
    {p : ℕ} (hp : p.Prime) : ‖NearOne.trace k Z p‖ ≤ k + N := by
  unfold NearOne.trace
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ Z, ‖(p : ℂ) ^ (-z)‖ ≤ ∑ _z ∈ Z, (1 : ℝ) := Finset.sum_le_sum fun z hz => by
        rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
          (by linarith [hZ z hz])
    _ = Z.card := by simp
    _ ≤ N := by exact_mod_cast hN

theorem TraceFam.mono {n : ℕ} {t ρ CW CW' : ℝ} {v : ℝ → Fin n → ℂ}
    (h : NearOne.TraceFam n t ρ CW v) (h0 : 0 ≤ CW) (hle : CW ≤ CW') :
    NearOne.TraceFam n t ρ CW' v :=
  ⟨h.norm, h.det, h.real, h.tr, h.c1, fun b b' hb hb' k hk => (h.lip b b' hb hb' k hk).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle k) (abs_nonneg _))⟩

theorem log_rpow_le_one {x : ℝ} (hx : 3 ≤ x) : Real.log x ^ (-(3 : ℝ)) ≤ 1 := by
  have h1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)

theorem cb_bounds {θ δ C M P Q x : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) (hQ1 : 1 ≤ Q)
    (hP3 : 3 ≤ P) (hC : 0 ≤ C)
    (hP : 16 * C * (1 + Real.log x) ^ 6 * x ^ (-θ) ≤ x ^ (-(27 / 7 * δ)) ∧
      4 * M * x ^ (-(1 / 2 : ℝ)) ≤ 1)
    (hPx : P ≤ x) (hLx : Q ^ (7 / 20 : ℝ) ≤ x) :
    x ^ (-θ) * (C * Real.log x ^ (-(3 : ℝ))) ≤ C * x ^ (-θ) ∧
      16 * (1 + Real.log x) ^ 6 * (x ^ (-θ) * (C * Real.log x ^ (-(3 : ℝ)))) ≤
        Q ^ (-δ) * x ^ (-δ) ∧
      x ^ (-θ) * (C * Real.log x ^ (-(3 : ℝ))) ≤ Q ^ (-δ) / 16 ∧
      4 * M * x ^ (-(1 - δ)) ≤ 1 := by
  have hQ0 : 0 < Q := by linarith
  have hx3 : (3 : ℝ) ≤ x := hP3.trans hPx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨h1, h2⟩ := hP
  have hl3 := log_rpow_le_one hx3
  have hl0 : 0 ≤ Real.log x ^ (-(3 : ℝ)) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hxθ : 0 ≤ x ^ (-θ) := Real.rpow_nonneg hx0.le _
  set cb := x ^ (-θ) * (C * Real.log x ^ (-(3 : ℝ))) with hcb
  have hcb1 : cb ≤ C * x ^ (-θ) := by
    calc cb ≤ x ^ (-θ) * (C * 1) := by rw [hcb]; gcongr
      _ = C * x ^ (-θ) := by ring
  have hcb0 : 0 ≤ cb := by positivity
  have hlog1 : 1 ≤ (1 + Real.log x) ^ 6 := one_le_pow₀ (by linarith [Real.log_nonneg hx1])
  have hQp : x ^ (-(20 / 7 * δ)) ≤ Q ^ (-δ) := by
    have e : Q ^ (-δ) = (Q ^ (7 / 20 : ℝ)) ^ (-(20 / 7 * δ)) := by
      rw [← Real.rpow_mul hQ0.le]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ0 _) hLx (by linarith)
  have hsplit : x ^ (-(27 / 7 * δ)) = x ^ (-(20 / 7 * δ)) * x ^ (-δ) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hkey : 16 * (1 + Real.log x) ^ 6 * cb ≤ x ^ (-(27 / 7 * δ)) := by
    calc 16 * (1 + Real.log x) ^ 6 * cb ≤ 16 * (1 + Real.log x) ^ 6 * (C * x ^ (-θ)) := by
          gcongr
      _ = 16 * C * (1 + Real.log x) ^ 6 * x ^ (-θ) := by ring
      _ ≤ _ := h1
  have hxδ : 0 ≤ x ^ (-δ) := Real.rpow_nonneg hx0.le _
  refine ⟨hcb1, ?_, ?_, ?_⟩
  · rw [hsplit] at hkey
    exact hkey.trans (mul_le_mul_of_nonneg_right hQp hxδ)
  · have hxδ1 : x ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h27 : x ^ (-(27 / 7 * δ)) ≤ Q ^ (-δ) := by
      rw [hsplit]
      calc x ^ (-(20 / 7 * δ)) * x ^ (-δ) ≤ Q ^ (-δ) * 1 := by gcongr
        _ = Q ^ (-δ) := mul_one _
    have : 16 * cb ≤ 16 * (1 + Real.log x) ^ 6 * cb := by nlinarith
    linarith
  · have hle : x ^ (-(1 - δ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    by_cases hM : 0 ≤ M
    · calc 4 * M * x ^ (-(1 - δ)) ≤ 4 * M * x ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ 1 := h2
    · have : 4 * M * x ^ (-(1 - δ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)
      linarith

theorem exists_fam {d : ℕ} {CWg CWp A₀ q L : ℝ} {T cb : ℕ → ℝ} {Pos : Prop}
    (hCWg : 0 ≤ CWg) (hCWp : 0 ≤ CWp) (hTabs : ∀ p, |T p| ≤ A₀)
    (hg : ∀ t : ℝ, |t| ≤ A₀ → ∃ v : ℝ → Fin d → ℂ, NearOne.TraceFam d t (1 / 2) CWg v)
    (hp : ∀ t : ℝ, 0 < t → t ≤ A₀ → ∃ v : ℝ → Fin d → ℂ,
      NearOne.TraceFam d t (min (1 / 4) t / 4) CWp v ∧ NearOne.PosPowers v (min (1 / 4) t / 4))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hTlow : Pos → ∀ p, q / 4 ≤ T p)
    (hcb : ∀ p : ℕ, L ≤ p → cb p ≤ q / 16) :
    ∃ (v : ℕ → ℝ → Fin d → ℂ) (rad : ℕ → ℝ),
      (∀ p, NearOne.TraceFam d (T p) (rad p) (max CWg CWp) (v p)) ∧ (∀ p, 0 ≤ rad p) ∧
      (∀ p : ℕ, L ≤ p → cb p ≤ rad p) ∧ (Pos → ∀ p, NearOne.PosPowers (v p) (rad p)) := by
  by_cases hpos : Pos
  · have hT0 : ∀ p, 0 < T p := fun p => lt_of_lt_of_le (by positivity) (hTlow hpos p)
    have hfam : ∀ p, ∃ w : ℝ → Fin d → ℂ,
        NearOne.TraceFam d (T p) (min (1 / 4) (T p) / 4) CWp w ∧
          NearOne.PosPowers w (min (1 / 4) (T p) / 4) := fun p =>
      hp (T p) (hT0 p) ((le_abs_self _).trans (hTabs p))
    choose w hw using hfam
    refine ⟨w, fun p => min (1 / 4) (T p) / 4, fun p => TraceFam.mono (hw p).1 hCWp
      (le_max_right _ _), fun p => by have := hT0 p; positivity, fun p hp => ?_,
      fun _ p => (hw p).2⟩
    have h1 := hcb p hp
    have h2 : q / 4 ≤ min (1 / 4) (T p) := le_min (by linarith) (hTlow hpos p)
    show cb p ≤ min (1 / 4) (T p) / 4
    linarith
  · have hfam : ∀ p, ∃ w : ℝ → Fin d → ℂ, NearOne.TraceFam d (T p) (1 / 2) CWg w :=
      fun p => hg (T p) (hTabs p)
    choose w hw using hfam
    refine ⟨w, fun _ => 1 / 2, fun p => TraceFam.mono (hw p) hCWg (le_max_left _ _),
      fun p => by norm_num, fun p hp => ?_, fun h => absurd h hpos⟩
    have h1 := hcb p hp
    show cb p ≤ 1 / 2
    linarith

theorem Acoef_eq_localFactor {d ℓ e : ℕ} (α : ℕ → Fin d → ℂ) :
    NearOne.Acoef d ℓ e α = eulerCoeff (NearOne.localFactor d ℓ e fun p => Matrix.diagonal (α p)) := by
  rw [NearOne.Acoef]
  congr 1
  funext p
  by_cases hpℓ : p = ℓ
  · subst hpℓ
    simp only [NearOne.localFactor, NearOne.Aloc, ↓reduceIte, map_one, one_mul, NearOne.inv_pow']
  · simp only [NearOne.localFactor, NearOne.Aloc, hpℓ, ↓reduceIte, NearOne.charpolyRev_diagonal,
      NearOne.inv_prod]

theorem summable_rpow_of_ramanujan {a : Coeff} (ha : Ramanujan a) :
    Summable (fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨C, hC⟩ := ha (1 / 4) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(5 / 4) : ℝ) < -1)).mul_left C)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero,
      mul_zero]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ‖a n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        gcongr
        exact hC n
    _ = C * (n : ℝ) ^ (-(5 / 4) : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
        norm_num

theorem summable_rpow_of_LSeries {B : Coeff} {σ : ℝ} (hσ : σ ≤ 3 / 2)
    (h : LSeriesSummable (fun n => B n) σ) :
    Summable (fun n : ℕ => ‖B n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h' := h.of_re_le_re (s' := ((3 / 2 : ℝ) : ℂ)) (by simp only [Complex.ofReal_re]; exact hσ)
  refine h'.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq, Complex.ofReal_re]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num : (-(3 / 2 : ℝ)) ≠ 0), mul_zero]
  · rw [ite_eq_right hn.ne', Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem hS1_of {A B : Coeff} (hA : Summable (fun n : ℕ => ‖A n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ))))
    (hB : Summable (fun n : ℕ => ‖B n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)))) :
    Summable (fun p : ℕ × ℕ => ‖A p.1‖ * ‖B p.2‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine (hA.mul_of_nonneg hB (fun _ => by positivity) (fun _ => by positivity)).congr
    fun p => ?_
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

end Selberg.Positive
