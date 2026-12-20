module

public import SelbergDefinitions.NearOne.StartBound
public import SelbergOrthogonality.NearOne.StartSeries
public import SelbergOrthogonality.NearOne.Signed
public import SelbergOrthogonality.RadialEuler.ZetaLindelof

@[expose] public section

noncomputable section

open Finset Complex LSeries

namespace Selberg.NearOne

theorem zeta_ne_zero_RH (hRH : _root_.RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro h0
  have h := hRH s h0 (by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith) hs1
  linarith

theorem norm_LSeries_le_of_re {f : ℕ → ℂ} {x : ℝ} (hx : LSeriesSummable f x) {s : ℂ}
    (hs : x ≤ s.re) : ‖LSeries f s‖ ≤ ∑' n, ‖term f x n‖ := by
  have hs' : (x : ℂ).re ≤ s.re := by simpa using hs
  have h1 : Summable fun n => ‖term f s n‖ := (hx.of_re_le_re hs').norm
  exact (norm_tsum_le_tsum_norm h1).trans
    (Summable.tsum_le_tsum (fun n => norm_term_le_of_re_le_re f hs' n) h1 hx.norm)

theorem zeta_dirichlet_bound {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ Z₁ : ℝ, ∀ w : ℂ, 1 + ε₁ ≤ w.re → ‖riemannZeta w‖ ≤ Z₁ ∧ ‖(riemannZeta w)⁻¹‖ ≤ Z₁ := by
  refine ⟨max (∑' n, ‖term 1 ((1 + ε₁ : ℝ) : ℂ) n‖)
    (∑' n, ‖term (fun n => (ArithmeticFunction.moebius n : ℂ)) ((1 + ε₁ : ℝ) : ℂ) n‖),
    fun w hw => ⟨?_, ?_⟩⟩
  · rw [← LSeries_one_eq_riemannZeta (by linarith)]
    exact (norm_LSeries_le_of_re (LSeriesSummable_one_iff.2 (by simp; linarith)) hw).trans
      (le_max_left _ _)
  · have h := LSeries_one_mul_Lseries_moebius (s := w) (by linarith)
    rw [LSeries_one_eq_riemannZeta (by linarith)] at h
    rw [inv_eq_of_mul_eq_one_right h]
    exact (norm_LSeries_le_of_re (ArithmeticFunction.LSeriesSummable_moebius_iff.2
      (by simp; linarith)) hw).trans (le_max_right _ _)

theorem zeta_compact_bound (hRH : _root_.RiemannHypothesis) {a : ℝ} (ha : a < 1) :
    ∃ B : ℝ, ∀ w : ℂ, 3 / 4 ≤ w.re → w.re ≤ a → |w.im| ≤ 1 →
      ‖riemannZeta w‖ ≤ B ∧ ‖(riemannZeta w)⁻¹‖ ≤ B := by
  set S := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Set.Icc (3 / 4 : ℝ) a ×ˢ Set.Icc (-1 : ℝ) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem : ∀ w ∈ S, 3 / 4 ≤ w.re ∧ w.re ≤ a := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, -⟩, rfl⟩
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    exact ⟨hx1, hx2⟩
  have hne1 : ∀ w ∈ S, w ≠ 1 := fun w hw h => by
    have := (hmem w hw).2
    rw [h, one_re] at this
    linarith
  have hc1 : ContinuousOn riemannZeta S := fun w hw =>
    (differentiableAt_riemannZeta (hne1 w hw)).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun w => (riemannZeta w)⁻¹) S := fun w hw =>
    ((differentiableAt_riemannZeta (hne1 w hw)).continuousAt.inv₀
      (zeta_ne_zero_RH hRH (by linarith [(hmem w hw).1]) (hne1 w hw))).continuousWithinAt
  obtain ⟨B1, hB1⟩ := hS.exists_bound_of_continuousOn hc1
  obtain ⟨B2, hB2⟩ := hS.exists_bound_of_continuousOn hc2
  refine ⟨max B1 B2, fun w h1 h2 h3 => ?_⟩
  have hw : w ∈ S := ⟨(w.re, w.im), ⟨⟨h1, h2⟩, abs_le.mp h3⟩, Complex.re_add_im w⟩
  exact ⟨(hB1 w hw).trans (le_max_left _ _), (hB2 w hw).trans (le_max_right _ _)⟩

def Good (a ε₁ : ℝ) (w : ℂ) : Prop := 3 / 4 ≤ w.re ∧ (1 ≤ |w.im| ∨ w.re ≤ a ∨ 1 + ε₁ ≤ w.re)

theorem Good.ne_one {a ε₁ : ℝ} (ha : a < 1) (hε₁ : 0 < ε₁) {w : ℂ} (h : Good a ε₁ w) : w ≠ 1 := by
  rintro rfl
  rcases h.2 with h | h | h <;> simp at h <;> linarith

theorem Good.zeta_ne_zero (hRH : _root_.RiemannHypothesis) {a ε₁ : ℝ} (ha : a < 1) (hε₁ : 0 < ε₁) {w : ℂ}
    (h : Good a ε₁ w) : riemannZeta w ≠ 0 :=
  zeta_ne_zero_RH hRH (by linarith [h.1]) (h.ne_one ha hε₁)

theorem zeta_two_sided (hRH : _root_.RiemannHypothesis) {a ε₁ ε : ℝ} (ha : a < 1) (hε₁ : 0 < ε₁)
    (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : ℂ, Good a ε₁ w →
      ‖riemannZeta w‖ ≤ C * (1 + |w.im|) ^ ε ∧ ‖(riemannZeta w)⁻¹‖ ≤ C * (1 + |w.im|) ^ ε := by
  obtain ⟨CL, hCL⟩ := RadialEuler.zeta_lindelof hRH (σ₀ := 3 / 4) (by norm_num) hε
  obtain ⟨Z₁, hZ₁⟩ := zeta_dirichlet_bound hε₁
  obtain ⟨B, hB⟩ := zeta_compact_bound hRH ha
  refine ⟨max (max CL Z₁) (max B 1), le_max_of_le_right (le_max_right _ _), fun w hw => ?_⟩
  set C := max (max CL Z₁) (max B 1)
  have hT : 1 ≤ (1 + |w.im|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg w.im]) hε.le
  have hC0 : 0 ≤ C := le_max_of_le_right (le_max_of_le_right zero_le_one)
  have up : ∀ x : ℝ, x ≤ C → x ≤ C * (1 + |w.im|) ^ ε := fun x hx =>
    hx.trans (le_mul_of_one_le_right hC0 hT)
  by_cases him : 1 ≤ |w.im|
  · obtain ⟨h1, h2⟩ := hCL w hw.1 him
    have hp : |w.im| ^ ε ≤ (1 + |w.im|) ^ ε := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hε.le
    have hCL0 : CL ≤ C := le_max_of_le_left (le_max_left _ _)
    have hpos : 0 ≤ |w.im| ^ ε := by positivity
    exact ⟨h1.trans (mul_le_mul hCL0 hp hpos hC0), h2.trans (mul_le_mul hCL0 hp hpos hC0)⟩
  · push Not at him
    rcases hw.2 with h | h | h
    · exact absurd h (not_le.mpr him)
    · obtain ⟨h1, h2⟩ := hB w hw.1 h him.le
      have : B ≤ C := le_max_of_le_right (le_max_left _ _)
      exact ⟨up _ (h1.trans this), up _ (h2.trans this)⟩
    · obtain ⟨h1, h2⟩ := hZ₁ w h
      have : Z₁ ≤ C := le_max_of_le_left (le_max_right _ _)
      exact ⟨up _ (h1.trans this), up _ (h2.trans this)⟩

theorem offbox_cases {δ ε₁ H : ℝ} {s : ℂ} (h : OffBox (boxL δ H) (boxR ε₁ H) s) :
    s.re ≤ 1 - δ ∨ 1 + ε₁ ≤ s.re ∨ H ≤ |s.im| := by
  unfold OffBox boxL boxR at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (le_abs.mpr (Or.inr ?_)))
    change s.im ≤ -H at h
    linarith
  · exact Or.inr (Or.inr (le_abs.mpr (Or.inl h)))

theorem good_s {δ ε₁ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 0 ≤ R₀) {s : ℂ} (hs : 3 / 4 ≤ s.re)
    (h : OffBox (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1)) s) : Good (1 - δ / 2) ε₁ s := by
  refine ⟨hs, ?_⟩
  rcases offbox_cases h with h | h | h
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr h)
  · exact Or.inl (by linarith)

theorem good_sz {N : ℕ} {δ ε₁ R₀ : ℝ} {Z : Finset ℂ} (hZ : ZHyp N δ R₀ Z) {s : ℂ}
    (hs : 3 / 4 ≤ s.re) (h : OffBox (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1)) s) {z : ℂ} (hz : z ∈ Z) :
    Good (1 - δ / 2) ε₁ (s + z) := by
  have h0 := hZ.re0 z hz
  have h1 := hZ.re1 z hz
  have h2 : |z.im| ≤ R₀ := (Complex.abs_im_le_norm z).trans (hZ.norm z hz)
  refine ⟨by rw [add_re]; linarith, ?_⟩
  rcases offbox_cases h with h | h | h
  · exact Or.inr (Or.inl (by rw [add_re]; linarith))
  · exact Or.inr (Or.inr (by rw [add_re]; linarith))
  · refine Or.inl ?_
    rw [add_im]
    have := abs_sub_abs_le_abs_sub s.im (-z.im)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith

theorem one_add_im_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {s z : ℂ} (hz : |z.im| ≤ R₀) :
    1 + |(s + z).im| ≤ (1 + R₀) * (1 + |s.im|) := by
  rw [add_im]
  have := abs_add_le s.im z.im
  nlinarith [abs_nonneg s.im]

theorem zeta_factors (hRH : _root_.RiemannHypothesis) (k N : ℕ) {δ ε₁ R₀ : ℝ} (hδ : 0 < δ)
    (hε₁ : 0 < ε₁) (hR₀ : 0 ≤ R₀) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ Z : Finset ℂ, ZHyp N δ R₀ Z → ∀ s : ℂ, 3 / 4 ≤ s.re →
      OffBox (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1)) s →
      ‖riemannZeta s ^ k * (∏ z ∈ Z, riemannZeta (s + z))⁻¹‖ ≤ G * (1 + |s.im|) ^ (1 / 20 : ℝ) ∧
      ‖(riemannZeta s ^ k)⁻¹ * ∏ z ∈ Z, riemannZeta (s + z)‖ ≤
        G * (1 + |s.im|) ^ (1 / 20 : ℝ) := by
  set ε : ℝ := 1 / (20 * (k + N + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC1, hC⟩ := zeta_two_sided hRH (a := 1 - δ / 2) (by linarith) hε₁ hε0
  set G₀ := C * (1 + R₀) ^ ε with hG₀
  have hG₀1 : 1 ≤ G₀ := one_le_mul_of_one_le_of_one_le hC1
    (Real.one_le_rpow (by linarith) hε0.le)
  refine ⟨G₀ ^ (k + N), one_le_pow₀ hG₀1, fun Z hZ s hs hoff => ?_⟩
  set τ := (1 + |s.im|) ^ ε with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε0.le
  have hGτ : 1 ≤ G₀ * τ := one_le_mul_of_one_le_of_one_le hG₀1 hτ1
  have hgs := good_s hδ hR₀ hs hoff
  have fs : ‖riemannZeta s‖ ≤ G₀ * τ ∧ ‖(riemannZeta s)⁻¹‖ ≤ G₀ * τ := by
    obtain ⟨h1, h2⟩ := hC s hgs
    have : C * τ ≤ G₀ * τ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by linarith) hε0.le)) (by linarith)
    exact ⟨h1.trans this, h2.trans this⟩
  have fz : ∀ z ∈ Z, ‖riemannZeta (s + z)‖ ≤ G₀ * τ ∧ ‖(riemannZeta (s + z))⁻¹‖ ≤ G₀ * τ := by
    intro z hz
    obtain ⟨h1, h2⟩ := hC (s + z) (good_sz hZ hs hoff hz)
    have hzi : |z.im| ≤ R₀ := (Complex.abs_im_le_norm z).trans (hZ.norm z hz)
    have : C * (1 + |(s + z).im|) ^ ε ≤ G₀ * τ := by
      rw [hG₀, hτ, mul_assoc, ← Real.mul_rpow (by linarith) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (one_add_im_le hR₀ hzi) hε0.le) (by linarith)
    exact ⟨h1.trans this, h2.trans this⟩
  have hfin : (G₀ * τ) ^ (k + N) ≤ G₀ ^ (k + N) * (1 + |s.im|) ^ (1 / 20 : ℝ) := by
    rw [mul_pow, hτ, ← Real.rpow_natCast ((1 + |s.im|) ^ ε), ← Real.rpow_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [abs_nonneg s.im]) ?_) (by positivity)
    rw [hε]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hprod : ∀ f : ℂ → ℂ, (∀ z ∈ Z, ‖f z‖ ≤ G₀ * τ) → ‖∏ z ∈ Z, f z‖ ≤ (G₀ * τ) ^ N := by
    intro f hf
    rw [norm_prod]
    calc ∏ z ∈ Z, ‖f z‖ ≤ ∏ _z ∈ Z, G₀ * τ := prod_le_prod₀ (fun _ _ => norm_nonneg _) hf
      _ = (G₀ * τ) ^ Z.card := prod_const _
      _ ≤ (G₀ * τ) ^ N := pow_le_pow_right₀ hGτ hZ.card
  have hk : ∀ x : ℂ, ‖x‖ ≤ G₀ * τ → ‖x ^ k‖ ≤ (G₀ * τ) ^ k := fun x hx => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx k
  constructor
  · rw [← prod_inv_distrib, norm_mul]
    calc ‖riemannZeta s ^ k‖ * ‖∏ z ∈ Z, (riemannZeta (s + z))⁻¹‖
        ≤ (G₀ * τ) ^ k * (G₀ * τ) ^ N :=
          mul_le_mul (hk _ fs.1) (hprod _ fun z hz => (fz z hz).2) (norm_nonneg _) (by positivity)
      _ = (G₀ * τ) ^ (k + N) := (pow_add _ _ _).symm
      _ ≤ _ := hfin
  · rw [← inv_pow, norm_mul]
    calc ‖(riemannZeta s)⁻¹ ^ k‖ * ‖∏ z ∈ Z, riemannZeta (s + z)‖
        ≤ (G₀ * τ) ^ k * (G₀ * τ) ^ N :=
          mul_le_mul (hk _ fs.2) (hprod _ fun z hz => (fz z hz).1) (norm_nonneg _) (by positivity)
      _ = (G₀ * τ) ^ (k + N) := (pow_add _ _ _).symm
      _ ≤ _ := hfin

theorem zeta_factors_diff (hRH : _root_.RiemannHypothesis) {N : ℕ} {δ ε₁ R₀ : ℝ} (hδ : 0 < δ)
    (hε₁ : 0 < ε₁) (hR₀ : 0 ≤ R₀) {Z : Finset ℂ} (hZ : ZHyp N δ R₀ Z) {s : ℂ} (hs : 3 / 4 ≤ s.re)
    (hoff : OffBox (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1)) s) :
    DifferentiableAt ℂ riemannZeta s ∧ riemannZeta s ≠ 0 ∧
      DifferentiableAt ℂ (fun s => ∏ z ∈ Z, riemannZeta (s + z)) s ∧
      ∏ z ∈ Z, riemannZeta (s + z) ≠ 0 := by
  have ha : 1 - δ / 2 < 1 := by linarith
  have hgs := good_s hδ hR₀ hs hoff
  refine ⟨differentiableAt_riemannZeta (hgs.ne_one ha hε₁), hgs.zeta_ne_zero hRH ha hε₁,
    DifferentiableAt.fun_finsetProd fun z hz => ?_,
    prod_ne_zero_iff.mpr fun z hz => (good_sz hZ hs hoff hz).zeta_ne_zero hRH ha hε₁⟩
  exact (differentiableAt_riemannZeta ((good_sz hZ hs hoff hz).ne_one ha hε₁)).comp s
    (differentiableAt_id.add_const z)

theorem weighted_LSeries {f : ℕ → ℂ} {s : ℂ}
    (hf : Summable fun n : ℕ => ‖f n‖ * (n : ℝ) ^ (-s.re)) :
    LSeriesSummable f s ∧ ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖f n‖ * (n : ℝ) ^ (-s.re) := by
  have hle : ∀ n, ‖term f s n‖ ≤ ‖f n‖ * (n : ℝ) ^ (-s.re) := by
    intro n
    rw [norm_term_eq]
    split_ifs with hn
    · positivity
    · rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hs : LSeriesSummable f s := Summable.of_norm_bounded hf hle
  exact ⟨hs, (norm_tsum_le_tsum_norm hs.norm).trans (Summable.tsum_le_tsum hle hs.norm hf)⟩

theorem D_part (a ℓ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P : ℕ → PowerSeries ℂ,
      (∀ p : ℕ, p.Prime → PowerSeries.constantCoeff (P p) = 1) → (∀ p : ℕ, p.Prime → Maj (P p) a) →
      (∀ p : ℕ, p.Prime → p ≠ ℓ → PowerSeries.coeff 1 (P p) = 0) →
      (∀ s : ℂ, 5 / 8 ≤ s.re → LSeriesSummable (eulerCoeff P) s ∧
        ‖LSeries (eulerCoeff P) s‖ ≤ M) ∧
      (∀ s : ℂ, 3 / 4 ≤ s.re → DifferentiableAt ℂ (LSeries (eulerCoeff P)) s) := by
  obtain ⟨M, hM0, hM⟩ := eulerCoeff_weighted_bound a ℓ
  refine ⟨M, hM0, fun P h1 hmaj hlin => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨hsum, hle⟩ := hM P h1 hmaj hlin s.re hs
    obtain ⟨h1', h2'⟩ := weighted_LSeries hsum
    exact ⟨h1', h2'.trans hle⟩
  · have hab : abscissaOfAbsConv (eulerCoeff P) ≤ (5 / 8 : ℝ) := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
      exact (weighted_LSeries (s := (y : ℂ)) (by
        simpa using (hM P h1 hmaj hlin y hy.le).1)).1
    refine (LSeries_hasDerivAt (lt_of_le_of_lt hab ?_)).differentiableAt
    exact_mod_cast (show (5 / 8 : ℝ) < s.re by linarith)

end Selberg.NearOne
