module

public import SelbergOrthogonality.Positive.PolyLog
public import SelbergOrthogonality.Positive.FTest
public import SelbergOrthogonality.TwistThetaTests

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Polynomial
open scoped Topology

namespace Selberg.Positive

theorem conv_fiber (A B : ArithmeticFunction ℂ) (F : ℕ → ℂ) (N : ℕ) :
    ∑' b : ((fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {N}), A b.1.1 * B b.1.2 * F (b.1.1 * b.1.2) =
      (A * B) N * F N := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 : ∀ b : ((fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {0}),
        A b.1.1 * B b.1.2 * F (b.1.1 * b.1.2) = 0 := by
      rintro ⟨⟨m, n⟩, hp⟩
      simp only [mem_preimage, mem_singleton_iff, mul_eq_zero] at hp
      rcases hp with rfl | rfl <;> simp
    simp [h0]
  · rw [show (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {N} = (N.divisorsAntidiagonal : Set (ℕ × ℕ)) by
        ext; simp [hN],
      Finset.tsum_subtype' N.divisorsAntidiagonal
        (fun p : ℕ × ℕ => A p.1 * B p.2 * F (p.1 * p.2)),
      ArithmeticFunction.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

theorem conv_tsum (A B : ArithmeticFunction ℂ) (F : ℕ → ℂ)
    (hG : Summable (fun p : ℕ × ℕ => A p.1 * B p.2 * F (p.1 * p.2))) :
    Summable (fun n => B n * ∑' m, A m * F (m * n)) ∧
      HasSum (fun N => (A * B) N * F N) (∑' n, B n * ∑' m, A m * F (m * n)) := by
  set G : ℕ × ℕ → ℂ := fun p => A p.1 * B p.2 * F (p.1 * p.2)
  set G' : ℕ × ℕ → ℂ := fun p => G (p.2, p.1)
  have hG' : Summable G' := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hG
  have e1 : ∀ n, ∑' m, G' (n, m) = B n * ∑' m, A m * F (m * n) := fun n => by
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by simp only [G', G]; ring
  have hsum : Summable (fun n => B n * ∑' m, A m * F (m * n)) := by
    exact hG'.prod.congr e1
  refine ⟨hsum, ?_⟩
  have h1 := hG.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 * p.2)
  simp only [G, conv_fiber] at h1
  have h2 : ∑' p, G p = ∑' n, B n * ∑' m, A m * F (m * n) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq G]
    show ∑' p, G' p = _
    rw [hG'.tsum_prod]
    exact tsum_congr e1
  rw [← h2]
  exact h1

theorem degree_hasseDeriv_lt {p : ℝ[X]} {k : ℕ} (hp : p.degree < k) (j : ℕ) :
    (hasseDeriv j p).degree < k := by
  by_cases h0 : hasseDeriv j p = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe k
  · have hp0 : p ≠ 0 := fun h => h0 (by simp [h])
    rw [← natDegree_lt_iff_degree_lt h0]
    exact lt_of_le_of_lt ((natDegree_hasseDeriv_le p j).trans (Nat.sub_le _ _))
      ((natDegree_lt_iff_degree_lt hp0).mpr hp)

theorem degree_monoSum_lt (k : ℕ) (b : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, C (b j) * X ^ j : ℝ[X]).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [coeff_C_mul_X_pow, ite_eq_right]
  have := Finset.mem_range.mp hj
  omega

theorem eval_monoSum (k : ℕ) (b : ℕ → ℝ) (T : ℝ) :
    (∑ j ∈ Finset.range k, C (b j) * X ^ j : ℝ[X]).eval T = ∑ j ∈ Finset.range k, b j * T ^ j := by
  simp [eval_finsetSum]

theorem abs_eval_shift_le {q : ℝ[X]} {k : ℕ} (hq : q.degree < k) (s t : ℝ) :
    |q.eval (t + s)| ≤ ∑ j ∈ Finset.range k, |(hasseDeriv j q).eval s| * |t| ^ j := by
  rw [eval_taylor_sum hq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_pow]

theorem integrableOn_poly_Phi_scale {d : ℕ} (hd : 3 ≤ d) (q : ℝ[X]) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun t => q.eval (Real.log t) * Phi d (t * Y)) (Ioi 0) := by
  set q' := taylor (-Real.log Y) q
  have hi := (integrableOn_poly_Phi hd q').integrable_indicator measurableSet_Ioi
  have hc := hi.comp_mul_right' hY.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hc.congr (Eventually.of_forall fun t => ?_)
  simp only
  by_cases ht : 0 < t
  · have htY : 0 < t * Y := mul_pos ht hY
    rw [indicator_of_mem (show t * Y ∈ Ioi (0:ℝ) from htY), indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
    simp only [q', taylor_eval]
    rw [Real.log_mul ht.ne' hY.ne', add_neg_cancel_right]
  · have htY : ¬ 0 < t * Y := fun h => ht (pos_of_mul_pos_left h hY.le)
    rw [indicator_of_notMem (show t * Y ∉ Ioi (0:ℝ) from htY),
      indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]

def R2 (d : ℕ) (Rp : ℝ[X]) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k, C (NPhi d Rp j * (-1) ^ j) * X ^ j

theorem int_rho_Phi {d : ℕ} (hd : 3 ≤ d) {Rp : ℝ[X]} {k : ℕ} (hRp : Rp.degree < k) {Y : ℝ}
    (hY : 0 < Y) :
    ∫ t in Ioi 0, Rp.eval (Real.log t) * Phi d (t * Y) = Y⁻¹ * (R2 d Rp k).eval (Real.log Y) := by
  rw [int_poly_Phi hd hRp hY, R2, eval_monoSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]
  ring

theorem int_rho_ftest {d : ℕ} (hd : 3 ≤ d) {Q : ℝ} (hQ : 0 < Q) {Rp : ℝ[X]} {k : ℕ}
    (hRp : Rp.degree < k) {ρA : ℝ → ℝ} (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t))
    {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 0 < n) :
    ∫ t in Ioi 0, ρA t * ftest d Q w (t * n) =
      Q / n * (w⁻¹ * (R2 d Rp k).eval (Real.log w + (Real.log n - Real.log Q)) -
        (R2 d Rp k).eval (-Real.log w + (Real.log n - Real.log Q))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Y1 : ℝ := n * (w / Q)
  set Y2 : ℝ := n * (w⁻¹ / Q)
  have hY1 : 0 < Y1 := by positivity
  have hY2 : 0 < Y2 := by positivity
  have e : ∀ t ∈ Ioi (0:ℝ), ρA t * ftest d Q w (t * n) =
      Rp.eval (Real.log t) * Phi d (t * Y1) - w⁻¹ * (Rp.eval (Real.log t) * Phi d (t * Y2)) := by
    intro t ht
    rw [hρ t ht, ftest, mul_assoc, mul_assoc]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    integral_sub (integrableOn_poly_Phi_scale hd Rp hY1)
      ((integrableOn_poly_Phi_scale hd Rp hY2).const_mul _),
    integral_const_mul, int_rho_Phi hd hRp hY1, int_rho_Phi hd hRp hY2]
  have l1 : Real.log Y1 = Real.log w + (Real.log n - Real.log Q) := by
    simp only [Y1]
    rw [Real.log_mul hn0.ne' (by positivity), Real.log_div hw.ne' hQ.ne']
    ring
  have l2 : Real.log Y2 = -Real.log w + (Real.log n - Real.log Q) := by
    simp only [Y2]
    rw [Real.log_mul hn0.ne' (by positivity), Real.log_div (by positivity) hQ.ne', Real.log_inv]
    ring
  rw [l1, l2]
  simp only [Y1, Y2]
  field_simp

theorem re_cast {z : ℂ} (h : z.im = 0) : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h])

theorem summable_conv_rpow (A B : ArithmeticFunction ℂ) (F : ℕ → ℂ) {C : ℝ} (_hC : 0 ≤ C)
    (hF : ∀ N : ℕ, 0 < N → ‖F N‖ ≤ C * (N : ℝ) ^ (-(3 / 2 : ℝ)))
    (hS1 : Summable (fun p : ℕ × ℕ => ‖A p.1‖ * ‖B p.2‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :
    Summable (fun p : ℕ × ℕ => A p.1 * B p.2 * F (p.1 * p.2)) := by
  refine Summable.of_norm_bounded (hS1.mul_left C) fun p => ?_
  rw [norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos (p.1 * p.2) with h0 | hpos
  · rcases Nat.mul_eq_zero.mp h0 with h | h
    · simp [h]
    · simp [h]
  · have := hF _ hpos
    calc ‖A p.1‖ * ‖B p.2‖ * ‖F (p.1 * p.2)‖ ≤ ‖A p.1‖ * ‖B p.2‖ *
          (C * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = C * (‖A p.1‖ * ‖B p.2‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring

theorem Phi_scaled_bound {d : ℕ} (hd : 3 ≤ d) {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      ‖((Phi d ((N : ℝ) * y / Q) : ℝ) : ℂ)‖ ≤ C * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := Phi_bound hd (σ := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨C * (y / Q) ^ (-(3 / 2 : ℝ)), by positivity, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (h _ (by positivity)).trans (le_of_eq ?_)
  rw [mul_div_assoc, Real.mul_rpow hN0.le (by positivity)]
  ring

theorem coef_summable {k : ℕ} {Q : ℝ} (hQ : 0 < Q) (B : ArithmeticFunction ℂ) {q : ℝ[X]}
    (hq : q.degree < k) (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) :
    Summable (fun n : ℕ => (B n).re * (Q / n) * q.eval (Real.log n - Real.log Q)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ∑ i ∈ Finset.range k,
      Q * |(hasseDeriv i q).eval (-Real.log Q)| * (‖B n‖ / n * |Real.log n| ^ i))
    (summable_sum fun i _ => (hS2 i).mul_left _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, sub_eq_add_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ Q / n)]
  have h1 := abs_eval_shift_le hq (-Real.log Q) (Real.log n)
  have h2 : |(B n).re| ≤ ‖B n‖ := Complex.abs_re_le_norm _
  calc |(B n).re| * (Q / n) * |q.eval (Real.log n + -Real.log Q)|
      ≤ ‖B n‖ * (Q / n) * ∑ i ∈ Finset.range k, |(hasseDeriv i q).eval (-Real.log Q)| *
          |Real.log n| ^ i := by gcongr
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

theorem int_term {d k : ℕ} (hd : 3 ≤ d) {Q : ℝ} (hQ : 0 < Q) (B : ArithmeticFunction ℂ)
    {Rp : ℝ[X]} (hRp : Rp.degree < k) {ρA : ℝ → ℝ}
    (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t)) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    (B n).re * ∫ t in Ioi 0, ρA t * ftest d Q w (t * n) =
      ∑ j ∈ Finset.range k, (B n).re * (Q / n) *
        (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) *
          (w⁻¹ * Real.log w ^ j - (-Real.log w) ^ j) := by
  have hR2 : (R2 d Rp k).degree < k := degree_monoSum_lt k (fun j => NPhi d Rp j * (-1) ^ j)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [int_rho_ftest hd hQ hRp hρ hw hn, eval_taylor_sum hR2, eval_taylor_sum hR2,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem conv_split {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    (A B : ArithmeticFunction ℂ)
    (hS1 : Summable (fun p : ℕ × ℕ => ‖A p.1‖ * ‖B p.2‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ∑' N, (A * B) N * ((ftest d Q w N : ℝ) : ℂ) =
      twistTheta (A * B) (Phi d) Q w - ((w⁻¹ : ℝ) : ℂ) * twistTheta (A * B) (Phi d) Q w⁻¹ := by
  obtain ⟨C1, hC1, hb1⟩ := Phi_scaled_bound hd hQ hw
  obtain ⟨C2, hC2, hb2⟩ := Phi_scaled_bound hd hQ (inv_pos.mpr hw)
  have hs1 := (conv_tsum A B _ (summable_conv_rpow A B _ hC1 hb1 hS1)).2.summable
  have hs2 := (conv_tsum A B _ (summable_conv_rpow A B _ hC2 hb2 hS1)).2.summable
  unfold twistTheta
  rw [← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left _)]
  refine tsum_congr fun N => ?_
  simp only [ftest]
  rw [mul_div_assoc, mul_div_assoc]
  push_cast
  ring

theorem conv_real {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    (A B : ArithmeticFunction ℂ) (hAim : ∀ n, (A n).im = 0) (hBim : ∀ n, (B n).im = 0)
    (hS1 : Summable (fun p : ℕ × ℕ => ‖A p.1‖ * ‖B p.2‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :
    Summable (fun n : ℕ => (B n).re * ∑' m : ℕ, (A m).re * ftest d Q w (m * n)) ∧
      ∑' N, (A * B) N * ((ftest d Q w N : ℝ) : ℂ) =
        ((∑' n : ℕ, (B n).re * ∑' m : ℕ, (A m).re * ftest d Q w (m * n) : ℝ) : ℂ) := by
  obtain ⟨Cf, hCf, hf2⟩ := ftest_two hd hQ hw
  have hFb : ∀ N : ℕ, 0 < N → ‖((ftest d Q w N : ℝ) : ℂ)‖ ≤ Cf * (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
    fun N hN => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hf2 N (by exact_mod_cast hN)).2
  have hG := summable_conv_rpow A B (fun N => ((ftest d Q w N : ℝ) : ℂ)) hCf hFb hS1
  obtain ⟨hsC, hHC⟩ := conv_tsum A B (fun N => ((ftest d Q w N : ℝ) : ℂ)) hG
  have hcast : ∀ n : ℕ, (((B n).re * ∑' m : ℕ, (A m).re * ftest d Q w (m * n) : ℝ) : ℂ) =
      B n * ∑' m : ℕ, A m * ((ftest d Q w ((m * n : ℕ) : ℝ) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_mul, re_cast (hBim n), Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun m => ?_
    rw [Complex.ofReal_mul, re_cast (hAim m), Nat.cast_mul]
  have hSs : Summable (fun n : ℕ => (B n).re * ∑' m : ℕ, (A m).re * ftest d Q w (m * n)) := by
    rw [← Complex.summable_ofReal]
    exact hsC.congr fun n => (hcast n).symm
  refine ⟨hSs, ?_⟩
  rw [hHC.tsum_eq, Complex.ofReal_tsum]
  exact (tsum_congr hcast).symm

def cTheta (d : ℕ) (Rp : ℝ[X]) (k : ℕ) (Q : ℝ) (B : ArithmeticFunction ℂ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, (B n).re * (Q / n) * (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q)

theorem hsym_of {d k : ℕ} (hd : 3 ≤ d) {Q : ℝ} (hQ : 0 < Q) (A B : ArithmeticFunction ℂ)
    (hAim : ∀ n, (A n).im = 0) (hBim : ∀ n, (B n).im = 0)
    {Rp : ℝ[X]} (hRp : Rp.degree < k) {ρA : ℝ → ℝ}
    (hρ : ∀ t, 0 < t → ρA t = Rp.eval (Real.log t))
    (hS1 : Summable (fun p : ℕ × ℕ => ‖A p.1‖ * ‖B p.2‖ * ((p.1 * p.2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j))
    (hid : ∀ w : ℝ, 0 < w → ∑' n : ℕ, (B n).re * ((∑' m : ℕ, (A m).re * ftest d Q w (m * n)) -
        ∫ t in Ioi 0, ρA t * ftest d Q w (t * n)) = 0) :
    ∀ y > 0, twistTheta (A * B) (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (twistTheta (A * B) (Phi d) Q y⁻¹ -
        ((y * ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * Real.log y⁻¹ ^ j : ℝ) : ℂ)) := by
  have hR2 : (R2 d Rp k).degree < k := degree_monoSum_lt k (fun j => NPhi d Rp j * (-1) ^ j)
  intro w hw
  have he : ∀ j, Summable (fun n : ℕ =>
      (B n).re * (Q / n) * (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q)) :=
    fun j => coef_summable hQ B (degree_hasseDeriv_lt hR2 j) hS2
  have hI := int_term hd hQ B hRp hρ hw
  have hIs : Summable (fun n : ℕ => (B n).re * ∫ t in Ioi 0, ρA t * ftest d Q w (t * n)) := by
    simp only [hI]
    exact summable_sum fun j _ => (he j).mul_right _
  have hIt : ∑' n : ℕ, (B n).re * ∫ t in Ioi 0, ρA t * ftest d Q w (t * n) =
      ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * (w⁻¹ * Real.log w ^ j - (-Real.log w) ^ j) := by
    simp only [hI]
    rw [Summable.tsum_finsetSum fun j _ => (he j).mul_right _]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_right
  obtain ⟨hSs, hconv⟩ := conv_real hd hQ hw A B hAim hBim hS1
  have hmain := hid w hw
  simp only [mul_sub] at hmain
  rw [hSs.tsum_sub hIs, sub_eq_zero, hIt] at hmain
  have hsplit := conv_split hd hQ hw A B hS1
  rw [hconv, hmain] at hsplit
  have hfac : ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * (w⁻¹ * Real.log w ^ j - (-Real.log w) ^ j) =
      w⁻¹ * (∑ j ∈ Finset.range k, cTheta d Rp k Q B j * Real.log w ^ j) -
        ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * (-Real.log w) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfac] at hsplit
  rw [Real.log_inv]
  have hww : ((w⁻¹ : ℝ) : ℂ) * (w : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hw.ne', Complex.ofReal_one]
  rw [Complex.ofReal_sub, Complex.ofReal_mul] at hsplit
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination -hsplit +
    ((∑ j ∈ Finset.range k, cTheta d Rp k Q B j * (-Real.log w) ^ j : ℝ) : ℂ) * hww

end Selberg.Positive
