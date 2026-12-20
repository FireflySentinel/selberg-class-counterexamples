module

public import SelbergDefinitions.NearOne.StartSeries
public import SelbergOrthogonality.NearOne.Starting
public import Mathlib.NumberTheory.LSeries.Deriv

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

theorem zC_apply (z : ℂ) {n : ℕ} (hn : n ≠ 0) : zC z n = (n : ℂ) ^ (-z) := by
  have hm : (Boundary.termFun (ArithmeticFunction.zeta : ArithmeticFunction ℂ) z).IsMultiplicative :=
    Boundary.termFun_isMultiplicative ArithmeticFunction.isMultiplicative_zeta.natCast z
  have h : zC z = Boundary.termFun (ArithmeticFunction.zeta : ArithmeticFunction ℂ) z := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (Boundary.eulerCoeff_isMultiplicative _) _ hm).mpr fun p j hp => ?_
    show eulerCoeff (fun p => (1 - C (cz z p) * X)⁻¹) (p ^ j) = _
    rw [Boundary.eulerCoeff_prime_pow _ hp (cc_inv_linear _) j, inv_linear, geom, coeff_mk]
    simp only [Boundary.termFun, ArithmeticFunction.coe_mk, pow_ne_zero j hp.ne_zero, ite_false,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, Nat.cast_one, one_mul]
    rw [Boundary.natPow_cpow, cz]
  rw [h]
  simp [Boundary.termFun, hn]

theorem zetaC_eq : zetaC = zC 0 := by
  unfold zetaC zC cz
  simp

theorem term_zC (z s : ℂ) (n : ℕ) : LSeries.term (zC z) s n = LSeries.term 1 (s + z) n := by
  rw [LSeries.term_def, LSeries.term_def]
  split_ifs with hn
  · rfl
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [zC_apply z hn, Pi.one_apply, Complex.cpow_add _ _ hn', Complex.cpow_neg]
  have h1 : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
  have h2 : (n : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
  field_simp

theorem LSeries_zC {z s : ℂ} (hs : 1 < (s + z).re) :
    LSeriesSummable (zC z) s ∧ LSeries (zC z) s = riemannZeta (s + z) := by
  have hsum : LSeriesSummable 1 (s + z) := LSeriesSummable_one_iff.mpr hs
  refine ⟨?_, ?_⟩
  · exact hsum.congr fun n => (term_zC z s n).symm
  · rw [LSeries, tsum_congr (term_zC z s), ← LSeries, LSeries_one_eq_riemannZeta hs]

theorem LSeries_zetaC {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable zetaC s ∧ LSeries zetaC s = riemannZeta s := by
  rw [zetaC_eq]
  simpa using LSeries_zC (z := 0) (s := s) (by simpa using hs)

theorem LSeriesSummable_one' (s : ℂ) : LSeriesSummable ⇑(1 : ArithmeticFunction ℂ) s := by
  unfold LSeriesSummable
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  rw [mem_singleton] at hn
  rw [LSeries.term_def, ArithmeticFunction.one_apply_ne hn]
  simp

theorem LSeries_prod' {ι : Type*} (S : Finset ι) {f : ι → ArithmeticFunction ℂ} {s : ℂ}
    (h : ∀ i ∈ S, LSeriesSummable (f i) s) :
    LSeriesSummable ⇑(∏ i ∈ S, f i) s ∧ LSeries ⇑(∏ i ∈ S, f i) s = ∏ i ∈ S, LSeries (f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    refine ⟨LSeriesSummable_one' s, ?_⟩
    show LSeries (fun n => (1 : ArithmeticFunction ℂ) n) s = 1
    rw [ArithmeticFunction.one_eq_delta, LSeries_delta, Pi.one_apply]
  | insert i S hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i S)
    rw [prod_insert hi, prod_insert hi]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul hi' h1, by
      rw [ArithmeticFunction.LSeries_mul' hi' h1, h2]⟩

theorem LSeries_pow' {f : ArithmeticFunction ℂ} {s : ℂ} (h : LSeriesSummable f s) (k : ℕ) :
    LSeriesSummable ⇑(f ^ k) s ∧ LSeries ⇑(f ^ k) s = LSeries f s ^ k := by
  have := LSeries_prod' (range k) (f := fun _ => f) (s := s) fun _ _ => h
  simpa [prod_const, card_range] using this

theorem coef_bound_of_maj (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : ℕ → PowerSeries ℂ, (∀ p : ℕ, p.Prime → Maj (P p) a) →
      ∀ n : ℕ, ‖eulerCoeff P n‖ ≤ K * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hdiv⟩ := divisor_bound (ε := ε / (a + 1)) (by positivity)
  refine ⟨C ^ a, by positivity, fun P hP n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, norm_zero]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  refine (eulerCoeff_norm_le_of_maj hP n).trans ?_
  calc ((n.divisors.card : ℕ) : ℝ) ^ a ≤ (C * (n : ℝ) ^ (ε / (a + 1))) ^ a :=
        pow_le_pow_left₀ (by positivity) (hdiv n) a
    _ = C ^ a * (n : ℝ) ^ (a * (ε / (a + 1))) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / (a + 1))), ← Real.rpow_mul (by positivity),
          mul_comm (ε / (a + 1))]
    _ ≤ C ^ a * (n : ℝ) ^ ε := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem summable_of_maj {a : ℕ} {P : ℕ → PowerSeries ℂ} (hP : ∀ p : ℕ, p.Prime → Maj (P p) a)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (eulerCoeff P) s := by
  obtain ⟨K, -, hK⟩ := coef_bound_of_maj a (ε := (s.re - 1) / 2) (by linarith)
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1 + (s.re - 1) / 2) (by linarith)
    ⟨K, fun n _ => ?_⟩
  rw [add_sub_cancel_left]
  exact hK P hP n

theorem prod_zeta_ne_zero {Z : Finset ℂ} (hZ : ∀ z ∈ Z, 0 ≤ z.re) {s : ℂ} (hs : 1 < s.re) :
    ∏ z ∈ Z, riemannZeta (s + z) ≠ 0 :=
  prod_ne_zero_iff.mpr fun z hz => riemannZeta_ne_zero_of_one_lt_re (by
    rw [Complex.add_re]; linarith [hZ z hz])

theorem LSeries_prod_zC {Z : Finset ℂ} (hZ : ∀ z ∈ Z, 0 ≤ z.re) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ⇑(∏ z ∈ Z, zC z) s ∧
      LSeries ⇑(∏ z ∈ Z, zC z) s = ∏ z ∈ Z, riemannZeta (s + z) := by
  have hz : ∀ z ∈ Z, 1 < (s + z).re := fun z hz => by rw [Complex.add_re]; linarith [hZ z hz]
  obtain ⟨h1, h2⟩ := LSeries_prod' Z (f := zC) (s := s) fun z hzZ => (LSeries_zC (hz z hzZ)).1
  exact ⟨h1, by rw [h2]; exact prod_congr rfl fun z hzZ => (LSeries_zC (hz z hzZ)).2⟩

theorem LSeries_Acoef {d ℓ e k N : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ}
    (hα : ∀ p i, ‖α p i‖ ≤ 1) (hZ : ∀ z ∈ Z, 0 ≤ z.re) (hN : Z.card ≤ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (Acoef d ℓ e α) s = FA k Z (Dcoef d ℓ e k Z α) s := by
  have hA : LSeriesSummable (Acoef d ℓ e α) s := summable_of_maj (fun p _ => maj_Aloc (ℓ := ℓ) (e := e) hα p) hs
  have hD : LSeriesSummable (Dcoef d ℓ e k Z α) s :=
    summable_of_maj (fun p hp => maj_Dloc (ℓ := ℓ) (e := e) (k := k) hα hZ hN hp) hs
  obtain ⟨hz1, hz2⟩ := LSeries_zetaC hs
  obtain ⟨hk1, hk2⟩ := LSeries_pow' hz1 k
  obtain ⟨hp1, hp2⟩ := LSeries_prod_zC hZ hs
  have e1 := congrArg (fun f : ArithmeticFunction ℂ => LSeries f s) (identity_A d ℓ e k Z α)
  rw [ArithmeticFunction.LSeries_mul' hk1 hD, ArithmeticFunction.LSeries_mul' hA hp1, hk2, hz2,
    hp2] at e1
  have hne := prod_zeta_ne_zero hZ hs
  have e1' : riemannZeta s ^ k * LSeries (Dcoef d ℓ e k Z α) s =
      LSeries (Acoef d ℓ e α) s * ∏ z ∈ Z, riemannZeta (s + z) := e1
  rw [FA]
  field_simp
  linear_combination -e1'

theorem LSeries_Bcoef {d ℓ e k N : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ}
    (hα : ∀ p i, ‖α p i‖ ≤ 1) (hZ : ∀ z ∈ Z, 0 ≤ z.re) (hN : Z.card ≤ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (Bcoef d ℓ e α) s = FB k Z (Dinv d ℓ e k Z α) s := by
  have hB : LSeriesSummable (Bcoef d ℓ e α) s := summable_of_maj (fun p _ => maj_Ainv (ℓ := ℓ) (e := e) hα p) hs
  have hD : LSeriesSummable (Dinv d ℓ e k Z α) s :=
    summable_of_maj (fun p hp => maj_Dinv (ℓ := ℓ) (e := e) (k := k) hα hZ hN hp) hs
  obtain ⟨hz1, hz2⟩ := LSeries_zetaC hs
  obtain ⟨hk1, hk2⟩ := LSeries_pow' hz1 k
  obtain ⟨hp1, hp2⟩ := LSeries_prod_zC hZ hs
  have e1 := congrArg (fun f : ArithmeticFunction ℂ => LSeries f s) (identity_B d ℓ e k Z α)
  rw [ArithmeticFunction.LSeries_mul' hk1 hB, ArithmeticFunction.LSeries_mul' hp1 hD, hk2, hz2,
    hp2] at e1
  have hne : riemannZeta s ^ k ≠ 0 := pow_ne_zero _ (riemannZeta_ne_zero_of_one_lt_re hs)
  have e1' : riemannZeta s ^ k * LSeries (Bcoef d ℓ e α) s =
      (∏ z ∈ Z, riemannZeta (s + z)) * LSeries (Dinv d ℓ e k Z α) s := e1
  rw [FB]
  field_simp
  linear_combination e1'

end Selberg.NearOne
