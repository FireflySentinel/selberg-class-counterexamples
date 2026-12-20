module

public import SelbergDefinitions.NearOne.Trace
public import SelbergOrthogonality.NearOne.Starting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

def EMaj (f : PowerSeries ℂ) (M R : ℝ) : Prop := ∀ k : ℕ, ‖coeff k f‖ ≤ M * R ^ k

theorem EMaj.nonneg {f : PowerSeries ℂ} {M R : ℝ} (h : EMaj f M R) : 0 ≤ M := by
  have := h 0
  rw [pow_zero, mul_one] at this
  exact (norm_nonneg _).trans this

theorem EMaj.mono {f : PowerSeries ℂ} {M M' R R' : ℝ} (h : EMaj f M R) (hM : M ≤ M')
    (hR0 : 0 ≤ R) (hR : R ≤ R') : EMaj f M' R' := fun k =>
  (h k).trans (mul_le_mul hM (pow_le_pow_left₀ hR0 hR k) (pow_nonneg hR0 k)
    (h.nonneg.trans hM))

theorem EMaj.mul {f g : PowerSeries ℂ} {M N R : ℝ} (hf : EMaj f M R) (hg : EMaj g N R)
    (hR : 0 ≤ R) : EMaj (f * g) (M * N) (2 * R) := by
  intro k
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x ∈ antidiagonal k, ‖coeff x.1 f * coeff x.2 g‖ ≤ M * N * R ^ k := by
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [norm_mul, ← hx, pow_add]
    calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ (M * R ^ x.1) * (N * R ^ x.2) :=
          mul_le_mul (hf _) (hg _) (norm_nonneg _) (mul_nonneg hf.nonneg (pow_nonneg hR _))
      _ = M * N * (R ^ x.1 * R ^ x.2) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, mul_pow]
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  have hMN : 0 ≤ M * N * R ^ k := mul_nonneg (mul_nonneg hf.nonneg hg.nonneg) (pow_nonneg hR _)
  calc ((k + 1 : ℕ) : ℝ) * (M * N * R ^ k) ≤ 2 ^ k * (M * N * R ^ k) :=
        mul_le_mul_of_nonneg_right h2 hMN
    _ = M * N * (2 ^ k * R ^ k) := by ring

theorem EMaj.pow {f : PowerSeries ℂ} {M R : ℝ} (hf : EMaj f M R) (hR : 0 ≤ R) (n : ℕ) :
    EMaj (f ^ n) (M ^ n) (2 ^ n * R) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    intro k
    rw [coeff_one]
    have : (1 : ℝ) ≤ (2 ^ 0 * R) ^ k ∨ k ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · left; simp
      · right; omega
    split_ifs with hk
    · subst hk; simp
    · simpa using (pow_nonneg (by positivity : (0:ℝ) ≤ 2 ^ 0 * R) k)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h2 : 0 ≤ 2 ^ n * R := by positivity
    have hR' : R ≤ 2 ^ n * R := le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))
    have := ih.mul (hf.mono le_rfl hR hR') h2
    rw [show (2 : ℝ) ^ (n + 1) * R = 2 * (2 ^ n * R) by ring]
    exact this

theorem EMaj.sum {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℂ} {M : ι → ℝ} {R : ℝ}
    (hf : ∀ i ∈ s, EMaj (f i) (M i) R) : EMaj (∑ i ∈ s, f i) (∑ i ∈ s, M i) R := by
  intro k
  rw [map_sum, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => hf i hi k)

theorem EMaj.X_mul {f : PowerSeries ℂ} {M R : ℝ} (hf : EMaj f M R) (hR : 1 ≤ R) :
    EMaj (X * f) M R := by
  intro k
  rcases k with _ | k
  · rw [coeff_zero_X_mul, norm_zero]
    exact mul_nonneg hf.nonneg (pow_nonneg (by linarith) _)
  · rw [coeff_succ_X_mul]
    refine (hf k).trans (mul_le_mul_of_nonneg_left ?_ hf.nonneg)
    exact pow_le_pow_right₀ hR (Nat.le_succ k)

theorem emaj_geom {c : ℂ} (hc : ‖c‖ ≤ 1) : EMaj (geom c) 1 1 := fun k => by
  rw [geom, coeff_mk, norm_pow, one_pow, one_mul]
  exact pow_le_one₀ (norm_nonneg _) hc

theorem IsRealPS.im {f : PowerSeries ℂ} (h : IsRealPS f) (k : ℕ) : (coeff k f).im = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [coeff_map]
  exact Complex.ofReal_im _

theorem IsRealPS.mul {f g : PowerSeries ℂ} (hf : IsRealPS f) (hg : IsRealPS g) :
    IsRealPS (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a * b, (map_mul _ _ _).symm⟩

theorem IsRealPS.pow {f : PowerSeries ℂ} (hf : IsRealPS f) (n : ℕ) : IsRealPS (f ^ n) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨a ^ n, (map_pow _ _ _).symm⟩

theorem IsRealPS.prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℂ}
    (hf : ∀ i ∈ s, IsRealPS (f i)) : IsRealPS (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (hf i (mem_insert_self i s)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem IsRealPS.inv {f : PowerSeries ℂ} (hf : IsRealPS f) (h0 : constantCoeff f ≠ 0) :
    IsRealPS f⁻¹ := by
  obtain ⟨a, rfl⟩ := hf
  have ha : constantCoeff a ≠ 0 := by
    intro h
    apply h0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h,
      map_zero]
  refine ⟨a⁻¹, ?_⟩
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one h0, ← map_mul, PowerSeries.inv_mul_cancel a ha, map_one]

def pairPoly (c : ℝ) : PowerSeries ℂ := 1 - C (c : ℂ) * X + X ^ 2

theorem pairPoly_real (c : ℝ) : IsRealPS (pairPoly c) :=
  ⟨1 - C c * X + X ^ 2, by simp [pairPoly]⟩

theorem linear_real : IsRealPS (1 - C (1 : ℂ) * X) :=
  ⟨1 - C 1 * X, by simp⟩

theorem cc_pairPoly (c : ℝ) : constantCoeff (pairPoly c) = 1 := by
  simp [pairPoly]

theorem coeff_one_pairPoly (c : ℝ) : coeff 1 (pairPoly c) = -c := by
  rw [pairPoly, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  simp

theorem pairPoly_sub (c c' : ℝ) : pairPoly c' - pairPoly c = C ((c - c' : ℝ) : ℂ) * X := by
  simp only [pairPoly, Complex.ofReal_sub, map_sub]
  ring

def pairRoot (c : ℝ) : ℂ := Complex.exp ((Real.arccos (c / 2) : ℂ) * Complex.I)

theorem norm_pairRoot (c : ℝ) : ‖pairRoot c‖ = 1 := by
  rw [pairRoot, Complex.norm_exp_ofReal_mul_I]

theorem pairRoot_add {c : ℝ} (hc : |c| ≤ 2) :
    pairRoot c + (starRingEnd ℂ) (pairRoot c) = c := by
  have h1 : -1 ≤ c / 2 := by rw [abs_le] at hc; linarith
  have h2 : c / 2 ≤ 1 := by rw [abs_le] at hc; linarith
  rw [pairRoot, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos, Real.cos_arccos h1 h2]
  push_cast
  ring

theorem pairRoot_mul (c : ℝ) : pairRoot c * (starRingEnd ℂ) (pairRoot c) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pairRoot]
  simp

theorem pairPoly_factor {c : ℝ} (hc : |c| ≤ 2) :
    pairPoly c = (1 - C (pairRoot c) * X) * (1 - C ((starRingEnd ℂ) (pairRoot c)) * X) := by
  have hs := pairRoot_add hc
  have hp := pairRoot_mul c
  rw [pairPoly, ← hs]
  have : (1 - C (pairRoot c) * X) * (1 - C ((starRingEnd ℂ) (pairRoot c)) * X) =
      1 - C (pairRoot c + (starRingEnd ℂ) (pairRoot c)) * X +
        C (pairRoot c * (starRingEnd ℂ) (pairRoot c)) * X ^ 2 := by
    simp only [map_add, map_mul]
    ring
  rw [this, hp, map_one, one_mul]

theorem emaj_pairPoly {c : ℝ} (hc : |c| ≤ 2) : EMaj (pairPoly c) 1 2 := by
  intro k
  rw [pairPoly, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases k with _ | _ | _ | k
  · simp
  · simpa [Real.norm_eq_abs] using hc
  · norm_num
  · simp

theorem emaj_pairPoly_inv {c : ℝ} (hc : |c| ≤ 2) : EMaj (pairPoly c)⁻¹ 1 2 := by
  rw [pairPoly_factor hc, PowerSeries.mul_inv_rev, inv_linear, inv_linear]
  have h1 := emaj_geom (le_of_eq (norm_pairRoot c))
  have h2 := emaj_geom (c := (starRingEnd ℂ) (pairRoot c))
    (by rw [Complex.norm_conj, norm_pairRoot])
  have := h2.mul h1 zero_le_one
  simpa using this

def Wr (m : ℕ) (c₀ c : ℝ) : PowerSeries ℂ := pairPoly c₀ ^ m * (pairPoly c ^ m)⁻¹

theorem cc_pairPoly_pow (c : ℝ) (m : ℕ) : constantCoeff (pairPoly c ^ m) = 1 := by
  rw [map_pow, cc_pairPoly, one_pow]

theorem coeff_one_Wr (m : ℕ) (c₀ c : ℝ) : coeff 1 (Wr m c₀ c) = m * ((c - c₀ : ℝ) : ℂ) := by
  rw [Wr, coeff_one_mul (cc_pairPoly_pow c₀ m) (cc_inv (cc_pairPoly_pow c m)),
    coeff_one_inv (cc_pairPoly_pow c m), coeff_one_pow (cc_pairPoly c₀),
    coeff_one_pow (cc_pairPoly c), coeff_one_pairPoly, coeff_one_pairPoly]
  push_cast
  ring

def Wgap (m : ℕ) (c₀ c c' : ℝ) : PowerSeries ℂ :=
  X * (pairPoly c₀ ^ m * (∑ i ∈ range m, pairPoly c' ^ i * pairPoly c ^ (m - 1 - i)) *
    (pairPoly c)⁻¹ ^ m * (pairPoly c')⁻¹ ^ m)

theorem Wr_sub (m : ℕ) (c₀ c c' : ℝ) :
    Wr m c₀ c - Wr m c₀ c' = C ((c - c' : ℝ) : ℂ) * Wgap m c₀ c c' := by
  have ha := PowerSeries.mul_inv_cancel (pairPoly c ^ m)
    (by rw [cc_pairPoly_pow]; exact one_ne_zero)
  have hb := PowerSeries.mul_inv_cancel (pairPoly c' ^ m)
    (by rw [cc_pairPoly_pow]; exact one_ne_zero)
  have hg := geom_sum₂_mul (pairPoly c') (pairPoly c) m
  rw [pairPoly_sub] at hg
  rw [Wr, Wr, Wgap, ← inv_pow', ← inv_pow']
  linear_combination -(pairPoly c₀ ^ m * (pairPoly c ^ m)⁻¹ * (pairPoly c' ^ m)⁻¹) * hg -
    pairPoly c₀ ^ m * (pairPoly c ^ m)⁻¹ * hb + pairPoly c₀ ^ m * (pairPoly c' ^ m)⁻¹ * ha

def gapM (m : ℕ) : ℝ := (m + 1) * (32 * 2 ^ m)

theorem one_le_gapM (m : ℕ) : 1 ≤ gapM m := by
  unfold gapM
  have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

theorem emaj_Wgap {m : ℕ} {c₀ c c' : ℝ} (h₀ : |c₀| ≤ 2) (h : |c| ≤ 2) (h' : |c'| ≤ 2) :
    EMaj (Wgap m c₀ c c') m (16 * (2 ^ m * 2)) := by
  set R : ℝ := 2 ^ m * 2 with hR
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hR0 : 0 ≤ R := by linarith
  have hpow : ∀ {f : PowerSeries ℂ}, EMaj f 1 2 → ∀ n ≤ m, EMaj (f ^ n) 1 R := by
    intro f hf n hn
    have := hf.pow (by norm_num) n
    rw [one_pow] at this
    have hle : (2 : ℝ) ^ n * 2 ≤ R := by
      rw [hR]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by norm_num)
    exact this.mono le_rfl (by positivity) hle
  have hS : EMaj (∑ i ∈ range m, pairPoly c' ^ i * pairPoly c ^ (m - 1 - i)) m (2 * R) := by
    have := EMaj.sum (range m) (M := fun _ => (1 : ℝ)) (R := 2 * R)
      (f := fun i => pairPoly c' ^ i * pairPoly c ^ (m - 1 - i)) fun i hi => by
        have h1 := hpow (emaj_pairPoly h') i (mem_range.mp hi).le
        have h2 := hpow (emaj_pairPoly h) (m - 1 - i) (by omega)
        simpa using h1.mul h2 hR0
    simpa using this
  have hA : EMaj (pairPoly c₀ ^ m) 1 (2 * R) :=
    (hpow (emaj_pairPoly h₀) m le_rfl).mono le_rfl hR0 (by linarith)
  have h1 := hA.mul hS (by linarith)
  have hI : EMaj ((pairPoly c)⁻¹ ^ m) 1 (4 * R) :=
    (hpow (emaj_pairPoly_inv h) m le_rfl).mono le_rfl hR0 (by linarith)
  have h2 := h1.mul (hI.mono le_rfl (by linarith) (by linarith)) (by linarith)
  have hI' : EMaj ((pairPoly c')⁻¹ ^ m) 1 (8 * R) :=
    (hpow (emaj_pairPoly_inv h') m le_rfl).mono le_rfl hR0 (by linarith)
  have h3 := h2.mul (hI'.mono le_rfl (by linarith) (by linarith)) (by linarith)
  have h4 := h3.X_mul (by linarith)
  simp only [one_mul, mul_one] at h4
  have e : (2 : ℝ) * (2 * (2 * (2 * R))) = 16 * R := by ring
  rw [e] at h4
  unfold Wgap
  exact h4

theorem Wr_lip {m : ℕ} {c₀ c c' : ℝ} (h₀ : |c₀| ≤ 2) (h : |c| ≤ 2) (h' : |c'| ≤ 2) {k : ℕ}
    (hk : 1 ≤ k) :
    ‖coeff k (Wr m c₀ c) - coeff k (Wr m c₀ c')‖ ≤ gapM m ^ k * |c - c'| := by
  rw [← map_sub, Wr_sub, coeff_C_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (emaj_Wgap (m := m) h₀ h h' k).trans ?_
  have hm : (m : ℝ) ≤ (m + 1 : ℝ) ^ k := by
    calc (m : ℝ) ≤ m + 1 := by linarith
      _ = (m + 1 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m + 1 : ℝ) ^ k := pow_le_pow_right₀ (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]) hk
  calc (m : ℝ) * (16 * (2 ^ m * 2)) ^ k ≤ (m + 1 : ℝ) ^ k * (32 * 2 ^ m) ^ k := by
        have e : (16 * (2 ^ m * 2) : ℝ) = 32 * 2 ^ m := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = gapM m ^ k := by rw [gapM, mul_pow (m + 1 : ℝ)]

def eigv (u P : ℕ) (φ : Fin P → ℝ) : Fin (u + (P + P)) → ℂ :=
  Fin.append (fun _ : Fin u => (1 : ℂ))
    (Fin.append (fun i => Complex.exp ((φ i : ℂ) * Complex.I))
      (fun i => Complex.exp (-(φ i : ℂ) * Complex.I)))

theorem prod_eigv {M : Type*} [CommMonoid M] (u P : ℕ) (φ : Fin P → ℝ) (f : ℂ → M) :
    ∏ i, f (eigv u P φ i) = f 1 ^ u * ∏ i, (f (Complex.exp ((φ i : ℂ) * Complex.I)) *
      f (Complex.exp (-(φ i : ℂ) * Complex.I))) := by
  simp only [eigv, Fin.prod_univ_add, Fin.append_left, Fin.append_right, prod_const, card_univ,
    Fintype.card_fin, prod_mul_distrib]

theorem sum_eigv {M : Type*} [AddCommMonoid M] (u P : ℕ) (φ : Fin P → ℝ) (f : ℂ → M) :
    ∑ i, f (eigv u P φ i) = u • f 1 + ∑ i, (f (Complex.exp ((φ i : ℂ) * Complex.I)) +
      f (Complex.exp (-(φ i : ℂ) * Complex.I))) := by
  simp only [eigv, Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_const, card_univ,
    Fintype.card_fin, sum_add_distrib]

theorem exp_pair_add (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [← Complex.two_cos]
  push_cast
  rfl

theorem exp_pair_mul (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  simp

theorem exp_pow_I (x : ℝ) (j : ℕ) :
    Complex.exp ((x : ℂ) * Complex.I) ^ j = Complex.exp (((j * x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exp_neg_pow_I (x : ℝ) (j : ℕ) :
    Complex.exp (-(x : ℂ) * Complex.I) ^ j = Complex.exp (-((j * x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_eigv (u P : ℕ) (φ : Fin P → ℝ) (i : Fin (u + (P + P))) : ‖eigv u P φ i‖ = 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [eigv, Fin.append_left, norm_one]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [eigv, Fin.append_right, Fin.append_left, Complex.norm_exp_ofReal_mul_I]
    · rw [eigv, Fin.append_right, Fin.append_right, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I]

theorem det_eigv (u P : ℕ) (φ : Fin P → ℝ) : ∏ i, eigv u P φ i = 1 := by
  have h := prod_eigv u P φ id
  simp only [id, one_pow, one_mul, exp_pair_mul, prod_const_one] at h
  exact h

theorem sum_pow_eigv (u P : ℕ) (φ : Fin P → ℝ) (j : ℕ) :
    ∑ i, eigv u P φ i ^ j = ((u + ∑ i, 2 * Real.cos (j * φ i) : ℝ) : ℂ) := by
  rw [sum_eigv u P φ (fun z => z ^ j)]
  simp only [one_pow, nsmul_eq_mul, mul_one, exp_pow_I, exp_neg_pow_I, exp_pair_add]
  push_cast
  rfl

theorem lin_pair (x : ℝ) :
    (1 - C (Complex.exp ((x : ℂ) * Complex.I)) * X) *
      (1 - C (Complex.exp (-(x : ℂ) * Complex.I)) * X) = pairPoly (2 * Real.cos x) := by
  have h : ∀ a b : ℂ, (1 - C a * X) * (1 - C b * X) =
      (1 : PowerSeries ℂ) - C (a + b) * X + C (a * b) * X ^ 2 := by
    intro a b
    simp only [map_add, map_mul]
    ring
  rw [h, exp_pair_add, exp_pair_mul, map_one, one_mul, pairPoly]

theorem lin_eigv (u P : ℕ) (φ : Fin P → ℝ) :
    ∏ i, (1 - C (eigv u P φ i) * X) =
      (1 - C (1 : ℂ) * X) ^ u * ∏ i, pairPoly (2 * Real.cos (φ i)) := by
  rw [prod_eigv u P φ (fun z => 1 - C z * X)]
  simp only [lin_pair]

theorem eigv_real (u P : ℕ) (φ : Fin P → ℝ) : IsRealPS (∏ i, (1 - C (eigv u P φ i) * X)) := by
  rw [lin_eigv]
  exact (linear_real.pow u).mul (IsRealPS.prod _ fun _ _ => pairPoly_real _)

theorem cc_linprod {n : ℕ} (v : Fin n → ℂ) : constantCoeff (∏ i, (1 - C (v i) * X)) = 1 :=
  cc_prod _ fun _ _ => constantCoeff_linear _

theorem cc_Wv {n : ℕ} (v : ℝ → Fin n → ℂ) (b : ℝ) : constantCoeff (Wv v b) = 1 := by
  rw [Wv, map_mul, cc_linprod, cc_inv (cc_linprod _), one_mul]

theorem Wv_zero {n : ℕ} (v : ℝ → Fin n → ℂ) : Wv v 0 = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_linprod]; exact one_ne_zero)

theorem ratio_cancel (K A B : PowerSeries ℂ) (hK : constantCoeff K ≠ 0) :
    (K * A) * (K * B)⁻¹ = A * B⁻¹ := by
  rw [PowerSeries.mul_inv_rev]
  have := PowerSeries.mul_inv_cancel K hK
  linear_combination (A * B⁻¹) * this

theorem TraceFam.realW {n : ℕ} {t ρ CW : ℝ} {v : ℝ → Fin n → ℂ} (h : TraceFam n t ρ CW v)
    (b : ℝ) : IsRealPS (Wv v b) :=
  (h.real 0).mul ((h.real b).inv (by rw [cc_linprod]; exact one_ne_zero))

def PosPowers {n : ℕ} (v : ℝ → Fin n → ℂ) (ρ : ℝ) : Prop :=
  ∀ b, |b| ≤ ρ → ∀ j : ℕ, 1 ≤ j → ∃ r : ℝ, 0 < r ∧ ∑ i, v b i ^ j = r

def clampC (x : ℝ) : ℝ := 2 * Real.cos (Real.arccos (x / 2))

theorem clampC_eq {x : ℝ} (hx : |x| ≤ 2) : clampC x = x := by
  rw [abs_le] at hx
  rw [clampC, Real.cos_arccos (by linarith) (by linarith)]
  ring

theorem fam_of_Wr {n m : ℕ} {t ρ : ℝ} {v : ℝ → Fin n → ℂ} (c : ℝ → ℝ) (hm : 1 ≤ m)
    (hnorm : ∀ b i, ‖v b i‖ = 1) (hdet : ∀ b, ∏ i, v b i = 1)
    (hreal : ∀ b, IsRealPS (∏ i, (1 - C (v b i) * X)))
    (htr : ∀ b, |b| ≤ ρ → ∑ i, v b i = t + b)
    (hW : ∀ b, Wv v b = Wr m (clampC (c 0)) (clampC (c b)))
    (hc : ∀ b, |b| ≤ ρ → c b = c 0 + b / m) (hc2 : ∀ b, |b| ≤ ρ → |c b| ≤ 2) (hρ : 0 ≤ ρ) :
    TraceFam n t ρ (gapM m) v := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h00 : |c 0| ≤ 2 := hc2 0 (by rw [abs_zero]; exact hρ)
  refine ⟨hnorm, hdet, hreal, htr, fun b hb => ?_, fun b b' hb hb' k hk => ?_⟩
  · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    rw [hW, coeff_one_Wr, clampC_eq (hc2 b hb), clampC_eq h00, hc b hb]
    push_cast
    field_simp
    ring
  · rw [hW, hW, clampC_eq (hc2 b hb), clampC_eq (hc2 b' hb'), clampC_eq h00]
    refine (Wr_lip h00 (hc2 b hb) (hc2 b' hb') hk).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [one_le_gapM m]) _)
    rw [hc b hb, hc b' hb', show c 0 + b / m - (c 0 + b' / m) = (b - b') / m by ring, abs_div,
      abs_of_pos hm0]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hm)

def genAng (J w : ℕ) (θ : ℝ) : Fin (J + w) → ℝ :=
  Fin.append (fun _ : Fin J => θ) (fun _ : Fin w => Real.pi / 2)

def genC (u J : ℕ) (t b : ℝ) : ℝ := (t + b - u) / J

def genV (u J w : ℕ) (t b : ℝ) : Fin (u + ((J + w) + (J + w))) → ℂ :=
  eigv u (J + w) (genAng J w (Real.arccos (genC u J t b / 2)))

theorem lin_genV (u J w : ℕ) (t b : ℝ) :
    ∏ i, (1 - C (genV u J w t b i) * X) =
      ((1 - C (1 : ℂ) * X) ^ u * pairPoly 0 ^ w) * pairPoly (clampC (genC u J t b)) ^ J := by
  rw [genV, lin_eigv, genAng, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin,
    Real.cos_pi_div_two, mul_zero]
  rw [clampC]
  ring

theorem tr_genV (u J w : ℕ) (t b : ℝ) :
    ∑ i, genV u J w t b i = ((u + J * clampC (genC u J t b) : ℝ) : ℂ) := by
  have h := sum_pow_eigv u (J + w) (genAng J w (Real.arccos (genC u J t b / 2))) 1
  simp only [pow_one, Nat.cast_one, one_mul] at h
  rw [genV, h, genAng, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    Real.cos_pi_div_two, mul_zero, nsmul_eq_mul, add_zero]
  rw [clampC]

theorem exists_traceFam_gen (A₀ : ℝ) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ CW : ℝ, 1 ≤ CW ∧
    ∀ t : ℝ, |t| ≤ A₀ → ∃ v : ℝ → Fin d → ℂ, TraceFam d t (1 / 2) CW v := by
  set J : ℕ := ⌈A₀⌉₊ + 1 with hJ
  refine ⟨2 * J + 2, fun d hd => ?_⟩
  obtain ⟨u, w, hu, rfl⟩ : ∃ u w : ℕ, u ≤ 1 ∧ d = u + ((J + w) + (J + w)) :=
    ⟨d % 2, (d - d % 2) / 2 - J, by omega, by omega⟩
  refine ⟨gapM J, one_le_gapM J, fun t ht => ⟨genV u J w t, ?_⟩⟩
  have hJ1 : 1 ≤ J := by omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hA : A₀ + 1 ≤ (J : ℝ) := by
    rw [hJ]
    push_cast
    linarith [Nat.le_ceil A₀]
  have hu1 : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hc2 : ∀ b : ℝ, |b| ≤ 1 / 2 → |genC u J t b| ≤ 2 := by
    intro b hb
    rw [genC, abs_div, abs_of_pos hJ0, div_le_iff₀ hJ0]
    rw [abs_le] at hb ht ⊢
    constructor <;> nlinarith
  refine fam_of_Wr (genC u J t) hJ1 (fun b i => norm_eigv _ _ _ i) (fun b => det_eigv _ _ _)
    (fun b => eigv_real _ _ _) (fun b hb => ?_) (fun b => ?_) (fun b _ => ?_) hc2 (by norm_num)
  · rw [tr_genV, clampC_eq (hc2 b hb), genC]
    field_simp
    push_cast
    ring
  · rw [Wv, lin_genV, lin_genV, ratio_cancel _ _ _ (by
      rw [map_mul, map_pow, map_pow, constantCoeff_linear, cc_pairPoly, one_pow, one_pow, one_mul]
      exact one_ne_zero), Wr]
  · rw [genC, genC]
    ring

def posAng (R a : ℕ) (θ θ₀ : ℝ) : Fin (R + (1 + a)) → ℝ :=
  Fin.append (fun _ : Fin R => θ)
    (Fin.append (fun _ : Fin 1 => θ₀) (fun _ : Fin a => 2 * Real.pi / 3))

def posC (R : ℕ) (t θ₀ b : ℝ) : ℝ := (t + b - (2 + 2 * Real.cos θ₀)) / R - 2

def posV (R a : ℕ) (t θ₀ b : ℝ) :
    Fin ((2 * (R + 1) + a) + ((R + (1 + a)) + (R + (1 + a)))) → ℂ :=
  eigv (2 * (R + 1) + a) (R + (1 + a)) (posAng R a (Real.arccos (posC R t θ₀ b / 2)) θ₀)

theorem lin_posV (R a : ℕ) (t θ₀ b : ℝ) :
    ∏ i, (1 - C (posV R a t θ₀ b i) * X) =
      ((1 - C (1 : ℂ) * X) ^ (2 * (R + 1) + a) *
        (pairPoly (2 * Real.cos θ₀) * pairPoly (2 * Real.cos (2 * Real.pi / 3)) ^ a)) *
        pairPoly (clampC (posC R t θ₀ b)) ^ R := by
  rw [posV, lin_eigv, posAng, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin, pow_one]
  rw [clampC]
  ring

theorem sum_pow_posV (R a : ℕ) (t θ₀ b : ℝ) (j : ℕ) :
    ∑ i, posV R a t θ₀ b i ^ j =
      (((2 * (R + 1) + a : ℕ) : ℝ) + (R * (2 * Real.cos (j * Real.arccos (posC R t θ₀ b / 2))) +
        (2 * Real.cos (j * θ₀) + a * (2 * Real.cos (j * (2 * Real.pi / 3))))) : ℝ) := by
  rw [posV, sum_pow_eigv, posAng, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_one, one_mul]

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem cube_nonneg (j : ℕ) : 0 ≤ 1 + 2 * Real.cos (j * (2 * Real.pi / 3)) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 3 ∧ j = r + q * 3 := ⟨j / 3, j % 3, by omega, by omega⟩
  have e : ((r + q * 3 : ℕ) : ℝ) * (2 * Real.pi / 3) = r * (2 * Real.pi / 3) + q * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, Real.cos_add_nat_mul_two_pi]
  interval_cases r
  · norm_num
  · simp only [Nat.cast_one, one_mul, cos_two_pi_div_three]
    norm_num
  · have : (2 : ℕ) * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num

def theta0 (s : ℕ) : ℝ := Real.pi * (2 * s) / (2 * s + 1)

theorem theta0_pos (s j : ℕ) : 0 < 2 + 2 * Real.cos (j * theta0 s) := by
  have hge : -1 ≤ Real.cos (j * theta0 s) := Real.neg_one_le_cos _
  rcases hge.lt_or_eq with hlt | heq
  · linarith
  exfalso
  have h1 : Real.cos (j * theta0 s + Real.pi) = 1 := by rw [Real.cos_add_pi, ← heq]; ring
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h1
  have hq : (0 : ℝ) < 2 * s + 1 := by positivity
  have hθ : theta0 s * (2 * s + 1) = Real.pi * (2 * s) := by
    rw [theta0]
    field_simp
  have key : Real.pi * (2 * n * (2 * s + 1) - 2 * s * j - 2 * s - 1) = 0 := by
    linear_combination (2 * (s : ℝ) + 1) * hn + (j : ℝ) * hθ
  have key2 : (2 * n * (2 * s + 1) - 2 * s * j - 2 * s - 1 : ℝ) = 0 :=
    (mul_eq_zero.mp key).resolve_left Real.pi_ne_zero
  have key3 : (2 * n * (2 * s + 1) - 2 * s * j - 2 * s - 1 : ℤ) = 0 := by exact_mod_cast key2
  have key4 : (2 : ℤ) * (n * (2 * s + 1) - s * j - s) = 1 := by linear_combination key3
  generalize n * (2 * (s : ℤ) + 1) - s * j - s = Y at key4
  omega

theorem theta0_small {ξ : ℝ} (hξ : 0 < ξ) :
    2 + 2 * Real.cos (theta0 (⌈32 / ξ⌉₊)) < ξ / 2 := by
  set s := ⌈32 / ξ⌉₊
  set q : ℝ := 2 * s + 1 with hqdef
  have hs : 32 / ξ ≤ s := Nat.le_ceil _
  have hq1 : 1 ≤ q := by rw [hqdef]; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hq0 : 0 < q := by linarith
  have hqξ : 32 / ξ < q := by rw [hqdef]; linarith
  have e : theta0 s = Real.pi - Real.pi / q := by
    rw [theta0, hqdef]
    field_simp
    ring
  rw [e, Real.cos_pi_sub]
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / q)
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hp2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hqq : q ≤ q ^ 2 := by nlinarith
  have h1 : (Real.pi / q) ^ 2 ≤ 16 / q := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hq0]
    nlinarith [mul_le_mul_of_nonneg_right hp2 hq0.le]
  have h2 : 16 / q < ξ / 2 := by
    rw [div_lt_div_iff₀ hq0 (by norm_num)]
    rw [div_lt_iff₀ hξ] at hqξ
    linarith
  linarith

theorem exists_traceFam_pos (A₀ : ℝ) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ CW : ℝ, 1 ≤ CW ∧
    ∀ t : ℝ, 0 < t → t ≤ A₀ → ∃ v : ℝ → Fin d → ℂ,
      TraceFam d t (min (1 / 4) t / 4) CW v ∧ PosPowers v (min (1 / 4) t / 4) := by
  set R₀ : ℕ := ⌈A₀⌉₊ + 1 with hR₀
  refine ⟨4 * (R₀ + 3), fun d hd => ?_⟩
  obtain ⟨R, a, hR1, hR2, rfl⟩ : ∃ R a : ℕ, R₀ ≤ R ∧ R ≤ R₀ + 2 ∧
      d = (2 * (R + 1) + a) + ((R + (1 + a)) + (R + (1 + a))) :=
    ⟨R₀ + (d + 2 + 2 * R₀) % 3, (d - 4 * (R₀ + (d + 2 + 2 * R₀) % 3 + 1)) / 3, by omega,
      by omega, by omega⟩
  have hR1' : 1 ≤ R := by omega
  refine ⟨gapM R, one_le_gapM R, fun t ht0 htA => ?_⟩
  set ξ : ℝ := min (1 / 4) t with hξ
  have hξ0 : 0 < ξ := lt_min (by norm_num) ht0
  have hξt : ξ ≤ t := min_le_right _ _
  have hξ4 : ξ ≤ 1 / 4 := min_le_left _ _
  set θ₀ := theta0 (⌈32 / ξ⌉₊)
  have hv0 : 0 < 2 + 2 * Real.cos θ₀ := by
    have := theta0_pos (⌈32 / ξ⌉₊) 1
    simpa using this
  have hv1 : 2 + 2 * Real.cos θ₀ < ξ / 2 := theta0_small hξ0
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1'
  have hA : A₀ + 1 ≤ (R : ℝ) := by
    have : (R₀ : ℝ) ≤ R := by exact_mod_cast hR1
    rw [hR₀] at this
    push_cast at this
    linarith [Nat.le_ceil A₀]
  have hc2 : ∀ b : ℝ, |b| ≤ ξ / 4 → |posC R t θ₀ b| ≤ 2 := by
    intro b hb
    rw [abs_le] at hb ⊢
    rw [posC]
    constructor
    · have : 0 ≤ (t + b - (2 + 2 * Real.cos θ₀)) / R :=
        div_nonneg (by linarith) hR0.le
      linarith
    · have : (t + b - (2 + 2 * Real.cos θ₀)) / R ≤ 4 := by
        rw [div_le_iff₀ hR0]
        linarith
      linarith
  have hcos2 := cos_two_pi_div_three
  refine ⟨posV R a t θ₀, fam_of_Wr (posC R t θ₀) hR1' (fun b i => norm_eigv _ _ _ i)
    (fun b => det_eigv _ _ _) (fun b => eigv_real _ _ _) (fun b hb => ?_) (fun b => ?_)
    (fun b _ => ?_) hc2 (by positivity), fun b hb j hj => ?_⟩
  · have h := sum_pow_posV R a t θ₀ b 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [h]
    have hcl : 2 * Real.cos (Real.arccos (posC R t θ₀ b / 2)) = posC R t θ₀ b := clampC_eq (hc2 b hb)
    have hreal : ((2 * (R + 1) + a : ℕ) : ℝ) + (R * posC R t θ₀ b +
        (2 * Real.cos θ₀ + a * (2 * (-1 / 2)))) = t + b := by
      rw [posC]
      push_cast
      field_simp
      ring
    rw [hcl, hcos2, hreal]
    push_cast
    rfl
  · rw [Wv, lin_posV, lin_posV, ratio_cancel _ _ _ (by
      rw [map_mul, map_pow, map_mul, map_pow, constantCoeff_linear, cc_pairPoly, cc_pairPoly,
        one_pow, one_pow, one_mul, one_mul]
      exact one_ne_zero), Wr]
  · rw [posC, posC]
    ring
  · refine ⟨_, ?_, sum_pow_posV R a t θ₀ b j⟩
    have h1 := Real.neg_one_le_cos (j * Real.arccos (posC R t θ₀ b / 2))
    have h2 := theta0_pos (⌈32 / ξ⌉₊) j
    have h3 := cube_nonneg j
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    push_cast
    nlinarith

theorem diagonal_mem_SU {n : ℕ} {v : Fin n → ℂ} (hn : ∀ i, ‖v i‖ = 1) (hd : ∏ i, v i = 1) :
    Matrix.diagonal v ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.det_diagonal]
  refine ⟨?_, hd⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn i]
  simp

theorem charpolyRev_diagonal {n : ℕ} (v : Fin n → ℂ) :
    ((Matrix.diagonal v).charpolyRev : PowerSeries ℂ) = ∏ i, (1 - C (v i) * X) := by
  rw [Matrix.charpolyRev, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
  ring

end Selberg.NearOne
