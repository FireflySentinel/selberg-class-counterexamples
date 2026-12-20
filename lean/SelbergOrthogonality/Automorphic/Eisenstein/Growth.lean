module

public import SelbergOrthogonality.Automorphic.Eisenstein.Bound
public import SelbergOrthogonality.Automorphic.Reduce.Siegel
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped SchwartzMap Matrix FourierTransform
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

namespace Setup

variable {Φf : FinSB n} {g : AdelicGL n} (σ : Setup Φf g)

lemma shift_norm_le (r : Fin n → Fin σ.K) : ‖σ.shift r‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hK : (0 : ℝ) < σ.K := by exact_mod_cast σ.K_pos
  rw [Real.norm_eq_abs, shift, abs_of_nonneg (by positivity), div_le_one hK]
  exact_mod_cast (r i).isLt.le

lemma shift_sep (r : Fin n → Fin σ.K) (m : Fin n → ℤ) (h : intVec m + σ.shift r ≠ 0) :
    (σ.K : ℝ)⁻¹ ≤ ‖intVec m + σ.shift r‖ := by
  obtain ⟨i, hi⟩ : ∃ i, (intVec m + σ.shift r) i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (funext hc)
  have hK : (0 : ℝ) < σ.K := by exact_mod_cast σ.K_pos
  refine le_trans ?_ (norm_le_pi_norm _ i)
  have e : (intVec m + σ.shift r) i = ((m i * σ.K + (r i : ℕ) : ℤ) : ℝ) / σ.K := by
    simp only [Pi.add_apply, intVec, shift]
    push_cast
    field_simp
  rw [e] at hi ⊢
  have hz : (m i * σ.K + (r i : ℕ) : ℤ) ≠ 0 := by
    intro hz
    apply hi
    rw [hz]
    simp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hK, inv_eq_one_div]
  gcongr
  exact_mod_cast Int.one_le_abs hz

lemma pair_f_sub (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (σ.pair Φ hn).f t - (σ.pair Φ hn).f₀ = ∑ r, σ.coeff r *
      ∑' m, if intVec m + σ.shift r = 0 then 0 else
        (1 : (Fin n → ℤ) → ℂ) m * ofEuc (σ.schwartz Φ) (t • (intVec m + σ.shift r)) := by
  simp only [pair, combine, ThetaData.pair, ThetaData.ofSchwartz]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, theta_sub_const (isRapid_ofEuc _) (fun _ => by simp) _ ht]

lemma pair_g_sub (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (σ.pair Φ hn).g t - (σ.pair Φ hn).g₀ = ∑ r, σ.coeff r *
      ∑' m, if intVec m + 0 = 0 then 0 else
        charE (σ.shift r) m * fourierR (ofEuc (σ.schwartz Φ)) (t • (intVec m + 0)) := by
  simp only [pair, combine, ThetaData.pair]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, theta_sub_const (ThetaData.ofSchwartz (σ.schwartz Φ) (σ.shift r)).rapidDual
    (fun m => (norm_charE _ m).le) _ ht]
  rfl

lemma norm_f_sub_le (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) {R : ℕ} (hR : 2 * n ≤ R) {C : ℝ}
    (hC : ∀ y, ‖ofEuc Φ y‖ ≤ C * ((1 + ‖y‖) ^ R)⁻¹) {t : ℝ} (ht : 1 ≤ t) :
    ‖(σ.pair Φ hn).f t - (σ.pair Φ hn).f₀‖ ≤ (∑ r, ‖σ.coeff r‖) *
      (C * (4 * (1 + absSum σ.B) / (σ.K : ℝ)⁻¹) ^ R * (t ^ R)⁻¹ * weightSum n) := by
  rw [σ.pair_f_sub Φ hn (by linarith)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hK1 : (1 : ℝ) ≤ σ.K := by exact_mod_cast σ.K_pos
  exact tail_le hR hC σ.A (by linarith [absSum_nonneg σ.B]) (norm_le_of_mul_eq_one σ.A σ.B σ.hAB) (σ.shift r)
    (σ.shift_norm_le r) (by positivity) (inv_le_one_of_one_le₀ hK1) (σ.shift_sep r)
    (fun _ => by simp) ht

lemma fourierR_schwartz (Φ : 𝓢(Euc n, ℂ)) (y : Fin n → ℝ) :
    fourierR (ofEuc (σ.schwartz Φ)) y =
      ((|σ.A.det|⁻¹ : ℝ) : ℂ) * ofEuc (𝓕 Φ) (Matrix.vecMul y σ.Bᵀ) := by
  have h := fourierR_comp_vecMul (ofEuc Φ) σ.A σ.B σ.hAB σ.hBA y
  rw [fourierR_ofEuc] at h
  exact h

lemma transpose_mul_eq_one : σ.Bᵀ * σ.Aᵀ = 1 := by
  rw [← Matrix.transpose_mul, σ.hAB, Matrix.transpose_one]

lemma sep_zero (m : Fin n → ℤ) (h : intVec m + 0 ≠ 0) : (1 : ℝ) ≤ ‖intVec m + 0‖ := by
  rw [add_zero] at h ⊢
  obtain ⟨i, hi⟩ : ∃ i, intVec m i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h (funext hc)
  refine le_trans ?_ (norm_le_pi_norm _ i)
  simp only [intVec] at hi ⊢
  have hz : m i ≠ 0 := by exact_mod_cast hi
  rw [Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hz

lemma norm_g_sub_le (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) {R : ℕ} (hR : 2 * n ≤ R) {C : ℝ}
    (hC : ∀ y, ‖ofEuc (𝓕 Φ) y‖ ≤ C * ((1 + ‖y‖) ^ R)⁻¹) {t : ℝ} (ht : 1 ≤ t) :
    ‖(σ.pair Φ hn).g t - (σ.pair Φ hn).g₀‖ ≤ (∑ r, ‖σ.coeff r‖) *
      ((|σ.A.det|⁻¹ * C) * (4 * (1 + absSum σ.Aᵀ) / 1) ^ R * (t ^ R)⁻¹ * weightSum n) := by
  rw [σ.pair_g_sub Φ hn (by linarith)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [σ.fourierR_schwartz]
  have hC' : ∀ y, ‖((|σ.A.det|⁻¹ : ℝ) : ℂ) * ofEuc (𝓕 Φ) y‖ ≤
      (|σ.A.det|⁻¹ * C) * ((1 + ‖y‖) ^ R)⁻¹ := by
    intro y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC y) (by positivity)
  exact tail_le (G := fun y => ((|σ.A.det|⁻¹ : ℝ) : ℂ) * ofEuc (𝓕 Φ) y) hR hC' σ.Bᵀ
    (by linarith [absSum_nonneg σ.Aᵀ]) (norm_le_of_mul_eq_one σ.Bᵀ σ.Aᵀ σ.transpose_mul_eq_one) 0
    (by rw [norm_zero]; exact zero_le_one) one_pos le_rfl sep_zero
    (fun m => (norm_charE _ m).le) ht

end Setup

def eisenstein₀ (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (s : ℂ) : ℂ :=
  eisenstein Φ Φf g s + Φ 0 * Φf.Φ 0 / (n * s) - eisResidue Φ Φf g / (s - 1)

theorem eisenstein_eq_eisenstein₀ (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (s : ℂ) :
    eisenstein Φ Φf g s =
      eisenstein₀ Φ Φf g s - Φ 0 * Φf.Φ 0 / (n * s) + eisResidue Φ Φf g / (s - 1) := by
  unfold eisenstein₀
  ring

lemma eisenstein₀_eq_pair (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n)
    (P : WeakFEPair ℂ) (hk : P.k = n) (hf : ∀ t ∈ Ioi (0 : ℝ), P.f t = thetaA Φ Φf g t)
    (hf₀ : P.f₀ = Φ 0 * Φf.Φ 0) (s : ℂ) :
    eisenstein₀ Φ Φf g s = P.Λ₀ (n * s) := by
  obtain ⟨h1, h2⟩ := eisenstein_eq_pair hn Φ Φf g P hk hf hf₀
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkc : ((P.k : ℝ) : ℂ) = n := by rw [hk]; push_cast; rfl
  unfold eisenstein₀
  rw [h1, h2, P.Λ₀_eq, hkc, ← hf₀, smul_eq_mul, smul_eq_mul]
  by_cases hs : s = 1
  · subst hs
    simp only [mul_one, sub_self, div_zero, sub_zero, one_div]
    ring
  · have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
    have hs'' : (n : ℂ) - n * s ≠ 0 := by
      rw [show (n : ℂ) - n * s = -(n * (s - 1)) by ring]
      exact neg_ne_zero.2 (mul_ne_zero hn' hs')
    field_simp
    ring

theorem differentiable_eisenstein₀ (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n)
    (g : AdelicGL n) : Differentiable ℂ (eisenstein₀ Φ Φf g) := by
  obtain ⟨hk, hf, hf₀⟩ := chosenPair_spec hn Φ Φf g
  have e : eisenstein₀ Φ Φf g = fun s => (chosenPair hn Φ Φf g).Λ₀ (n * s) :=
    funext (eisenstein₀_eq_pair hn Φ Φf g _ hk hf hf₀)
  rw [e]
  exact fun s => ((chosenPair hn Φ Φf g).differentiable_Λ₀ _).comp s
    (differentiableAt_id.const_mul _)

lemma absSum_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : absSum (c • A) = |c| * absSum A := by
  simp only [absSum, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

lemma absSum_transpose (A : Matrix (Fin n) (Fin n) ℝ) : absSum Aᵀ = absSum A := by
  simp only [absSum, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma abs_entry_le_mnorm (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |A i j| ≤ absSum A :=
  (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma abs_det_le (A : Matrix (Fin n) (Fin n) ℝ) : |A.det| ≤ n.factorial * absSum A ^ n := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => abs_entry_le_mnorm A i j)
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

lemma inv_abs_det_le (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * B = 1) :
    |A.det|⁻¹ ≤ n.factorial * absSum B ^ n := by
  have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  rw [← abs_inv, inv_eq_of_mul_eq_one_right h1]
  exact abs_det_le B

lemma inv_rpow_le {t a : ℝ} {R : ℕ} (ht : 1 ≤ t) (ha : a ≤ R) : (t ^ R)⁻¹ ≤ t ^ (-a) := by
  rw [Real.rpow_neg (by linarith), ← Real.rpow_natCast]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le ht ha)

lemma weightSum_nonneg : 0 ≤ weightSum n := tsum_nonneg fun _ => (weight_pos _).le

lemma Setup.ofKf_periodic (Φf : FinSB n) (g : AdelicGL n) (hg : g.2 ∈ Kf n) :
    ∀ x y, IsIntVec y →
      Φf.Φ (x + ((Setup.ofKf Φf g hg).c₀ : FiniteAdeles) • y) = Φf.Φ x := by
  intro x y hy
  simp only [Setup.c₀, Setup.ofKf, Nat.mul_one]
  exact Φf.periodic x y hy

theorem tail_bounds (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (a : ℝ) :
    ∃ C : ℝ, ∃ A : ℕ, 0 ≤ C ∧ ∀ h : GL (Fin n) ℝ, ∀ k (hk : k ∈ Kf n), ∀ t, 1 < t →
      ‖((Setup.ofKf Φf (h, k) hk).pair Φ hn).f t - ((Setup.ofKf Φf (h, k) hk).pair Φ hn).f₀‖ ≤
          C * realHeight h ^ A * t ^ (-a) ∧
      ‖((Setup.ofKf Φf (h, k) hk).pair Φ hn).g t - ((Setup.ofKf Φf (h, k) hk).pair Φ hn).g₀‖ ≤
          C * realHeight h ^ A * t ^ (-a) := by
  set R : ℕ := 2 * n + ⌈a⌉₊
  have hR : 2 * n ≤ R := Nat.le_add_right _ _
  have haR : a ≤ R := by
    have := Nat.le_ceil a
    have h2 : ((⌈a⌉₊ : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.le_add_left _ _
    linarith
  obtain ⟨C, hC⟩ := isRapid_ofEuc Φ R
  obtain ⟨C', hC'⟩ := isRapid_ofEuc (𝓕 Φ) R
  have hC0 : 0 ≤ C := C_nonneg hC
  have hC'0 : 0 ≤ C' := C_nonneg hC'
  set σ₁ := Setup.ofKf Φf (1, 1) (one_mem _)
  set S : ℝ := ∑ r : Fin n → Fin σ₁.K,
    ‖finPart Φf 1 (fun i => ((r i : ℕ) : ℚ) / σ₁.D₁)‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set W := weightSum n
  have hW0 : 0 ≤ W := weightSum_nonneg
  set K₀ : ℝ := (σ₁.K : ℝ)
  set c₀ : ℝ := (σ₁.c₀ : ℝ)
  have hK₀ : 0 < K₀ := by simp only [K₀]; exact_mod_cast σ₁.K_pos
  have hc₀ : 1 ≤ c₀ := by simp only [c₀]; exact_mod_cast σ₁.c₀_pos
  set T₁ := S * C * (4 * K₀) ^ R * W
  set T₂ := S * n.factorial * C' * (4 * c₀) ^ R * W
  have hT₁ : 0 ≤ T₁ := by positivity
  have hT₂ : 0 ≤ T₂ := by positivity
  refine ⟨T₁ + T₂, R + n, by positivity, ?_⟩
  intro h k hk t ht
  set σ := Setup.ofKf Φf (h, k) hk
  set H := realHeight h
  have hH : 1 ≤ H := one_le_realHeight h
  have hS : ∑ r, ‖σ.coeff r‖ = S :=
    sum_finPart_Kf (fun z => ‖z‖) Φf hk σ.D₁_pos σ.K_pos (Setup.ofKf_periodic Φf (h, k) hk)
  have hσK : (σ.K : ℝ) = K₀ := rfl
  have hA : σ.A = c₀ • (h : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hB : σ.B = c₀⁻¹ • ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := rfl
  set L := 1 + absSum σ.B
  set L' := 1 + absSum σ.Aᵀ
  set dA := |σ.A.det|⁻¹
  have hL0 : 0 ≤ L := by linarith [absSum_nonneg σ.B]
  have hdA0 : 0 ≤ dA := by positivity
  have hLH : L ≤ H := by
    simp only [L, H, realHeight_eq, hB, absSum_smul, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < c₀)]
    have h1 : c₀⁻¹ * absSum ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤
        absSum ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have := absSum_nonneg ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      calc c₀⁻¹ * _ ≤ 1 * _ := by gcongr; exact inv_le_one_of_one_le₀ hc₀
        _ = _ := one_mul _
    linarith [absSum_nonneg (h : Matrix (Fin n) (Fin n) ℝ)]
  have hL'H : L' ≤ c₀ * H := by
    simp only [L', H, realHeight_eq, absSum_transpose, hA, absSum_smul,
      abs_of_pos (by linarith : (0 : ℝ) < c₀)]
    nlinarith [absSum_nonneg (h : Matrix (Fin n) (Fin n) ℝ),
      absSum_nonneg ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)]
  have hdA : dA ≤ n.factorial * H ^ n := by
    refine (inv_abs_det_le σ.A σ.B σ.hAB).trans ?_
    gcongr
    · exact absSum_nonneg _
    · linarith
  have h2 := inv_rpow_le ht.le haR
  have hta : 0 ≤ t ^ (-a) := Real.rpow_nonneg (by linarith) _
  have htR : 0 ≤ (t ^ R)⁻¹ := by
    have : 0 < t := by linarith
    positivity
  have hHn : H ^ R ≤ H ^ (R + n) := pow_le_pow_right₀ hH (Nat.le_add_right _ _)
  constructor
  · have h1 := σ.norm_f_sub_le Φ hn hR hC ht.le
    rw [hS] at h1
    refine h1.trans ?_
    have hX : 4 * L / (σ.K : ℝ)⁻¹ ≤ 4 * K₀ * H := by
      rw [div_inv_eq_mul, hσK]
      nlinarith
    have hX0 : 0 ≤ 4 * L / (σ.K : ℝ)⁻¹ := by positivity
    have hp : (4 * L / (σ.K : ℝ)⁻¹) ^ R ≤ (4 * K₀) ^ R * H ^ (R + n) := by
      calc (4 * L / (σ.K : ℝ)⁻¹) ^ R ≤ (4 * K₀ * H) ^ R := pow_le_pow_left₀ hX0 hX R
        _ = (4 * K₀) ^ R * H ^ R := mul_pow _ _ _
        _ ≤ (4 * K₀) ^ R * H ^ (R + n) := by gcongr
    calc S * (C * (4 * L / (σ.K : ℝ)⁻¹) ^ R * (t ^ R)⁻¹ * W)
        = S * C * W * (4 * L / (σ.K : ℝ)⁻¹) ^ R * (t ^ R)⁻¹ := by ring
      _ ≤ S * C * W * ((4 * K₀) ^ R * H ^ (R + n)) * t ^ (-a) := by gcongr
      _ = T₁ * H ^ (R + n) * t ^ (-a) := by ring
      _ ≤ (T₁ + T₂) * H ^ (R + n) * t ^ (-a) := by gcongr; linarith
  · have h1 := σ.norm_g_sub_le Φ hn hR hC' ht.le
    rw [hS] at h1
    refine h1.trans ?_
    have hY : 4 * L' / 1 ≤ 4 * c₀ * H := by rw [div_one]; nlinarith
    have hY0 : 0 ≤ (4 * L' / 1) ^ R := pow_nonneg (by linarith [absSum_nonneg σ.Aᵀ]) _
    have hp : (4 * L' / 1) ^ R ≤ (4 * c₀) ^ R * H ^ R := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [absSum_nonneg σ.Aᵀ]) hY R
    calc S * ((dA * C') * (4 * L' / 1) ^ R * (t ^ R)⁻¹ * W)
        = S * C' * W * dA * (4 * L' / 1) ^ R * (t ^ R)⁻¹ := by ring
      _ ≤ S * C' * W * (n.factorial * H ^ n) * ((4 * c₀) ^ R * H ^ R) * t ^ (-a) := by gcongr
      _ = T₂ * H ^ (R + n) * t ^ (-a) := by rw [pow_add]; ring
      _ ≤ (T₁ + T₂) * H ^ (R + n) * t ^ (-a) := by gcongr; linarith

lemma strip_denoms {b : ℝ} {s : ℂ} (hs : |s.re| ≤ b) :
    1 ≤ (n * |b| + n + 1) - ((n : ℂ) * s).re ∧ 1 ≤ (n * |b| + n + 1) - n + ((n : ℂ) * s).re := by
  have hre : ((n : ℂ) * s).re = n * s.re := by simp [Complex.mul_re]
  have hb1 : s.re ≤ |b| := (le_abs_self _).trans (hs.trans (le_abs_self b))
  have hb2 : -s.re ≤ |b| := (neg_le_abs _).trans (hs.trans (le_abs_self b))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hre]
  constructor <;> nlinarith

theorem norm_eisenstein₀_le (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (b : ℝ) :
    ∃ C : ℝ, ∃ A : ℕ, ∀ h : GL (Fin n) ℝ, ∀ k ∈ Kf n, ∀ s : ℂ, |s.re| ≤ b →
      ‖eisenstein₀ Φ Φf (h, k) s‖ ≤ C * realHeight h ^ A := by
  obtain ⟨C, A, hC0, hb⟩ := tail_bounds hn Φ Φf (n * |b| + n + 1)
  refine ⟨2 * C, A, fun h k hk s hs => ?_⟩
  set σ := Setup.ofKf Φf (h, k) hk
  set P := σ.pair Φ hn
  obtain ⟨hd1, hd2⟩ := strip_denoms (n := n) hs
  have hk' : P.k = n := σ.pair_k Φ hn
  have hd2' : 1 ≤ (n * |b| + n + 1) - P.k + ((n : ℂ) * s).re := by rw [hk']; exact hd2
  have hCH : 0 ≤ C * realHeight h ^ A := mul_nonneg hC0 (pow_nonneg (by linarith [one_le_realHeight h]) _)
  have hΛ := P.norm_Λ₀_le ((n : ℂ) * s) (by linarith) (by linarith)
    (fun t ht => (hb h k hk t ht).1) (fun t ht => (hb h k hk t ht).2)
  have hε : ‖P.ε‖ = 1 := by rw [show P.ε = 1 from rfl, norm_one]
  rw [hε, one_mul] at hΛ
  have hE : eisenstein₀ Φ Φf (h, k) s = P.Λ₀ (n * s) :=
    eisenstein₀_eq_pair hn Φ Φf (h, k) P (σ.pair_k Φ hn) (fun _ ht => σ.pair_f Φ hn ht)
      (σ.pair_f₀ Φ hn) s
  rw [hE]
  calc ‖P.Λ₀ (n * s)‖ ≤ C * realHeight h ^ A + C * realHeight h ^ A :=
        hΛ.trans (add_le_add (div_le_self hCH hd1) (div_le_self hCH hd2'))
    _ = 2 * C * realHeight h ^ A := by ring

theorem norm_eisResidue_le (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) :
    ∃ C : ℝ, ∀ h : GL (Fin n) ℝ, ∀ k ∈ Kf n, ‖eisResidue Φ Φf (h, k)‖ ≤ C * realHeight h ^ n := by
  refine ⟨‖∫ v, Φ v‖ * n.factorial * ‖finMass Φf 1‖ / n, fun h k hk => ?_⟩
  rw [eisResidue_eq hn, show ((h, k) : AdelicGL n).2 = k from rfl, finMass_Kf hn Φf hk]
  have hd := inv_abs_det_le (h : Matrix (Fin n) (Fin n) ℝ)
    ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (mul_inv_GL h)
  have hm : absSum ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ realHeight h := by
    rw [realHeight_eq]; linarith [absSum_nonneg (h : Matrix (Fin n) (Fin n) ℝ)]
  have hd2 : |(h : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ ≤ n.factorial * realHeight h ^ n :=
    hd.trans (by gcongr; exact absSum_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_natCast]
  rw [div_le_iff₀ hn']
  calc ‖∫ v, Φ v‖ * |(h : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ * ‖finMass Φf 1‖
      ≤ ‖∫ v, Φ v‖ * (n.factorial * realHeight h ^ n) * ‖finMass Φf 1‖ := by gcongr
    _ = ‖∫ v, Φ v‖ * n.factorial * ‖finMass Φf 1‖ / n * realHeight h ^ n * n := by
        field_simp

end Selberg.Automorphic.Eisenstein
