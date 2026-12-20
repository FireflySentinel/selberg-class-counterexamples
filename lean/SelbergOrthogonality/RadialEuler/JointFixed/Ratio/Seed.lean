module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs

@[expose] public section

noncomputable section

open Finset

namespace Selberg.RadialEuler.RatioAux

open Selberg.Radial Selberg.Interpolation

theorem sConst_eq {b Q : ℝ} (hQ : 0 < Q) : sConst b Q = (Q : ℂ) ^ (1 - b / 4 : ℂ) := by
  rw [sConst, Complex.ofReal_cpow hQ.le, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_ofNat]

theorem alg4 {A B Γ C P H : ℂ} (h1 : A * C = 1) (h2 : B * P = 1) (hΓ : Γ ≠ 0) :
    A * B * Γ * (C * (P * H / Γ)) = H := by
  rw [show A * B * Γ * (C * (P * H / Γ)) = (A * C) * (B * P) * H * (Γ / Γ) by ring, h1, h2,
    div_self hΓ]
  ring

theorem cFac_mul_mMain {d Q cW ϑ : ℝ} (hd : 0 < d) (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) :
    cFac d Q s * mMain Q (d / 2) cW ϑ s = mainH (d / 2) cW ϑ s := by
  unfold cFac mMain mRad
  have hΓ : Complex.Gamma (((d / 2 : ℝ) : ℂ) * s) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.re_ofReal_mul]
    positivity
  have hπ : (0 : ℝ) < Real.pi ^ (-(d / 2)) := Real.rpow_pos_of_pos Real.pi_pos _
  have e1 : ((Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s * (Real.pi : ℂ) ^ (((d / 2 : ℝ) : ℂ) * s) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hπ.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'), ← Complex.exp_add,
      ← Complex.ofReal_log hπ.le, ← Complex.ofReal_log Real.pi_pos.le, Real.log_rpow Real.pi_pos]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have e2 : (Q : ℂ) ^ s * (Q : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hQ.ne'), add_neg_cancel,
      Complex.cpow_zero]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hQ.le hπ.le]
  exact alg4 e2 e1 hΓ

theorem ratio_alg {c₁ c₂ M₁ M₂ H S W E₁ E₂ : ℂ} (h1 : c₁ * M₁ = H) (h2 : c₂ * M₂ = H)
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (hS : S ≠ 0) (hc : c₁ ≠ 0) :
    c₁ * (S * M₁ * W + E₁ + c₂ / c₁ * E₂) = S * H * (W + E₁ / (S * M₁) + E₂ / (S * M₂)) := by
  have hc₂ : c₂ = c₁ * M₁ / M₂ := by rw [eq_div_iff hM₂, h2, h1]
  subst hc₂
  rw [← h1]
  field_simp

theorem re_mul_pos {S H R : ℂ} {q : ℝ} (hS : S = (q : ℂ)) (hq : 0 < q) (hHi : H.im = 0)
    (hHr : 0 < H.re) (hR : 0 < R.re) : 0 < (S * H * R).re := by
  subst hS
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hHi, zero_mul,
    mul_zero, sub_zero, add_zero]
  have := mul_pos (mul_pos hq hHr) hR
  linarith

theorem sm_lower {d b cW ϑ : ℝ} (hd : 3 < d) (hb₁ : 1 / d < b) (hb₃ : b < 1 / 2)
    (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : ℝ, 0 < Q → ∀ s : ℂ, b ≤ s.re → s.re ≤ 1 - b →
      0 < ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖ ∧
        ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ ≤ A * Q ^ (s.re - 1 + b / 4) := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb₁
  have hdb : 1 < d * b := by
    have := (div_lt_iff₀ hd0).mp hb₁
    linarith
  obtain ⟨c, C, hc, _, hmm⟩ := mMain_height_substrip (D := d / 2) (by linarith) hcW hϑ0 hϑ1
    (σ₁ := b) (σ₂ := 1 - b) hb0 (by linarith)
  obtain ⟨Cl, hCl, hlam⟩ := CostBlock.lam_le (D := d / 2) (by linarith) hcW.le hϑ0 hϑ1
    (ν := d / 2 * b - 1 / 2) (by linarith)
  refine ⟨Cl / c, by positivity, fun Q hQ s hs1 hs2 => ?_⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = 2 + |s.im| := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hXd]; linarith [abs_nonneg s.im]
  have hX0 : 0 < X := by linarith
  have hdb' : d * b ≤ d * (1 - s.re) := mul_le_mul_of_nonneg_left (by linarith) hd0.le
  have he : 0 ≤ d / 2 * (1 - s.re) - 1 / 2 := by nlinarith
  have hh := CostBlock.height_lower (Q := Q) (cW := cW) (ϑ := ϑ) (D := d / 2) hQ hX1 hcW.le
    hϑ0.le (by linarith) (s := s) hXd.le (by rw [hXd]; linarith [abs_nonneg s.im]) he
  have hΛ0 : 0 < Real.exp (aDecay cW ϑ (d / 2 * Real.log (4 * X))) * (1 + Real.log (4 * X)) := by
    have : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    positivity
  have hl := hlam X hX1
  have hXe : X ^ (d / 2 * b - 1 / 2) ≤ X ^ (d / 2 * (1 - s.re) - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have hHS : Q ^ (-s.re) / Cl ≤ heightSize Q (d / 2) cW ϑ s := by
    refine le_trans ?_ hh
    rw [div_le_div_iff₀ hCl hΛ0]
    have hq : 0 ≤ Q ^ (-s.re) := by positivity
    calc Q ^ (-s.re) * (Real.exp (aDecay cW ϑ (d / 2 * Real.log (4 * X))) *
          (1 + Real.log (4 * X))) ≤ Q ^ (-s.re) * (Cl * X ^ (d / 2 * b - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hl hq
      _ ≤ Q ^ (-s.re) * (Cl * X ^ (d / 2 * (1 - s.re) - 1 / 2)) := by gcongr
      _ = Q ^ (-s.re) * X ^ (d / 2 * (1 - s.re) - 1 / 2) * Cl := by ring
  have hm := (hmm Q hQ s hs1 hs2).1
  have hQz : ‖(Q : ℂ) ^ (1 - b / 4 : ℂ)‖ = Q ^ (1 - b / 4) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ]
    congr 1
    simp
  have hlow : Q ^ (1 - b / 4) * (c * (Q ^ (-s.re) / Cl)) ≤
      ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖ := by
    rw [norm_mul, hQz]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hHS hc.le).trans hm) (by positivity)
  have hpos : 0 < Q ^ (1 - b / 4) * (c * (Q ^ (-s.re) / Cl)) := by positivity
  refine ⟨hpos.trans_le hlow, (inv_anti₀ hpos hlow).trans (le_of_eq ?_)⟩
  have e : Q ^ (s.re - 1 + b / 4) * (Q ^ (1 - b / 4) * Q ^ (-s.re)) = 1 := by
    rw [← Real.rpow_add hQ, ← Real.rpow_add hQ]
    have : s.re - 1 + b / 4 + (1 - b / 4 + -s.re) = 0 := by ring
    rw [this, Real.rpow_zero]
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hpos.ne']
  calc Cl / c * Q ^ (s.re - 1 + b / 4) * (Q ^ (1 - b / 4) * (c * (Q ^ (-s.re) / Cl))) =
        (Q ^ (s.re - 1 + b / 4) * (Q ^ (1 - b / 4) * Q ^ (-s.re))) * ((Cl / c) * (c / Cl)) := by
        ring
    _ = 1 := by
        rw [e, div_mul_div_comm, mul_comm Cl c, div_self (by positivity), mul_one]

theorem excl_pow {T X y u u₀ ρ σ b η₀ : ℝ} {k : ℕ} (hT : 1 ≤ T) (hX0 : 0 ≤ X) (hX : X ≤ 5 * T)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hρ : ρ ≤ 1) (hσ : b ≤ σ) (hη : 0 < η₀)
    (hk : (1 + η₀) / u₀ + 3 < k * η₀) (hy : T ^ ((1 + η₀) / u) < y) :
    y ^ (ρ - σ) * (X * y ^ (-u)) ^ k ≤ 5 ^ k * y ^ (-b) := by
  have hu0 : 0 < u := lt_of_lt_of_le hu₀ hu
  have hT0 : 0 < T := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + η₀) / u := ⟨_, rfl⟩
  rw [← ha] at hy
  have hTa : 0 < T ^ a := Real.rpow_pos_of_pos hT0 a
  have hy0 : 0 < y := lt_trans hTa hy
  have hk1 : 1 + η₀ < k * η₀ * u₀ := by
    have h := (div_lt_iff₀ hu₀).mp (show (1 + η₀) / u₀ < k * η₀ by linarith)
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hku : 1 ≤ (k : ℝ) * u := by
    by_contra hcon
    push Not at hcon
    have h1 : (k : ℝ) * u₀ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hk0) hcon
    nlinarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ρ - σ - u * k + b := ⟨_, rfl⟩
  have he0 : e ≤ 0 := by rw [he]; nlinarith
  have hpow : (X * y ^ (-u)) ^ k = X ^ k * y ^ (-u * k) := by
    rw [mul_pow, ← Real.rpow_natCast (y ^ (-u)) k, ← Real.rpow_mul hy0.le]
  have hsplit : y ^ (ρ - σ) * y ^ (-u * k) = y ^ (-b) * y ^ e := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0, he]
    congr 1
    ring
  have hye : y ^ e ≤ T ^ (a * e) := by
    rw [Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_nonpos hTa hy.le he0
  have hXk : X ^ k ≤ 5 ^ k * T ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hX0 hX k
  have hq : (ρ - σ + b) / u ≤ 1 / u₀ := by
    rcases le_or_gt (ρ - σ + b) 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h hu0.le).trans (by positivity)
    · calc (ρ - σ + b) / u ≤ 1 / u := by gcongr; linarith
        _ ≤ 1 / u₀ := one_div_le_one_div_of_le hu₀ hu
  have hae : a * e = (1 + η₀) * ((ρ - σ + b) / u) - (1 + η₀) * k := by
    have h : (1 + η₀) / u * (ρ - σ - u * k + b) =
        (1 + η₀) * ((ρ - σ + b) / u) - (1 + η₀) * k * (u / u) := by ring
    rw [div_self hu0.ne', mul_one] at h
    rw [ha, he, h]
  have h1 : (1 + η₀) * ((ρ - σ + b) / u) ≤ (1 + η₀) / u₀ := by
    rw [div_eq_mul_one_div (1 + η₀) u₀]
    exact mul_le_mul_of_nonneg_left hq (by linarith)
  have hexp : (k : ℝ) + a * e ≤ 0 := by
    rw [hae]
    nlinarith
  have hTk : T ^ k * T ^ (a * e) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hT0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hT hexp
  have hyb : 0 ≤ y ^ (-b) := by positivity
  have hyb' : 0 ≤ y ^ (-b) * y ^ e := by positivity
  calc y ^ (ρ - σ) * (X * y ^ (-u)) ^ k = X ^ k * (y ^ (ρ - σ) * y ^ (-u * k)) := by
        rw [hpow]; ring
    _ = X ^ k * (y ^ (-b) * y ^ e) := by rw [hsplit]
    _ ≤ (5 ^ k * T ^ k) * (y ^ (-b) * T ^ (a * e)) :=
        mul_le_mul hXk (mul_le_mul_of_nonneg_left hye hyb) hyb' (by positivity)
    _ = 5 ^ k * y ^ (-b) * (T ^ k * T ^ (a * e)) := by ring
    _ ≤ 5 ^ k * y ^ (-b) * 1 := mul_le_mul_of_nonneg_left hTk (by positivity)
    _ = 5 ^ k * y ^ (-b) := mul_one _

theorem tDy_lt (j : ℤ) : 1 + |(j : ℝ)| < 2 * (2 : ℝ) ^ tDy j := by
  have h0 : (0 : ℤ) ≤ 1 + |j| := by positivity
  have hn : (((1 + |j|).toNat : ℕ) : ℝ) = 1 + |(j : ℝ)| := by
    have h := Int.toNat_of_nonneg h0
    exact_mod_cast h
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (1 + |j|).toNat
  have h' : (((1 + |j|).toNat : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (1 + |j|).toNat).succ : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [hn] at h'
  unfold tDy
  push_cast at h'
  rw [pow_succ] at h'
  linarith

theorem im_le_five {b : ℝ} {j : ℤ} {s : ℂ} (hs : s ∈ kBox b j) :
    2 + |s.im| ≤ 5 * (2 : ℝ) ^ tDy j := by
  obtain ⟨-, -, hv⟩ := hs
  have h := tDy_lt j
  have h1 : |s.im| ≤ |(j : ℝ)| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub s.im j
    linarith
  have hT : (1 : ℝ) ≤ (2 : ℝ) ^ tDy j := one_le_pow₀ (by norm_num)
  linarith

theorem incl_sub (D : Levels) (η₀ : ℝ) (i₀ m : ℕ) :
    incl D η₀ i₀ m ⊆ range (⌊(1 + η₀) / D.u 0 * m⌋₊ + 1) ×ˢ (univ : Finset (Fin (D.M + 1))) :=
  Finset.filter_subset _ _

theorem not_incl {D : Levels} {η₀ : ℝ} (hη : 0 < η₀) (hu0 : 0 < D.u 0) {i₀ m i : ℕ}
    {l : Fin (D.M + 1)} (hi : i₀ ≤ i) (hn : (i, l) ∉ incl D η₀ i₀ m) :
    ((2 : ℝ) ^ m) ^ ((1 + η₀) / D.u l) < (2 : ℝ) ^ i := by
  by_contra h
  push Not at h
  apply hn
  simp only [incl, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true]
  refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hi, h⟩
  have hul : D.u 0 ≤ D.u l := D.mono.monotone (Nat.zero_le _)
  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) i,
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at h
  calc (i : ℝ) ≤ m * ((1 + η₀) / D.u l) := h
    _ ≤ m * ((1 + η₀) / D.u 0) := by gcongr
    _ = (1 + η₀) / D.u 0 * m := by ring

theorem incl_card {D : Levels} {η₀ : ℝ} (hη : 0 < η₀) (hu0 : 0 < D.u 0) (i₀ m : ℕ) :
    ((incl D η₀ i₀ m).card : ℝ) * thT (cOne D η₀) m ≤ 1 / 32 := by
  have ha : 0 ≤ (1 + η₀) / D.u 0 := by positivity
  have hc : (incl D η₀ i₀ m).card ≤ (⌊(1 + η₀) / D.u 0 * m⌋₊ + 1) * (D.M + 1) := by
    refine (Finset.card_le_card (incl_sub D η₀ i₀ m)).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  have hfl : (⌊(1 + η₀) / D.u 0 * m⌋₊ : ℝ) ≤ (1 + η₀) / D.u 0 * m := Nat.floor_le (by positivity)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcR : ((incl D η₀ i₀ m).card : ℝ) ≤ ((1 + η₀) / D.u 0 * m + 1) * (D.M + 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at h
    refine h.trans ?_
    gcongr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (2 * 2 ^ m) = (m + 1) * Real.log 2 := by
    rw [← pow_succ', Real.log_pow, Nat.cast_succ]
  have hden : 32 * cOne D η₀ * Real.log (2 * 2 ^ m) =
      32 * ((D.M + 1) * ((1 + η₀) / D.u 0 + 1) * (m + 1)) := by
    unfold cOne
    rw [hlog]
    calc 32 * ((D.M + 1) * ((1 + η₀) / D.u 0 + 1) / Real.log 2) * ((m + 1) * Real.log 2) =
          32 * ((D.M + 1) * ((1 + η₀) / D.u 0 + 1) * (m + 1)) * (Real.log 2 / Real.log 2) := by
          ring
      _ = _ := by rw [div_self hl2.ne', mul_one]
  unfold thT
  rw [hden]
  have hpos : 0 < 32 * ((D.M + 1) * ((1 + η₀) / D.u 0 + 1) * (m + 1)) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]
  have h1 : (1 + η₀) / D.u 0 * m + 1 ≤ ((1 + η₀) / D.u 0 + 1) * (m + 1) := by nlinarith
  have h2 : ((incl D η₀ i₀ m).card : ℝ) ≤ ((1 + η₀) / D.u 0 + 1) * (m + 1) * (D.M + 1) :=
    hcR.trans (by gcongr)
  nlinarith

theorem two_pow_i0_le {Q : ℝ} (hQ : 1 ≤ Q) : (2 : ℝ) ^ i0 Q ≤ Q ^ (4 / 5 : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hl : 0 ≤ (4 / 5) * Real.logb 2 Q := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hQ
    positivity
  unfold i0
  rw [← Real.rpow_natCast]
  calc (2 : ℝ) ^ (⌊(4 / 5) * Real.logb 2 Q⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((4 / 5) * Real.logb 2 Q) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hl)
    _ = Q ^ (4 / 5 : ℝ) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hQ0]

theorem hasSum_inc {n N : ℕ} (I : Finset (ℕ × Fin n)) (hI : I ⊆ range N ×ˢ univ)
    (f : ℕ → Fin n → ℝ) :
    HasSum (fun i => ∑ l : Fin n, if (i, l) ∈ I then f i l else 0) (∑ p ∈ I, f p.1 p.2) := by
  have h1 : ∀ i ∉ range N, (∑ l : Fin n, if (i, l) ∈ I then f i l else 0) = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right_iff]
    intro hm
    exact absurd (Finset.mem_product.mp (hI hm)).1 hi
  have h2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h1
  have h3 : ∑ i ∈ range N, ∑ l : Fin n, (if (i, l) ∈ I then f i l else 0) =
      ∑ p ∈ I, f p.1 p.2 := by
    rw [← Finset.sum_product (s := range N) (t := univ)
      (f := fun p => if p ∈ I then f p.1 p.2 else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hI]
  rwa [h3] at h2

theorem eFull_bound {d b cW ϑ : ℝ} (gp : GridParams d b) (hd : 3 < d) (hb₁ : 1 / d < b)
    (hb₃ : b < 1 / 2) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {K : ℝ → ℝ}
    (hK : ∀ σ₁, 0 ≤ K σ₁) :
    ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ X : JointData (lvOf gp).L, X.i₀ = i0 Q →
      BlockSpec b (lvOf gp) K Q X → ∀ blk : ℕ → Fin (gp.D.M + 1) → ℂ → ℂ,
      (∀ i l z, blk i l z = blockE (2 ^ i) (X.ba i l) (X.bv i l) z) →
      ∀ (j : ℤ) (s : ℂ), s ∈ kBox b j →
        ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s /
            ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖ ≤
          1 / 32 + ∑ il ∈ incl gp.D gp.η0 (i0 Q) (tDy j), excessU Q d cW ϑ b (blk il.1 il.2) j := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb₁
  obtain ⟨A, hA, hSM⟩ := sm_lower hd hb₁ hb₃ hcW hϑ0 hϑ1
  have hu₀ : 0 < gp.D.u 0 := by linarith [gp.u0_ge]
  have hKb0 : 0 ≤ K b := hK b
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ (-b) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr1' : 0 < 1 - r := by linarith
  obtain ⟨Bex, hBex⟩ : ∃ B : ℝ, B = (gp.D.M + 1) * (K b * 5 ^ gp.D.k) * (1 - r)⁻¹ := ⟨_, rfl⟩
  have hBex0 : 0 ≤ Bex := by rw [hBex]; positivity
  obtain ⟨Ctot, hCtot⟩ : ∃ C : ℝ, C = A * (1 + K b + Bex) := ⟨_, rfl⟩
  have hev : ∀ᶠ Q : ℝ in Filter.atTop, 1 ≤ Q ∧ Ctot * Q ^ (-(b / 5)) ≤ 1 / 32 := by
    refine (Filter.eventually_ge_atTop 1).and ?_
    have ht := (tendsto_rpow_neg_atTop (by positivity : 0 < b / 5)).const_mul Ctot
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Q₀ 1, le_max_right _ _, fun Q hQ X hi₀ hBS blk hblk j s hs => ?_⟩
  obtain ⟨hQ1, hQsmall⟩ := hQ₀ Q (le_trans (le_max_left _ _) hQ)
  have hQ0 : 0 < Q := by linarith
  have hs' := hs
  obtain ⟨hs1, hs2, -⟩ := hs'
  obtain ⟨hSpos, hSinv⟩ := hSM Q hQ0 s hs1 hs2
  have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ tDy j := one_le_pow₀ (by norm_num)
  have hX5 : 2 + |s.im| ≤ 5 * (2 : ℝ) ^ tDy j := im_le_five hs
  have hexcl : ∀ (i : ℕ) (l : Fin (gp.D.M + 1)), X.i₀ ≤ i →
      (i, l) ∉ incl gp.D gp.η0 (i0 Q) (tDy j) →
      ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ ≤ K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k * r ^ i := by
    intro i l hi hn
    have h : ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ ≤
        K b * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (min 1 (gp.c1 * gp.D.u l) - s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-gp.D.u l)) ^ gp.D.k) :=
      hBS.2.2.2.2 b hb0 i l hi s hs1 hs2
    have hy := not_incl gp.η0_pos hu₀ (by rw [← hi₀]; exact hi) hn
    have hp := excl_pow (T := (2 : ℝ) ^ tDy j) (X := 2 + |s.im|) (y := (2 : ℝ) ^ i)
      (u := gp.D.u l) (u₀ := gp.D.u 0) (ρ := min 1 (gp.c1 * gp.D.u l)) (σ := s.re) (b := b)
      (η₀ := gp.η0) (k := gp.D.k) hT1 (by positivity) hX5 hu₀
      (gp.D.mono.monotone (Nat.zero_le _)) (min_le_left _ _) hs1 gp.η0_pos gp.k_eta hy
    have hri : ((2 : ℝ) ^ i) ^ (-b) = r ^ i := by
      rw [hr, ← Real.rpow_natCast ((2 : ℝ) ^ (-b)) i, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hm : min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-gp.D.u l)) ^ gp.D.k) ≤
        ((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-gp.D.u l)) ^ gp.D.k := min_le_right _ _
    have hn0 : 0 ≤ K b * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (min 1 (gp.c1 * gp.D.u l) - s.re) := by
      positivity
    calc ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖
        ≤ K b * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (min 1 (gp.c1 * gp.D.u l) - s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-gp.D.u l)) ^ gp.D.k) := h
      _ ≤ K b * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (min 1 (gp.c1 * gp.D.u l) - s.re) *
          ((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-gp.D.u l)) ^ gp.D.k :=
          mul_le_mul_of_nonneg_left hm hn0
      _ = K b * Q ^ (-(b / 4)) * (((2 : ℝ) ^ i) ^ (min 1 (gp.c1 * gp.D.u l) - s.re) *
          ((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-gp.D.u l)) ^ gp.D.k) := by ring
      _ ≤ K b * Q ^ (-(b / 4)) * (5 ^ gp.D.k * ((2 : ℝ) ^ i) ^ (-b)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k * r ^ i := by rw [hri]; ring
  have hI := incl_sub gp.D gp.η0 (i0 Q) (tDy j)
  have hFb : ∀ i : ℕ,
      ‖(if X.i₀ ≤ i then ∑ l : Fin (lvOf gp).L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s else 0)‖ ≤
        (∑ l : Fin (gp.D.M + 1), if (i, l) ∈ incl gp.D gp.η0 (i0 Q) (tDy j) then
          ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ else 0) +
        (gp.D.M + 1) * (K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k) * r ^ i := by
    intro i
    have hg0 : 0 ≤ ∑ l : Fin (gp.D.M + 1), (if (i, l) ∈ incl gp.D gp.η0 (i0 Q) (tDy j) then
        ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ else 0) :=
      Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
    have hh0 : 0 ≤ (gp.D.M + 1) * (K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k) * r ^ i := by positivity
    split_ifs with hi
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ l : Fin (gp.D.M + 1), ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖
          ≤ ∑ l : Fin (gp.D.M + 1), ((if (i, l) ∈ incl gp.D gp.η0 (i0 Q) (tDy j) then
              ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ else 0) +
              K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k * r ^ i) := by
            refine Finset.sum_le_sum fun l _ => ?_
            split_ifs with hm
            · have : 0 ≤ K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k * r ^ i := by positivity
              linarith
            · rw [zero_add]
              exact hexcl i l hi hm
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    · rw [norm_zero]
      linarith
  have hh : HasSum (fun i : ℕ => (gp.D.M + 1) * (K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k) * r ^ i)
      ((gp.D.M + 1) * (K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have htsum := tsum_of_norm_bounded
    ((hasSum_inc (incl gp.D gp.η0 (i0 Q) (tDy j)) hI
      (fun i l => ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖)).add hh) hFb
  beta_reduce at htsum
  have h2i : (2 : ℝ) ^ X.i₀ ≤ Q ^ (4 / 5 : ℝ) := by rw [hi₀]; exact two_pow_i0_le hQ1
  have hE0 : ‖eZero X.i₀ X.a₀ X.v₀ s‖ ≤ K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) := by
    refine (hBS.2.2.2.1 b hb0 s hs1 hs2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ((2 : ℝ) ^ X.i₀) ^ (1 - s.re) ≤ (Q ^ (4 / 5 : ℝ)) ^ (1 - s.re) :=
          Real.rpow_le_rpow (by positivity) h2i (by linarith)
      _ = Q ^ (4 / 5 * (1 - s.re)) := by rw [← Real.rpow_mul hQ0.le]
  have hid : (gp.D.M + 1) * (K b * Q ^ (-(b / 4)) * 5 ^ gp.D.k) * (1 - r)⁻¹ =
      Q ^ (-(b / 4)) * Bex := by rw [hBex]; ring
  have n1 := norm_add_le (1 + eZero X.i₀ X.a₀ X.v₀ s)
    (∑' i : ℕ, if X.i₀ ≤ i then ∑ l : Fin (lvOf gp).L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s
      else 0)
  have n2 := norm_add_le (1 : ℂ) (eZero X.i₀ X.a₀ X.v₀ s)
  rw [norm_one] at n2
  have hE : ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s‖ ≤
      (1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex) +
        ∑ p ∈ incl gp.D gp.η0 (i0 Q) (tDy j), ‖blockE (2 ^ p.1) (X.ba p.1 p.2) (X.bv p.1 p.2) s‖ := by
    unfold eFull
    linarith
  have e1 : Q ^ (s.re - 1 + b / 4) * (Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re))) =
      Q ^ (s.re - 1 + 4 / 5 * (1 - s.re)) := by
    rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
    congr 1
    ring
  have e2 : Q ^ (s.re - 1 + b / 4) * Q ^ (-(b / 4)) = Q ^ (s.re - 1) := by
    rw [← Real.rpow_add hQ0]
    congr 1
    ring
  have p1 : Q ^ (s.re - 1 + b / 4) ≤ Q ^ (-(b / 5)) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have p2 : Q ^ (s.re - 1 + 4 / 5 * (1 - s.re)) ≤ Q ^ (-(b / 5)) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have p3 : Q ^ (s.re - 1) ≤ Q ^ (-(b / 5)) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hB0 : 0 ≤ 1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex := by
    positivity
  have hB1 : (1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex) *
      ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ ≤ 1 / 32 := by
    calc (1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex) *
          ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹
        ≤ (1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex) *
          (A * Q ^ (s.re - 1 + b / 4)) := mul_le_mul_of_nonneg_left hSinv hB0
      _ = A * (Q ^ (s.re - 1 + b / 4) +
          K b * (Q ^ (s.re - 1 + b / 4) * (Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)))) +
          Bex * (Q ^ (s.re - 1 + b / 4) * Q ^ (-(b / 4)))) := by ring
      _ = A * (Q ^ (s.re - 1 + b / 4) + K b * Q ^ (s.re - 1 + 4 / 5 * (1 - s.re)) +
          Bex * Q ^ (s.re - 1)) := by rw [e1, e2]
      _ ≤ A * (Q ^ (-(b / 5)) + K b * Q ^ (-(b / 5)) + Bex * Q ^ (-(b / 5))) := by gcongr
      _ = Ctot * Q ^ (-(b / 5)) := by rw [hCtot]; ring
      _ ≤ 1 / 32 := hQsmall
  have hInc : (∑ p ∈ incl gp.D gp.η0 (i0 Q) (tDy j),
      ‖blockE (2 ^ p.1) (X.ba p.1 p.2) (X.bv p.1 p.2) s‖) *
        ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ ≤
      ∑ il ∈ incl gp.D gp.η0 (i0 Q) (tDy j), excessU Q d cW ϑ b (blk il.1 il.2) j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun il hil => ?_
    have hi : X.i₀ ≤ il.1 := by
      rw [hi₀]
      exact (Finset.mem_filter.mp hil).2.1
    have hfun : blk il.1 il.2 = fun z => blockE (2 ^ il.1) (X.ba il.1 il.2) (X.bv il.1 il.2) z :=
      funext (hblk il.1 il.2)
    rw [hfun]
    have hbdd : BddAbove ((fun z => ‖(fun w => blockE (2 ^ il.1) (X.ba il.1 il.2)
        (X.bv il.1 il.2) w) z / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ z)‖) ''
          kBox b j) := by
      refine ⟨A * Q ^ (b / 4) * (K b * Q ^ (-(b / 4)) * (2 : ℝ) ^ il.1), ?_⟩
      rintro _ ⟨z, ⟨hz1, hz2, -⟩, rfl⟩
      obtain ⟨-, hzi⟩ := hSM Q hQ0 z hz1 hz2
      have hb := hBS.2.2.2.2 b hb0 il.1 il.2 hi z hz1 hz2
      have hq : Q ^ (z.re - 1 + b / 4) ≤ Q ^ (b / 4) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have h2i' : (1 : ℝ) ≤ 2 ^ il.1 := one_le_pow₀ (by norm_num)
      have hpow : ((2 : ℝ) ^ il.1) ^ (min 1 (gp.c1 * gp.D.u il.2) - z.re) ≤ (2 : ℝ) ^ il.1 := by
        calc ((2 : ℝ) ^ il.1) ^ (min 1 (gp.c1 * gp.D.u il.2) - z.re) ≤ ((2 : ℝ) ^ il.1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2i'
                (by linarith [min_le_left 1 (gp.c1 * gp.D.u il.2)])
          _ = (2 : ℝ) ^ il.1 := Real.rpow_one _
      have hmin : min 1 (((2 + |z.im|) * ((2 : ℝ) ^ il.1) ^ (-gp.D.u il.2)) ^ gp.D.k) ≤ 1 :=
        min_le_left _ _
      have hmin0 : 0 ≤ min 1 (((2 + |z.im|) * ((2 : ℝ) ^ il.1) ^ (-gp.D.u il.2)) ^ gp.D.k) :=
        le_min zero_le_one (by positivity)
      have hblkb : ‖blockE (2 ^ il.1) (X.ba il.1 il.2) (X.bv il.1 il.2) z‖ ≤
          K b * Q ^ (-(b / 4)) * (2 : ℝ) ^ il.1 := by
        have hb' : ‖blockE (2 ^ il.1) (X.ba il.1 il.2) (X.bv il.1 il.2) z‖ ≤
            K b * Q ^ (-(b / 4)) * ((2 : ℝ) ^ il.1) ^ (min 1 (gp.c1 * gp.D.u il.2) - z.re) *
              min 1 (((2 + |z.im|) * ((2 : ℝ) ^ il.1) ^ (-gp.D.u il.2)) ^ gp.D.k) := hb
        refine hb'.trans ?_
        calc K b * Q ^ (-(b / 4)) * ((2 : ℝ) ^ il.1) ^ (min 1 (gp.c1 * gp.D.u il.2) - z.re) *
              min 1 (((2 + |z.im|) * ((2 : ℝ) ^ il.1) ^ (-gp.D.u il.2)) ^ gp.D.k)
            ≤ K b * Q ^ (-(b / 4)) * (2 : ℝ) ^ il.1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hmin hmin0
                (by positivity)
          _ = K b * Q ^ (-(b / 4)) * (2 : ℝ) ^ il.1 := mul_one _
      show ‖blockE (2 ^ il.1) (X.ba il.1 il.2) (X.bv il.1 il.2) z /
          ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ z)‖ ≤ _
      rw [norm_div]
      calc ‖blockE (2 ^ il.1) (X.ba il.1 il.2) (X.bv il.1 il.2) z‖ /
            ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ z‖
          = ‖blockE (2 ^ il.1) (X.ba il.1 il.2) (X.bv il.1 il.2) z‖ *
            ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ z‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ (K b * Q ^ (-(b / 4)) * (2 : ℝ) ^ il.1) * (A * Q ^ (b / 4)) :=
            mul_le_mul hblkb (hzi.trans (mul_le_mul_of_nonneg_left hq hA.le)) (by positivity)
              (by positivity)
        _ = A * Q ^ (b / 4) * (K b * Q ^ (-(b / 4)) * (2 : ℝ) ^ il.1) := by ring
    refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨s, hs, rfl⟩)
    beta_reduce
    rw [norm_div]
    exact (div_eq_mul_inv _ _).symm
  rw [norm_div]
  have hSi0 : 0 ≤ ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ := by positivity
  calc ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s‖ /
        ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖
      = ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s‖ *
        ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex) +
        ∑ p ∈ incl gp.D gp.η0 (i0 Q) (tDy j),
          ‖blockE (2 ^ p.1) (X.ba p.1 p.2) (X.bv p.1 p.2) s‖) *
          ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ :=
        mul_le_mul_of_nonneg_right hE hSi0
    _ = (1 + K b * Q ^ (-(b / 4)) * Q ^ (4 / 5 * (1 - s.re)) + Q ^ (-(b / 4)) * Bex) *
          ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ +
        (∑ p ∈ incl gp.D gp.η0 (i0 Q) (tDy j),
          ‖blockE (2 ^ p.1) (X.ba p.1 p.2) (X.bv p.1 p.2) s‖) *
          ‖(Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s‖⁻¹ := add_mul _ _ _
    _ ≤ _ := add_le_add hB1 hInc

end Selberg.RadialEuler.RatioAux
