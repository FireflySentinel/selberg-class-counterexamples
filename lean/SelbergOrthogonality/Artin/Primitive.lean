module

public import SelbergOrthogonality.Artin.Conductor
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.List.Prime

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

lemma intCast_O (n : ℕ) : ((n : ℤ) : O) = (n : O) := by simp

lemma tr_η : tr η = -1 := by simp [tr, cx_η, cy_η]

lemma nf_lam_pow (n : ℕ) : nf (lam ^ n) = 3 ^ n := by rw [nf_pow, nf_lam]

lemma lam_pow_mul_σ (n : ℕ) : lam ^ n * σ (lam ^ n) = ((3 ^ n : ℤ) : O) := by
  rw [mul_σ, nf_lam_pow]

lemma unit_ne_zero_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {y : ℤ} (hy : IsCoprime y q) :
    χ (y : ZMod q) ≠ 0 := by
  have hu : IsUnit (y : ZMod q) := (ZMod.coe_int_isUnit_iff_isCoprime y q).mpr hy.symm
  obtain ⟨u, hu⟩ := hu
  intro h
  have := χ.map_one
  rw [← u.mul_inv, map_mul, hu, h, zero_mul] at this
  exact zero_ne_one this

lemma cc_eq_of {q : ℕ} (χ : DirichletCharacter ℂ q) {t : O} {y : ℤ} (h9 : (9 : O) ∣ t)
    (hy : (q : ℤ) ∣ nf (1 + t) - y) : cc χ (1 + t) = χ (y : ZMod q) := by
  rw [cc, ψ_eq_of_sub_dvd (by rwa [add_sub_cancel_left]) , ψ_one, one_mul]
  congr 1
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (nf (1 + t)) y q).mpr (dvd_sub_comm.mp hy)

lemma nf_one_add' (t : O) : nf (1 + t) = 1 + tr t + nf t := by
  simpa [nf_one] using nf_one_add t 1

lemma stdAddChar_one_ne : (ZMod.stdAddChar (1 : ZMod 3) : ℂ) ≠ 1 := by
  intro h
  have := ZMod.injective_stdAddChar (N := 3) (h.trans (AddChar.map_zero_eq_one _).symm)
  exact absurd this (by decide)

lemma witness_lam_small {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q) (he : e3 q ≤ 2) :
    lam ^ 3 * (qc q : O) ∣ 3 * lam * (((qc q : ℤ) ^ 2 : ℤ) : O) ∧
      cc χ (1 + 3 * lam * (((qc q : ℤ) ^ 2 : ℤ) : O)) ≠ 0 ∧
      cc χ (1 + 3 * lam * (((qc q : ℤ) ^ 2 : ℤ) : O)) ≠ 1 := by
  set m : ℤ := (qc q : ℤ) ^ 2 with hm
  have hnf : nf (1 + 3 * lam * (m : O)) = 1 - 9 * m + 27 * m ^ 2 := by
    have : 1 + 3 * lam * (m : O) = ((1 - 3 * m : ℤ) : O) + ((3 * m : ℤ) : O) * η := by
      rw [lam]; push_cast; ring
    rw [this]; simp only [nf]
    rw [(coord_of _ _ rfl).1, (coord_of _ _ rfl).2]; ring
  have hχ1 : χ ((nf (1 + 3 * lam * (m : O)) : ℤ) : ZMod q) = 1 := by
    have h9 : ((3 ^ e3 q : ℕ) : ℤ) ∣ 9 := by
      push_cast; exact (pow_dvd_pow 3 he).trans (by norm_num)
    have hq9 : (q : ℤ) ∣ 9 * (qc q : ℤ) := by
      have hq' : (q : ℤ) = 3 ^ e3 q * qc q := by exact_mod_cast (q_eq q).symm
      rw [hq']; exact mul_dvd_mul (by exact_mod_cast h9) dvd_rfl
    have : (q : ℤ) ∣ nf (1 + 3 * lam * (m : O)) - 1 := by
      rw [hnf]
      exact hq9.trans ⟨(qc q : ℤ) * (3 * (qc q : ℤ) ^ 2 - 1), by rw [hm]; ring⟩
    rw [(ZMod.intCast_eq_intCast_iff_dvd_sub _ 1 q).mpr (dvd_sub_comm.mp this)]
    simp
  have hψ : ψ (1 + 3 * lam * (m : O)) = ZMod.stdAddChar (1 : ZMod 3) := by
    rw [ψ_one_add_three_lam_mul]
    congr 1
    have h3 := not_three_dvd_qc hq
    have : ((qc q : ℤ) : ZMod 3) ^ 2 = 1 := by
      have h0 : (qc q : ZMod 3) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
      have key : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
      rw [Int.cast_natCast]; exact key _ h0
    simpa [hm] using this
  refine ⟨⟨-(η ^ 2) * (qc q : O), ?_⟩, ?_, ?_⟩
  · rw [three_eq, hm]; push_cast; ring
  · rw [cc, hψ, hχ1, mul_one]
    intro h
    have := congrArg norm h
    rw [norm_zero] at this
    simp [ZMod.stdAddChar_apply] at this
  · rw [cc, hψ, hχ1, mul_one]; exact stdAddChar_one_ne

lemma lam_pow_two_mul (n : ℕ) : lam ^ (2 * n) = (((-3) ^ n : ℤ) : O) * η ^ n := by
  rw [pow_mul, lam_sq, mul_pow]; push_cast; ring

lemma η_pow_three_mul_add_one (n : ℕ) : η ^ (3 * n + 1) = η := by
  rw [pow_add, pow_mul, η_cube, one_pow, one_mul, pow_one]

lemma prim_y {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ q) :
    ∃ y j : ℤ, y - 1 = ((q / ℓ : ℕ) : ℤ) * j ∧ χ (y : ZMod q) ≠ 0 ∧ χ (y : ZMod q) ≠ 1 := by
  obtain ⟨y, ⟨j, hj⟩, hc, hne⟩ := prim_witness hχ hℓ hdvd
  exact ⟨y, j, hj, unit_ne_zero_of_coprime χ hc, hne⟩

lemma witness_lam_large {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (he : 3 ≤ e3 q) : ∃ t : O, lam ^ (aexp q - 1) * (qc q : O) ∣ t ∧ cc χ (1 + t) ≠ 0 ∧
      cc χ (1 + t) ≠ 1 := by
  obtain ⟨n, hn⟩ : ∃ n, e3 q = n + 1 := ⟨e3 q - 1, by omega⟩
  have ha : aexp q = 2 * n + 1 := by unfold aexp; rw [ite_eq_right (by omega)]; omega
  have h3q : 3 ∣ q := by
    rw [← q_eq q, hn, pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left 3 _) _
  have hq3 : q / 3 = 3 ^ n * qc q := by
    conv_lhs => rw [← q_eq q]
    rw [hn, pow_succ, mul_comm (3 ^ n) 3, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨y, j, hj, h0, h1⟩ := prim_y hχ Nat.prime_three h3q
  rw [hq3] at hj
  set z : O := ((-((-1) ^ n * j) : ℤ) : O) * η ^ (2 * n + 1) with hz
  set t : O := lam ^ (2 * n) * (qc q : O) * z with ht
  have htr : tr t = y - 1 := by
    have : t = (((qc q : ℤ) * ((-3) ^ n * (-((-1) ^ n * j))) : ℤ) : O) * η ^ (3 * n + 1) := by
      rw [ht, hz, lam_pow_two_mul]; push_cast; ring
    rw [this, η_pow_three_mul_add_one, tr_intCast_mul, tr_η, hj]; push_cast
    have h : ((-3 : ℤ)) ^ n * (-1) ^ n = 3 ^ n := by rw [← mul_pow]; norm_num
    linear_combination ((qc q : ℤ) * j) * h
  have hnf : (q : ℤ) ∣ nf t := by
    have hq' : (q : ℤ) = 3 ^ (n + 1) * qc q := by rw [← hn]; exact_mod_cast (q_eq q).symm
    rw [ht, nf_mul, nf_mul, nf_lam_pow, show ((qc q : ℕ) : O) = (((qc q : ℕ) : ℤ) : O) by simp,
      nf_intCast, hq']
    exact ⟨3 ^ (n - 1) * qc q * nf z, by
      rw [show 2 * n = (n + 1) + (n - 1) by omega, pow_add]; ring⟩
  have h9 : (9 : O) ∣ t := by
    have : (9 : O) ∣ lam ^ (2 * n) := by
      refine ⟨η ^ 2 * lam ^ (2 * n - 4), ?_⟩
      rw [show 2 * n = 4 + (2 * n - 4) by omega, pow_add, lam_pow_four]
      simp only [show 4 + (2 * n - 4) - 4 = 2 * n - 4 by omega]; ring
    rw [ht, mul_assoc]; exact dvd_mul_of_dvd_left this _
  have hc : cc χ (1 + t) = χ (y : ZMod q) := cc_eq_of χ h9 (by
    rw [nf_one_add', htr]; simpa using hnf)
  refine ⟨t, ?_, by rw [hc]; exact h0, by rw [hc]; exact h1⟩
  rw [ha, show 2 * n + 1 - 1 = 2 * n by omega, ht]
  exact dvd_mul_right _ _

lemma witness_tr {q p k m : ℕ} (hqd : q = 3 ^ e3 q * m * p ^ k) (hk : 2 ≤ k) {y j : ℤ}
    (hj : y - 1 = ((q / p : ℕ) : ℤ) * j) (hqp : q / p = 3 ^ e3 q * m * p ^ (k - 1)) {W : O}
    (hW : IsCoprime (tr (lam ^ aexp q * W)) (p : ℤ)) :
    ∃ c : ℤ, (q : ℤ) ∣ nf (1 + (((m * p ^ (k - 1) : ℕ) * c : ℤ) : O) * (lam ^ aexp q * W)) - y := by
  obtain ⟨u, v, huv⟩ := hW
  refine ⟨u * 3 ^ e3 q * j, ?_⟩
  rw [nf_one_add', tr_intCast_mul, nf_mul, nf_intCast, nf_mul, nf_lam_pow]
  have hy : y = 1 + 3 ^ e3 q * m * p ^ (k - 1) * j := by rw [hqp] at hj; push_cast at hj; linarith
  have hqz : (q : ℤ) = 3 ^ e3 q * m * p ^ k := by exact_mod_cast hqd
  have he := e3_le_aexp q
  rw [hy, hqz]
  refine ⟨-(j * v) + m * p ^ (k - 2) * (u * j) ^ 2 * 3 ^ (aexp q - e3 q) * 3 ^ (2 * e3 q) *
    nf W, ?_⟩
  have h1 : (p : ℤ) ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
  have h2 : (3 : ℤ) ^ aexp q = 3 ^ e3 q * 3 ^ (aexp q - e3 q) := by rw [← pow_add]; congr 1; omega
  have h3 : ((p : ℤ) ^ (k - 1)) ^ 2 = p ^ k * p ^ (k - 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  push_cast
  rw [h2]
  linear_combination (3 ^ e3 q * m * p ^ (k - 1) * j) * huv +
    (m ^ 2 * (u * 3 ^ e3 q * j) ^ 2 * 3 ^ e3 q * 3 ^ (aexp q - e3 q) * nf W) * h3 +
    (3 ^ e3 q * m * j * v) * h1

lemma nf_dvd_nf {a b : O} (h : a ∣ b) : nf a ∣ nf b := by
  obtain ⟨c, rfl⟩ := h; rw [nf_mul]; exact dvd_mul_right _ _

lemma p_dvd_of_pi_dvd {π : O} {p : ℕ} (hp : p.Prime) (hπ : nf π = p) {n : ℤ}
    (h : π ∣ (n : O)) : (p : ℤ) ∣ n := by
  have := nf_dvd_nf h
  rw [hπ, nf_intCast] at this
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow this

lemma nf_surj_mod {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (y : ℤ) : ∃ x : O, (p : ℤ) ∣ nf x - y := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨(y : O), ?_⟩
    rw [nf_intCast, show y ^ 2 - y = y * (y - 1) by ring]
    exact even_iff_two_dvd.mp (Int.even_mul_pred_self y)
  have := Fact.mk hp
  have h30 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.X ^ 2 - Polynomial.C (y : ZMod p)) (g := Polynomial.C 3 * Polynomial.X ^ 2)
    (Polynomial.degree_X_pow_sub_C (by norm_num) _) (Polynomial.degree_C_mul_X_pow 2 h30)
    (by rw [ZMod.card]; exact Nat.odd_iff.mp hodd)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul] at hab
  set A : ℤ := (a.val : ℤ)
  set B : ℤ := (b.val : ℤ)
  refine ⟨((A + B : ℤ) : O) + ((2 * B : ℤ) : O) * η, ?_⟩
  have hnf : nf (((A + B : ℤ) : O) + ((2 * B : ℤ) : O) * η) = A ^ 2 + 3 * B ^ 2 := by
    simp only [nf]; rw [(coord_of _ _ rfl).1, (coord_of _ _ rfl).2]; ring
  rw [hnf, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [A, B, Int.cast_natCast, ZMod.natCast_zmod_val]
  linear_combination hab

lemma nf_one_add_sub_dvd (q M : ℕ) (z : O) :
    (3 ^ e3 q * M : ℤ) ∣ nf (1 + lam ^ aexp q * (M : O) * z) - 1 := by
  rw [nf_one_add', show lam ^ aexp q * (M : O) * z = ((M : ℤ) : O) * (lam ^ aexp q * z) by
    push_cast; ring, tr_intCast_mul, nf_mul, nf_intCast, nf_mul, nf_lam_pow]
  have h := three_pow_dvd_tr q z
  have he := e3_le_aexp q
  obtain ⟨r, hr⟩ := h
  exact ⟨r + 3 ^ (aexp q - e3 q) * M * nf z, by
    rw [hr, show aexp q = e3 q + (aexp q - e3 q) by omega, pow_add]
    simp only [Nat.add_sub_cancel_left]; ring⟩

lemma isCoprime_three_pow {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (n : ℕ) :
    IsCoprime ((3 : ℤ) ^ n) (p : ℤ) := by
  refine IsCoprime.pow_left ?_
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact_mod_cast (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm h3)

lemma lam_dvd_nine_dvd (q : ℕ) (x : O) : (9 : O) ∣ lam ^ aexp q * x :=
  dvd_mul_of_dvd_left (nine_dvd_lam_pow q) _

lemma not_pi_dvd_lam {π : O} {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hπ : nf π = p) : ¬ π ∣ lam := by
  intro h
  have := nf_dvd_nf h
  rw [hπ, nf_lam] at this
  exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast this))

structure PData (q p : ℕ) where
  k : ℕ
  m : ℕ
  hk : 1 ≤ k
  hqc : qc q = p ^ k * m
  hpm : Nat.Coprime p m
  hp3 : p ≠ 3

lemma pdata {q p : ℕ} (hq : q ≠ 0) (hp : p.Prime) (hpq : p ∣ qc q) : Nonempty (PData q p) := by
  have hqc := (qc_pos hq).ne'
  refine ⟨⟨(qc q).factorization p, qc q / p ^ (qc q).factorization p, ?_,
    (Nat.ordProj_mul_ordCompl_eq_self _ _).symm, Nat.coprime_ordCompl hp hqc, ?_⟩⟩
  · exact (hp.dvd_iff_one_le_factorization hqc).mp hpq
  · rintro rfl; exact not_three_dvd_qc hq hpq

lemma PData.q_eq {q p : ℕ} (D : PData q p) : q = 3 ^ e3 q * D.m * p ^ D.k := by
  conv_lhs => rw [← Selberg.Artin.q_eq q, D.hqc]
  ring

lemma PData.q_div {q p : ℕ} (hp : p.Prime) (D : PData q p) :
    q / p = 3 ^ e3 q * D.m * p ^ (D.k - 1) := by
  conv_lhs => rw [D.q_eq, show D.k = D.k - 1 + 1 by have := D.hk; omega, pow_succ, ← mul_assoc]
  exact Nat.mul_div_cancel _ hp.pos

lemma PData.coprime {q p : ℕ} (hp : p.Prime) (D : PData q p) :
    IsCoprime ((3 ^ e3 q * D.m : ℕ) : ℤ) (p : ℤ) := by
  rw [Nat.isCoprime_iff_coprime]
  exact Nat.Coprime.mul_left (((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm D.hp3)).pow_left _)
    D.hpm.symm

lemma combine {q p : ℕ} (hp : p.Prime) (D : PData q p) (hk : D.k = 1) {X y j : ℤ}
    (hj : y - 1 = ((q / p : ℕ) : ℤ) * j) (h1 : (3 ^ e3 q * D.m : ℤ) ∣ X - 1)
    (h2 : (p : ℤ) ∣ X - y) : (q : ℤ) ∣ X - y := by
  have hqp := D.q_div hp
  rw [hk, Nat.sub_self, pow_zero, mul_one] at hqp
  rw [hqp] at hj
  have h3 : (3 ^ e3 q * D.m : ℤ) ∣ X - y := by
    have : X - y = (X - 1) - (y - 1) := by ring
    rw [this, hj]; push_cast
    exact dvd_sub h1 (dvd_mul_right _ _)
  have := (D.coprime hp).mul_dvd (by push_cast; exact h3) h2
  rw [D.q_eq, hk, pow_one]; push_cast at this ⊢; exact this

lemma natCast_O (n : ℕ) : (n : O) = ((n : ℤ) : O) := by simp

lemma PData.p_dvd_q {q p : ℕ} (D : PData q p) : p ∣ q := by
  rw [D.q_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by have := D.hk; omega)) _

lemma PData.pow_k {q p : ℕ} (D : PData q p) : (p : O) ^ D.k = p * p ^ (D.k - 1) := by
  rw [← pow_succ']; congr 1; have := D.hk; omega

lemma witness_inert {q p : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hp : p.Prime) (hpq : p ∣ qc q) :
    ∃ t : O, fc q ∣ (p : O) * t ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1 := by
  obtain ⟨D⟩ := pdata (NeZero.ne q) hp hpq
  obtain ⟨y, j, hj, h0, h1⟩ := prim_y hχ hp D.p_dvd_q
  rcases Nat.lt_or_ge D.k 2 with hk | hk
  · have hk1 : D.k = 1 := by have := D.hk; omega
    obtain ⟨x0, hx0⟩ := nf_surj_mod hp D.hp3 y
    have hcop : IsCoprime (lam ^ aexp q * (D.m : O)) (p : O) := by
      rw [natCast_O p, isCoprime_iff_nf, nf_mul, nf_lam_pow, natCast_O, nf_intCast]
      exact (isCoprime_three_pow hp D.hp3 _).mul_left
        ((Nat.isCoprime_iff_coprime.mpr D.hpm.symm).pow_left)
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨t, ht⟩ : ∃ t : O, t = lam ^ aexp q * (D.m : O) * (u * (x0 - 1)) := ⟨_, rfl⟩
    have ht1 : 1 + t = x0 + (p : O) * (-(v * (x0 - 1))) := by
      rw [ht]; linear_combination (x0 - 1) * huv
    have hA := nf_one_add_sub_dvd q D.m (u * (x0 - 1))
    rw [← ht] at hA
    have hB : (p : ℤ) ∣ nf (1 + t) - y := by
      rw [ht1, nf_add]
      have : x0 * σ ((p : O) * (-(v * (x0 - 1)))) = ((p : ℤ) : O) * (x0 * σ (-(v * (x0 - 1)))) := by
        rw [map_mul, σ_natCast]; push_cast; ring
      rw [this, tr_intCast_mul, nf_mul, natCast_O p, nf_intCast]
      obtain ⟨r, hr⟩ := hx0
      exact ⟨r + tr (x0 * σ (-(v * (x0 - 1)))) + p * nf (-(v * (x0 - 1))), by linear_combination hr⟩
    have hq := combine hp D hk1 hj hA hB
    have hc : cc χ (1 + t) = χ (y : ZMod q) :=
      cc_eq_of χ (by rw [ht, mul_assoc]; exact lam_dvd_nine_dvd q _) hq
    refine ⟨t, ⟨u * (x0 - 1), ?_⟩, by rw [hc]; exact h0, by rw [hc]; exact h1⟩
    rw [ht, fc, D.hqc, hk1, pow_one]; push_cast; ring
  · have hW : IsCoprime (tr (lam ^ aexp q * (σ (lam ^ aexp q) * η))) (p : ℤ) := by
      rw [← mul_assoc, lam_pow_mul_σ, tr_intCast_mul, tr_η]
      exact (isCoprime_three_pow hp D.hp3 _).mul_left isCoprime_one_left.neg_left
    obtain ⟨c, hc⟩ := witness_tr D.q_eq hk hj (D.q_div hp) hW
    have hcc := cc_eq_of χ (dvd_mul_of_dvd_right (lam_dvd_nine_dvd q _) _) hc
    refine ⟨_, ⟨c * (σ (lam ^ aexp q) * η), ?_⟩, by rw [hcc]; exact h0, by rw [hcc]; exact h1⟩
    rw [fc, D.hqc]; push_cast; rw [D.pow_k]; ring

lemma not_pi_dvd_natCast {π : O} {p : ℕ} (hp : p.Prime) (hπ : nf π = p) {m : ℕ}
    (hm : Nat.Coprime p m) : ¬ π ∣ (m : O) := by
  intro h
  rw [natCast_O] at h
  have := p_dvd_of_pi_dvd hp hπ h
  have h2 : p ∣ m := by exact_mod_cast this
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hm h2)

lemma pi_dvd_σ_mul {π x : O} : π ∣ σ (x * σ π) := ⟨σ x, by rw [map_mul, σ_σ, mul_comm]⟩

lemma witness_split {q p : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hp : p.Prime) (hpq : p ∣ qc q) {π : O} (hπ : nf π = p) :
    ∃ t : O, fc q ∣ π * t ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1 := by
  obtain ⟨D⟩ := pdata (NeZero.ne q) hp hpq
  obtain ⟨y, j, hj, h0, h1⟩ := prim_y hχ hp D.p_dvd_q
  have hπp := prime_of_nf_prime hp hπ
  have hσ : ¬ π ∣ σ π := fun h => not_associated_σ hp D.hp3 hπ
    (Irreducible.associated_of_dvd hπp.irreducible
      (prime_of_nf_prime hp (by rw [nf_σ, hπ])).irreducible h)
  have hlam : ¬ π ∣ lam ^ aexp q := fun h => not_pi_dvd_lam hp D.hp3 hπ (hπp.dvd_of_dvd_pow h)
  have hpO := natCast_eq_mul_σ hπ
  rcases Nat.lt_or_ge D.k 2 with hk | hk
  · have hk1 : D.k = 1 := by have := D.hk; omega
    have hcop : IsCoprime (lam ^ aexp q * (D.m : O) * σ π) π := by
      refine ((Irreducible.coprime_iff_not_dvd hπp.irreducible).mpr ?_).symm
      intro h
      rcases hπp.dvd_or_dvd h with h | h
      · rcases hπp.dvd_or_dvd h with h | h
        · exact hlam h
        · exact not_pi_dvd_natCast hp hπ D.hpm h
      · exact hσ h
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨t, ht⟩ : ∃ t : O, t = lam ^ aexp q * (D.m : O) * (σ π * (u * ((y : O) - 1))) := ⟨_, rfl⟩
    have ht1 : 1 + t = (y : O) - π * (v * ((y : O) - 1)) := by
      rw [ht]; linear_combination ((y : O) - 1) * huv
    have hA := nf_one_add_sub_dvd q D.m (σ π * (u * ((y : O) - 1)))
    rw [← ht] at hA
    have hB : (p : ℤ) ∣ nf (1 + t) - y := by
      have h1 : π ∣ (1 + t) - y := ⟨-(v * ((y : O) - 1)), by rw [ht1]; ring⟩
      have h2 : π ∣ σ (1 + t) - 1 := by
        rw [map_add, map_one, add_sub_cancel_left, ht,
          show lam ^ aexp q * (D.m : O) * (σ π * (u * ((y : O) - 1))) =
            (lam ^ aexp q * (D.m : O) * (u * ((y : O) - 1))) * σ π by ring]
        exact pi_dvd_σ_mul
      apply p_dvd_of_pi_dvd hp hπ
      push_cast
      rw [← mul_σ, show (1 + t) * σ (1 + t) - (y : O) = (1 + t) * (σ (1 + t) - 1) + ((1 + t) - y) by
        ring]
      exact dvd_add (dvd_mul_of_dvd_right h2 _) h1
    have hq := combine hp D hk1 hj hA hB
    have hc : cc χ (1 + t) = χ (y : ZMod q) :=
      cc_eq_of χ (by rw [ht, mul_assoc]; exact lam_dvd_nine_dvd q _) hq
    refine ⟨t, ⟨u * ((y : O) - 1), ?_⟩, by rw [hc]; exact h0, by rw [hc]; exact h1⟩
    rw [ht, fc, D.hqc, hk1, pow_one]; push_cast; rw [hpO]; ring
  · have hW : IsCoprime (tr (lam ^ aexp q * σ π)) (p : ℤ) := by
      refine ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr
        ?_).symm
      intro h
      have h' : (p : O) ∣ ((tr (lam ^ aexp q * σ π) : ℤ) : O) := by
        rw [natCast_O]; exact map_dvd (Int.castRingHom O) h
      rw [← add_σ, hpO] at h'
      have h1 : π ∣ lam ^ aexp q * σ π + σ (lam ^ aexp q * σ π) := dvd_of_mul_right_dvd h'
      have h2 : π ∣ lam ^ aexp q * σ π := by
        have := dvd_sub h1 (pi_dvd_σ_mul (x := lam ^ aexp q))
        rwa [add_sub_cancel_right] at this
      rcases hπp.dvd_or_dvd h2 with h | h
      · exact hlam h
      · exact hσ h
    obtain ⟨c, hc⟩ := witness_tr D.q_eq hk hj (D.q_div hp) hW
    have hcc := cc_eq_of χ (dvd_mul_of_dvd_right (lam_dvd_nine_dvd q _) _) hc
    refine ⟨_, ⟨c, ?_⟩, by rw [hcc]; exact h0, by rw [hcc]; exact h1⟩
    rw [fc, D.hqc]; push_cast; rw [D.pow_k, hpO]; ring

lemma natCast_ne_zero_O {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  intro h
  have := congrArg nf h
  rw [natCast_O, nf_intCast, show (0 : O) = ((0 : ℤ) : O) by simp, nf_intCast] at this
  exact hn (by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.mp this)

lemma fc_ne_zero {q : ℕ} (hq : q ≠ 0) : fc q ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ lam_prime.ne_zero) (natCast_ne_zero_O (qc_pos hq).ne')

lemma prime_dvd_natCast {ϖ : O} (hϖ : Prime ϖ) {n : ℕ} (hn : n ≠ 0) (h : ϖ ∣ (n : O)) :
    ∃ p, p.Prime ∧ p ∣ n ∧ ϖ ∣ (p : O) := by
  rw [← Nat.prod_primeFactorsList hn, Nat.cast_list_prod, hϖ.dvd_prod_iff] at h
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩

lemma mod_three_of_prime {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : p % 3 ≠ 0 := by
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  omega

lemma witness_lam {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∃ t : O, fc q ∣ lam * t ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1 := by
  rcases le_or_gt (e3 q) 2 with he | he
  · obtain ⟨hd, h0, h1⟩ := witness_lam_small (NeZero.ne q) χ he
    refine ⟨_, ?_, h0, h1⟩
    have ha : aexp q = 4 := by unfold aexp; rw [ite_eq_left he]
    rw [fc, ha, show lam ^ 4 * (qc q : O) = lam * (lam ^ 3 * (qc q : O)) by ring]
    exact mul_dvd_mul_left _ hd
  · obtain ⟨t, hd, h0, h1⟩ := witness_lam_large hχ (by omega)
    refine ⟨t, ?_, h0, h1⟩
    have h4 := four_le_aexp q
    rw [fc, show lam ^ aexp q * (qc q : O) = lam * (lam ^ (aexp q - 1) * (qc q : O)) by
      rw [← mul_assoc, ← pow_succ']; congr 2; omega]
    exact mul_dvd_mul_left _ hd

lemma witness_of_associated {q : ℕ} {χ : DirichletCharacter ℂ q} {ϖ ϖ' : O} (h : Associated ϖ ϖ')
    (hw : ∃ t : O, fc q ∣ ϖ' * t ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1) :
    ∃ t : O, fc q ∣ ϖ * t ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1 := by
  obtain ⟨t, ht, h0, h1⟩ := hw
  exact ⟨t, ht.trans (mul_dvd_mul_right h.symm.dvd t), h0, h1⟩

theorem prim_char {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ϖ : O}
    (hϖ : Prime ϖ) (h : ϖ ∣ fc q) :
    ∃ t : O, fc q ∣ ϖ * t ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1 := by
  rcases hϖ.dvd_or_dvd h with h | h
  · exact witness_of_associated (Irreducible.associated_of_dvd hϖ.irreducible
      lam_prime.irreducible (hϖ.dvd_of_dvd_pow h)) (witness_lam hχ)
  · obtain ⟨p, hp, hpq, hd⟩ := prime_dvd_natCast hϖ (qc_pos (NeZero.ne q)).ne' h
    have h3 : p ≠ 3 := by rintro rfl; exact not_three_dvd_qc (NeZero.ne q) hpq
    rcases mod_three_of_prime hp h3 with h1 | h2
    · obtain ⟨π, hπ⟩ := split_exists hp h1
      rw [natCast_eq_mul_σ hπ] at hd
      rcases hϖ.dvd_or_dvd hd with hd | hd
      · exact witness_of_associated (Irreducible.associated_of_dvd hϖ.irreducible
          (prime_of_nf_prime hp hπ).irreducible hd) (witness_split hχ hp hpq hπ)
      · exact witness_of_associated (Irreducible.associated_of_dvd hϖ.irreducible
          (prime_of_nf_prime hp (by rw [nf_σ, hπ])).irreducible hd)
          (witness_split hχ hp hpq (by rw [nf_σ, hπ]))
    · exact witness_of_associated (Irreducible.associated_of_dvd hϖ.irreducible
        (inert_prime hp h2).irreducible hd) (witness_inert hχ hp hpq)

theorem prim_beta {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {β : O}
    (hβ : ¬ IsCoprime β (fc q)) :
    ∃ t : O, fc q ∣ t * β ∧ cc χ (1 + t) ≠ 0 ∧ cc χ (1 + t) ≠ 1 := by
  by_contra H
  apply hβ
  refine isCoprime_of_prime_dvd (fun h => fc_ne_zero (NeZero.ne q) h.2) (fun z hz hzβ hzf => ?_)
  obtain ⟨t, ht, h0, h1⟩ := prim_char hχ hz hzf
  exact H ⟨t, ht.trans (by rw [mul_comm z t]; exact mul_dvd_mul_left t hzβ), h0, h1⟩

end Selberg.Artin
