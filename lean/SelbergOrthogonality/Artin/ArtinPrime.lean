module

public import SelbergOrthogonality.TrivialTwist
public import SelbergDefinitions.Artin.ArtinPrime
public import SelbergOrthogonality.Artin.PrimeSum
public import SelbergOrthogonality.Artin.Product
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate LSeries.notation

namespace Selberg.Artin

def c3 (x : ZMod 3) : ℤ := if x = 1 then 1 else if x = 2 then -1 else 0

lemma c3_mul : ∀ a b : ZMod 3, c3 (a * b) = c3 a * c3 b := by decide

lemma c3_zero : c3 0 = 0 := by decide

lemma c3_one : c3 1 = 1 := by decide

lemma c3_two : c3 2 = -1 := by decide

lemma c3_nonunit (a : ZMod 3) (ha : ¬ IsUnit a) : c3 a = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [isUnit_iff_ne_zero, not_not] at ha
  rw [ha, c3_zero]

def chi3 : DirichletCharacter ℂ 3 where
  toFun x := (c3 x : ℂ)
  map_one' := by simp [c3_one]
  map_mul' a b := by simp only [c3_mul, Int.cast_mul]
  map_nonunit' a ha := by simp [c3_nonunit a ha]

lemma chi3_apply (x : ZMod 3) : chi3 x = (c3 x : ℂ) := rfl

lemma chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 : IsUnit (2 : ZMod 3) := by
    refine ⟨⟨2, 2, ?_, ?_⟩, rfl⟩ <;> decide
  have := congrArg (fun χ : DirichletCharacter ℂ 3 => χ 2) h
  simp only [chi3_apply, c3_two, MulChar.one_apply h2] at this
  norm_num at this

lemma c3_natCast (p : ℕ) : c3 (p : ZMod 3) =
    if p % 3 = 1 then 1 else if p % 3 = 2 then -1 else 0 := by
  rw [← ZMod.natCast_mod p 3]
  have h : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (p % 3) <;> decide

def bt (p : ℕ) : ℝ := (artinSatake p).sum.re

lemma cube_re {z : ℂ} (hz : z ^ 3 = 1) : (2 * z.re) ^ 2 = 2 + 2 * z.re := by
  have hn : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp h1
  have hab : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hn, Complex.normSq_apply] at this
    nlinarith [this]
  have hre : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  rw [hz, Complex.one_re] at hre
  have h4 : (4 * z.re ^ 2 - 2 * z.re - 2) * (2 * z.re + 1) = 0 := by
    have : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
    rw [this] at hre
    nlinarith [hre]
  rcases mul_eq_zero.mp h4 with h | h
  · nlinarith [h]
  · have : z.re = -1 / 2 := by linarith
    rw [this]; norm_num

lemma bt_sq {p : ℕ} (hp : p.Prime) :
    bt p ^ 2 = 1 + (c3 (p : ZMod 3) : ℝ) + bt p - if p = 3 then 1 else 0 := by
  rw [c3_natCast]
  unfold bt artinSatake
  by_cases h1 : p % 3 = 1
  · have hz := ψ_cube (not_lam_dvd_piOf hp h1)
    have hp3 : p ≠ 3 := by rintro rfl; norm_num at h1
    simp only [h1, ite_true, hp3, ite_false, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, Complex.add_re, Complex.conj_re]
    have := cube_re hz
    push_cast
    linarith
  · by_cases h2 : p % 3 = 2
    · have hp3 : p ≠ 3 := by rintro rfl; norm_num at h2
      simp only [h2, ite_false, ite_true, hp3, Multiset.insert_eq_cons]
      norm_num
    · have h0 : p % 3 = 0 := by omega
      have hp3 : p = 3 := by
        have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3).symm
      simp only [hp3, ite_true]
      norm_num

lemma abs_bt_le (p : ℕ) : |bt p| ≤ 2 := by
  unfold bt artinSatake
  split_ifs
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [Complex.norm_conj]
    have : ‖ψ (piOf p)‖ ≤ 1 := by
      unfold ψ; split_ifs
      · simp
      · exact (AddChar.norm_apply _ _).le
    linarith
  · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    norm_num
  · simp

lemma abs_c3_le (p : ℕ) : |(c3 (p : ZMod 3) : ℝ)| ≤ 1 := by
  rw [c3_natCast]
  split_ifs <;> norm_num

lemma one_char_apply' (x : ZMod PrimChar.one.q) : PrimChar.one.χ x = 1 := by
  have : Subsingleton (ZMod PrimChar.one.q) := show Subsingleton (ZMod 1) from inferInstance
  exact MulChar.one_apply (isUnit_of_subsingleton x)

lemma artinSatake_card (p : ℕ) : Multiset.card (artinSatake p) ≤ 2 := by
  unfold artinSatake; split_ifs <;> simp

lemma artinSatake_norm (p : ℕ) : ∀ a ∈ artinSatake p, ‖a‖ ≤ 1 := by
  intro a ha
  unfold artinSatake at ha
  split_ifs at ha
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    have : ‖ψ (piOf p)‖ ≤ 1 := by
      unfold ψ; split_ifs
      · simp
      · exact (AddChar.norm_apply _ _).le
    rcases ha with rfl | rfl
    · exact this
    · rwa [Complex.norm_conj]
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  · simp at ha

lemma artinL_hasProd {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes =>
      ((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod) (LSeries artinL σ) := by
  have h := (Automorphic.hasProd_twist (D := 2) (fun p _ => artinSatake_card p)
    (fun p _ => artinSatake_norm p) PrimChar.one (s := (σ : ℂ)) (by simpa using hσ)).2
  rw [twist_trivial] at h
  have hfun : (fun p : Nat.Primes => Complex.exp (Automorphic.psumL (artinSatake p)
      (PrimChar.one.χ p * (p : ℂ) ^ (-(σ : ℂ))))) = fun p : Nat.Primes =>
      ((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod := by
    funext p
    have hw : ‖PrimChar.one.χ p * (p : ℂ) ^ (-(σ : ℂ))‖ < 1 :=
      Automorphic.norm_mul_lt (DirichletCharacter.norm_le_one _ _)
        (Automorphic.norm_prime_cpow_lt p.2 (by simp; linarith))
    rw [Automorphic.exp_psumL (artinSatake_norm p) hw, one_char_apply', one_mul]
  rw [hfun] at h
  exact h

lemma chi3_hasProd {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes =>
      (({chi3 p} : Multiset ℂ).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod)
      (LSeries (fun n => chi3 n) σ) := by
  have h := DirichletCharacter.LSeries_eulerProduct_hasProd chi3 (s := (σ : ℂ)) (by simpa using hσ)
  simpa using h

lemma chi3_tendsto : Tendsto (fun σ : ℝ => LSeries (fun n => chi3 n) σ) (𝓝[>] 1)
    (𝓝 (DirichletCharacter.LFunction chi3 1)) := by
  have hc : Continuous (DirichletCharacter.LFunction chi3) :=
    (DirichletCharacter.differentiable_LFunction chi3_ne_one).continuous
  have h1 : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction chi3 σ) (𝓝[>] 1)
      (𝓝 (DirichletCharacter.LFunction chi3 1)) := by
    have := (hc.comp Complex.continuous_ofReal).tendsto 1
    simp only [Function.comp_def, Complex.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact DirichletCharacter.LFunction_eq_LSeries chi3 (by simpa using hσ)

theorem chi3_sum : ∃ C, ∀ᶠ x : ℝ in atTop,
    |∑ p ∈ Selberg.primesTo x, (c3 (p : ZMod 3) : ℝ) / p| ≤ C := by
  have hL := prime_sum_bound_of_prod (S := fun p => ({chi3 p} : Multiset ℂ)) (D := 1)
    (fun p _ => by simp) (fun p _ a ha => by
      rw [Multiset.mem_singleton] at ha; rw [ha]; exact DirichletCharacter.norm_le_one _ _)
    (DirichletCharacter.LFunction_apply_one_ne_zero chi3_ne_one) chi3_tendsto
    (fun σ hσ => chi3_hasProd hσ)
  have e : ∀ k : ℕ, ({chi3 k} : Multiset ℂ).sum.re = (c3 (k : ZMod 3) : ℝ) := by
    intro k; simp [chi3_apply]
  simp only [e] at hL
  exact abel_primes abs_c3_le hL

theorem bt_sum (hH : ∃ L₁ : ℂ, L₁ ≠ 0 ∧
      Tendsto (fun σ : ℝ => LSeries artinL σ) (𝓝[>] 1) (𝓝 L₁)) :
    ∃ C, ∀ᶠ x : ℝ in atTop, |∑ p ∈ Selberg.primesTo x, bt p / p| ≤ C := by
  obtain ⟨L₁, hL₁, hT⟩ := hH
  have hL := prime_sum_bound_of_prod (S := artinSatake) (D := 2) (fun p _ => artinSatake_card p)
    (fun p _ => artinSatake_norm p) hL₁ hT (fun σ hσ => artinL_hasProd hσ)
  exact abel_primes abs_bt_le hL

theorem artprime (hH : ∃ L₁ : ℂ, L₁ ≠ 0 ∧
      Tendsto (fun σ : ℝ => LSeries artinL σ) (𝓝[>] 1) (𝓝 L₁)) :
    ∃ C, ∀ᶠ x : ℝ in atTop,
      |∑ p ∈ Selberg.primesTo x, bt p ^ 2 / p - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C1, h1⟩ := mertens_two
  obtain ⟨C2, h2⟩ := chi3_sum
  obtain ⟨C3, h3⟩ := bt_sum hH
  refine ⟨C1 + C2 + C3 + 1, ?_⟩
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hsplit : ∑ p ∈ Selberg.primesTo x, bt p ^ 2 / p =
      ∑ p ∈ Selberg.primesTo x, (1 : ℝ) / p + ∑ p ∈ Selberg.primesTo x, (c3 (p : ZMod 3) : ℝ) / p +
        ∑ p ∈ Selberg.primesTo x, bt p / p -
        ∑ p ∈ Selberg.primesTo x, (if p = 3 then (1 : ℝ) else 0) / p := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (mem_filter.mp hp).2
    rw [bt_sq hpp]
    ring
  have h3' : |∑ p ∈ Selberg.primesTo x, (if p = 3 then (1 : ℝ) else 0) / p| ≤ 1 := by
    have e : ∑ p ∈ Selberg.primesTo x, (if p = 3 then (1 : ℝ) else 0) / p =
        if 3 ∈ Selberg.primesTo x then 1 / 3 else 0 := by
      simp_rw [ite_div, zero_div]
      rw [sum_ite_eq']
      norm_num
    rw [e]
    split_ifs <;> norm_num
  rw [hsplit]
  have := abs_le.mp hx1
  have := abs_le.mp hx2
  have := abs_le.mp hx3
  have := abs_le.mp h3'
  rw [abs_le]
  constructor <;> linarith

end Selberg.Artin
