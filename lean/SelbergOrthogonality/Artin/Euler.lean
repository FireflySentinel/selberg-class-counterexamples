module

public import SelbergDefinitions.Artin.Euler
public import SelbergOrthogonality.Artin.Coeff
public import SelbergOrthogonality.Boundary.EulerFactor

@[expose] public section

noncomputable section

open NumberField PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin

def lfac (S : Multiset ℂ) : PowerSeries ℂ := ((S.map fun a => 1 - C a * X).prod)⁻¹

lemma nf_piOf {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : nf (piOf p) = p := by
  rw [piOf, ite_eq_left ⟨hp, h1⟩]; exact Classical.epsilon_spec (split_exists hp h1)

def bA : Coeff := ⟨fun n => if n = 0 then 0 else bcoef n, by simp⟩

lemma geom_mul (a : ℂ) : (1 - C a * X) * mk (fun n => a ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk,
      coeff_one]
    simp [pow_succ, mul_comm]

lemma localFactor_pair (a b : ℂ) :
    lfac {a, b} = mk (fun n => a ^ n) * mk (fun n => b ^ n) := by
  rw [lfac]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · calc (mk (fun n => a ^ n) * mk (fun n => b ^ n)) * ((1 - C a * X) * (1 - C b * X))
        = ((1 - C a * X) * mk (fun n => a ^ n)) * ((1 - C b * X) * mk (fun n => b ^ n)) := by ring
      _ = 1 := by rw [geom_mul, geom_mul, one_mul]
  · simp

lemma coeff_localFactor_pair (a b : ℂ) (k : ℕ) :
    coeff k (lfac {a, b}) = ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  rw [localFactor_pair, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

lemma localFactor_zero : lfac 0 = 1 := by simp [lfac]

lemma constantCoeff_localFactor (S : Multiset ℂ) : constantCoeff (lfac S) = 1 := by
  rw [lfac, PowerSeries.constantCoeff_inv]
  have : constantCoeff (S.map fun a => 1 - C a * X).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    simp
  rw [this, inv_one]

lemma sum_neg_one_pow (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (1 : ℂ) ^ i * (-1) ^ (k - i) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_pow, one_mul]
    have : ∑ i ∈ Finset.range (k + 1), (1 : ℂ) ^ i * (-1) ^ (k + 1 - i) =
        -∑ i ∈ Finset.range (k + 1), (1 : ℂ) ^ i * (-1) ^ (k - i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show k + 1 - i = k - i + 1 by omega, pow_succ]; ring
    rw [this, ih]
    rcases Nat.even_or_odd k with he | ho
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp [he, this]
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho
      simp [Nat.not_even_iff_odd.mpr ho, this]

lemma bcoef_one : bcoef 1 = 1 := by
  have : idealsOfNorm 1 = {⊤} := by
    ext I; simp [mem_idealsOfNorm, Ideal.absNorm_eq_one_iff]
  rw [bcoef, this, Finset.sum_singleton, ψI_top]

lemma bA_isMultiplicative : bA.IsMultiplicative := by
  refine ⟨by simp [bA, bcoef_one], fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [bA]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [bA]
  simp only [bA, ArithmeticFunction.coe_mk, mul_ne_zero hm hn, hm, hn, ite_false]
  exact bcoef_mul hmn

theorem bA_eq : bA = eulerCoeff fun p => lfac (artinSatake p) := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ bA_isMultiplicative _
    (Boundary.eulerCoeff_isMultiplicative _)).mpr fun p k hp => ?_
  rw [Boundary.eulerCoeff_prime_pow _ hp (constantCoeff_localFactor _),
    show bA (p ^ k) = bcoef (p ^ k) by simp [bA, hp.ne_zero]]
  by_cases h3 : p = 3
  · subst h3
    rw [artinSatake, ite_eq_right (by norm_num), ite_eq_right (by norm_num), localFactor_zero, coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [bcoef_one]
    · rw [bcoef_three_pow hk, ite_eq_right (by omega)]
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    omega
  rcases hmod with h1 | h2
  · rw [artinSatake, ite_eq_left h1, coeff_localFactor_pair, bcoef_split hp h3 (nf_piOf hp h1), ψ_σ]
  · rw [artinSatake, ite_eq_right (by omega), ite_eq_left h2, coeff_localFactor_pair, sum_neg_one_pow,
      bcoef_inert hp h2]

end Selberg.Artin
