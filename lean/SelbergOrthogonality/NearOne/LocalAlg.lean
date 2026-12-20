module

public import SelbergOrthogonality.Boundary.EulerFactor
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

def Maj (f : PowerSeries ℂ) (a : ℕ) : Prop := ∀ j : ℕ, ‖coeff j f‖ ≤ ((j : ℝ) + 1) ^ a

theorem Maj.mono {f : PowerSeries ℂ} {a b : ℕ} (h : Maj f a) (hab : a ≤ b) : Maj f b := fun j =>
  (h j).trans (pow_le_pow_right₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) hab)

theorem maj_one : Maj 1 0 := fun j => by
  rw [coeff_one]
  split_ifs <;> simp

theorem Maj.mul {f g : PowerSeries ℂ} {a b : ℕ} (hf : Maj f a) (hg : Maj g b) :
    Maj (f * g) (a + b + 1) := by
  intro j
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x ∈ antidiagonal j, ‖coeff x.1 f * coeff x.2 g‖ ≤ ((j : ℝ) + 1) ^ (a + b) := by
    intro x hx
    rw [mem_antidiagonal] at hx
    rw [norm_mul, pow_add]
    have h1 : (x.1 : ℝ) + 1 ≤ j + 1 := by
      have : (x.1 : ℝ) ≤ j := by exact_mod_cast (show x.1 ≤ j by omega)
      linarith
    have h2 : (x.2 : ℝ) + 1 ≤ j + 1 := by
      have : (x.2 : ℝ) ≤ j := by exact_mod_cast (show x.2 ≤ j by omega)
      linarith
    exact mul_le_mul ((hf _).trans (pow_le_pow_left₀ (by positivity) h1 _))
      ((hg _).trans (pow_le_pow_left₀ (by positivity) h2 _)) (norm_nonneg _) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
  push_cast
  rw [mul_comm]

theorem Maj.prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℂ} (hf : ∀ i ∈ s, Maj (f i) 0) :
    Maj (∏ i ∈ s, f i) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using maj_one
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    have := (hf i (mem_insert_self i s)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))
    simpa [add_comm] using this

theorem maj_linear {c : ℂ} (hc : ‖c‖ ≤ 1) : Maj (1 - C c * X) 0 := by
  intro j
  rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
  rcases j with _ | _ | j <;> simp [hc]

def geom (c : ℂ) : PowerSeries ℂ := mk fun j => c ^ j

theorem geom_mul (c : ℂ) : geom c * (1 - C c * X) = 1 := by
  ext j
  rw [mul_sub, mul_one, map_sub, coeff_one]
  rcases j with _ | j
  · simp [geom]
  · rw [show geom c * (C c * X) = C c * (geom c * X) by ring, coeff_C_mul, coeff_succ_mul_X]
    simp [geom, pow_succ, mul_comm]

theorem inv_linear (c : ℂ) : (1 - C c * X)⁻¹ = geom c :=
  ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2 (geom_mul c)).symm

theorem maj_inv_linear {c : ℂ} (hc : ‖c‖ ≤ 1) : Maj (1 - C c * X)⁻¹ 0 := by
  intro j
  rw [inv_linear, geom, coeff_mk, norm_pow, pow_zero]
  exact pow_le_one₀ (norm_nonneg _) hc

theorem inv_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, PowerSeries.mul_inv_rev, ih, mul_comm]

theorem inv_pow' (f : PowerSeries ℂ) (n : ℕ) : (f ^ n)⁻¹ = f⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, PowerSeries.mul_inv_rev, ih, pow_succ, mul_comm]

theorem inv_inv' {f : PowerSeries ℂ} (h : constantCoeff f ≠ 0) : f⁻¹⁻¹ = f :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero h)).2
    (PowerSeries.mul_inv_cancel f h)

theorem constantCoeff_linear (c : ℂ) : constantCoeff (1 - C c * X) = 1 := by simp

theorem sum_divisorsAntidiagonal_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ x ∈ (p ^ k).divisorsAntidiagonal, f x.1 x.2 =
      ∑ x ∈ antidiagonal k, f (p ^ x.1) (p ^ x.2) := by
  have hinj : Function.Injective (fun i : ℕ => p ^ i) := Nat.pow_right_injective hp.two_le
  let ι : ℕ ↪ ℕ := ⟨fun i => p ^ i, hinj⟩
  have hset : (p ^ k).divisorsAntidiagonal = (antidiagonal k).map (.prodMap ι ι) := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map,
      Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, -⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro b hab)
      refine ⟨i, k - i, Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl, ?_⟩
      have h1 : p ^ i * p ^ (k - i) = p ^ k := by rw [← pow_add]; congr 1; omega
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) (h1.trans hab.symm))
    · rintro ⟨i, j, hij, rfl, rfl⟩
      refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
      change p ^ i * p ^ j = p ^ k
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  rw [hset, Finset.sum_map]
  rfl

theorem eulerCoeff_mul' {P P' : ℕ → PowerSeries ℂ}
    (h1 : ∀ p : ℕ, p.Prime → constantCoeff (P p) = 1)
    (h1' : ∀ p : ℕ, p.Prime → constantCoeff (P' p) = 1) :
    eulerCoeff P * eulerCoeff P' = eulerCoeff (fun p => P p * P' p) := by
  have hm := (Boundary.eulerCoeff_isMultiplicative P).mul (Boundary.eulerCoeff_isMultiplicative P')
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hm _
    (Boundary.eulerCoeff_isMultiplicative _)).mpr ?_
  intro p k hp
  have h1'' : constantCoeff (P p * P' p) = 1 := by
    rw [map_mul, h1 p hp, h1' p hp, one_mul]
  rw [Boundary.eulerCoeff_prime_pow _ hp h1'' k, coeff_mul, ArithmeticFunction.mul_apply,
    sum_divisorsAntidiagonal_prime_pow hp k (fun a b => eulerCoeff P a * eulerCoeff P' b)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Boundary.eulerCoeff_prime_pow _ hp (h1 p hp), Boundary.eulerCoeff_prime_pow _ hp (h1' p hp)]

theorem eulerCoeff_norm_le_of_maj {P : ℕ → PowerSeries ℂ} {a : ℕ} (hP : ∀ p : ℕ, p.Prime → Maj (P p) a)
    (n : ℕ) : ‖eulerCoeff P n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ a := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero P hn, Finsupp.prod, norm_prod, Nat.card_divisors hn]
  push_cast
  rw [← prod_pow]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [Nat.support_factorization] at hp
  exact hP p (Nat.prime_of_mem_primeFactors hp) _

end Selberg.NearOne
