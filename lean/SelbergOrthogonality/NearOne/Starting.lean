module

public import SelbergDefinitions.NearOne.Starting
public import SelbergOrthogonality.NearOne.Dseries
public import SelbergOrthogonality.NearOne.Additional
public import SelbergOrthogonality.DivisorBound
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Convolution

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

def zetaC : Coeff := eulerCoeff fun _ => (1 - C 1 * X)⁻¹

def zC (z : ℂ) : Coeff := eulerCoeff fun p => (1 - C (cz z p) * X)⁻¹

theorem cc_inv_linear (c : ℂ) : constantCoeff (1 - C c * X)⁻¹ = 1 := by
  rw [PowerSeries.constantCoeff_inv, constantCoeff_linear, inv_one]

theorem cc_prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℂ}
    (h : ∀ i ∈ s, constantCoeff (f i) = 1) : constantCoeff (∏ i ∈ s, f i) = 1 := by
  rw [map_prod]
  exact prod_eq_one h

theorem cc_Aloc (d ℓ e : ℕ) (α : ℕ → Fin d → ℂ) (p : ℕ) : constantCoeff (Aloc d ℓ e α p) = 1 := by
  unfold Aloc
  split_ifs
  · rw [map_pow, cc_inv_linear, one_pow]
  · exact cc_prod _ fun i _ => cc_inv_linear _

theorem cc_Zloc (Z : Finset ℂ) (p : ℕ) : constantCoeff (Zloc Z p) = 1 :=
  cc_prod _ fun _ _ => cc_inv_linear _

theorem cc_Dloc (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) (p : ℕ) :
    constantCoeff (Dloc d ℓ e k Z α p) = 1 := by
  rw [Dloc, map_mul, map_mul, cc_Aloc, cc_Zloc, map_pow, constantCoeff_linear]
  simp

theorem cc_inv {f : PowerSeries ℂ} (h : constantCoeff f = 1) : constantCoeff f⁻¹ = 1 := by
  rw [PowerSeries.constantCoeff_inv, h, inv_one]

theorem maj_pow {f : PowerSeries ℂ} (hf : Maj f 0) (n : ℕ) : Maj (f ^ n) n := by
  have := Maj.prod (range n) (f := fun _ => f) fun _ _ => hf
  simpa [prod_const, card_range] using this

theorem norm_cz_le {z : ℂ} (hz : 0 ≤ z.re) {p : ℕ} (hp : p.Prime) : ‖cz z p‖ ≤ 1 := by
  unfold cz
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)

theorem maj_Aloc {d ℓ e : ℕ} {α : ℕ → Fin d → ℂ} (hα : ∀ p i, ‖α p i‖ ≤ 1) (p : ℕ) :
    Maj (Aloc d ℓ e α p) (d + e) := by
  unfold Aloc
  split_ifs
  · exact (maj_pow (maj_inv_linear (c := 1) (by simp)) e).mono (by omega)
  · have := Maj.prod (univ : Finset (Fin d)) (f := fun i => (1 - C (α p i) * X)⁻¹)
      fun i _ => maj_inv_linear (hα p i)
    rw [card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)

theorem maj_Ainv {d ℓ e : ℕ} {α : ℕ → Fin d → ℂ} (hα : ∀ p i, ‖α p i‖ ≤ 1) (p : ℕ) :
    Maj (Aloc d ℓ e α p)⁻¹ (d + e) := by
  unfold Aloc
  split_ifs
  · rw [inv_pow', inv_inv' (by rw [constantCoeff_linear]; exact one_ne_zero)]
    exact (maj_pow (maj_linear (c := 1) (by simp)) e).mono (by omega)
  · rw [inv_prod, prod_congr rfl fun i _ => inv_inv' (by rw [constantCoeff_linear]; exact one_ne_zero)]
    have := Maj.prod (univ : Finset (Fin d)) (f := fun i => (1 - C (α p i) * X))
      fun i _ => maj_linear (hα p i)
    rw [card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)

theorem maj_Zloc {Z : Finset ℂ} (hZ : ∀ z ∈ Z, 0 ≤ z.re) {p : ℕ} (hp : p.Prime) :
    Maj (Zloc Z p) Z.card :=
  Maj.prod Z fun z hz => maj_inv_linear (norm_cz_le (hZ z hz) hp)

theorem maj_Zinv {Z : Finset ℂ} (hZ : ∀ z ∈ Z, 0 ≤ z.re) {p : ℕ} (hp : p.Prime) :
    Maj (Zloc Z p)⁻¹ Z.card := by
  rw [Zloc, inv_prod, prod_congr rfl fun z _ =>
    inv_inv' (by rw [constantCoeff_linear]; exact one_ne_zero)]
  exact Maj.prod Z fun z hz => maj_linear (norm_cz_le (hZ z hz) hp)

def degD (d e k N : ℕ) : ℕ := d + e + k + N + 2

theorem maj_Dloc {d ℓ e k N : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ} (hα : ∀ p i, ‖α p i‖ ≤ 1)
    (hZ : ∀ z ∈ Z, 0 ≤ z.re) (hN : Z.card ≤ N) {p : ℕ} (hp : p.Prime) :
    Maj (Dloc d ℓ e k Z α p) (degD d e k N) := by
  have h := ((maj_Aloc (ℓ := ℓ) (e := e) hα p).mul (maj_pow (maj_linear (c := 1) (by simp)) k)).mul
    ((maj_Zloc hZ hp).mono hN)
  exact h.mono (by unfold degD; omega)

theorem maj_Dinv {d ℓ e k N : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ} (hα : ∀ p i, ‖α p i‖ ≤ 1)
    (hZ : ∀ z ∈ Z, 0 ≤ z.re) (hN : Z.card ≤ N) {p : ℕ} (hp : p.Prime) :
    Maj (Dloc d ℓ e k Z α p)⁻¹ (degD d e k N) := by
  rw [Dloc, PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev, inv_pow']
  have h := ((maj_Zinv hZ hp).mono hN).mul
    ((maj_pow (maj_inv_linear (c := 1) (by simp)) k).mul (maj_Ainv (ℓ := ℓ) (e := e) hα p))
  exact h.mono (by unfold degD; omega)

theorem coeff_one_mul {f g : PowerSeries ℂ} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    coeff 1 (f * g) = coeff 1 f + coeff 1 g := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply, hf, hg, add_comm]

theorem coeff_one_prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℂ}
    (h : ∀ i ∈ s, constantCoeff (f i) = 1) : coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, coeff 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, coeff_one_mul (h i (mem_insert_self i s))
      (cc_prod _ fun j hj => h j (mem_insert_of_mem hj)), ih fun j hj => h j (mem_insert_of_mem hj)]

theorem coeff_one_inv_linear (c : ℂ) : coeff 1 (1 - C c * X)⁻¹ = c := by
  rw [inv_linear, geom, coeff_mk, pow_one]

theorem coeff_one_linear (c : ℂ) : coeff 1 (1 - C c * X) = -c := by
  rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
  simp

theorem coeff_one_pow {f : PowerSeries ℂ} (hf : constantCoeff f = 1) (n : ℕ) :
    coeff 1 (f ^ n) = n * coeff 1 f := by
  have := coeff_one_prod (range n) (f := fun _ => f) fun _ _ => hf
  simpa [prod_const, card_range] using this

theorem coeff_one_Dloc {d ℓ e k : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ} {p : ℕ} (hpℓ : p ≠ ℓ)
    (htr : ∑ i, α p i = k - ∑ z ∈ Z, cz z p) : coeff 1 (Dloc d ℓ e k Z α p) = 0 := by
  have h1 : constantCoeff ((1 : PowerSeries ℂ) - C 1 * X) = 1 := constantCoeff_linear 1
  rw [Dloc, coeff_one_mul (by rw [map_mul, cc_Aloc, map_pow, h1, one_pow, one_mul]) (cc_Zloc Z p),
    coeff_one_mul (cc_Aloc d ℓ e α p) (by rw [map_pow, h1, one_pow]), coeff_one_pow h1,
    coeff_one_linear, Aloc, ite_eq_right hpℓ, coeff_one_prod _ fun i _ => cc_inv_linear _, Zloc,
    coeff_one_prod _ fun z _ => cc_inv_linear _]
  simp only [coeff_one_inv_linear]
  rw [htr]
  ring

theorem coeff_one_inv {f : PowerSeries ℂ} (hf : constantCoeff f = 1) :
    coeff 1 f⁻¹ = -coeff 1 f := by
  have h := coeff_one_mul hf (cc_inv hf)
  rw [PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero), coeff_one] at h
  simp at h
  linear_combination -h

theorem eulerCoeff_one' : eulerCoeff (fun _ => (1 : PowerSeries ℂ)) = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn, ArithmeticFunction.one_apply]
  by_cases h1 : n = 1
  · subst h1
    simp
  · rw [ite_eq_right h1]
    obtain ⟨p, hp⟩ : (n.factorization).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h
      exact h1 (Nat.eq_of_factorization_eq hn one_ne_zero (by simp [h]))
    rw [Finsupp.prod]
    refine prod_eq_zero hp ?_
    rw [coeff_one, ite_eq_right (Finsupp.mem_support_iff.1 hp)]

theorem eulerCoeff_prod' {ι : Type*} (s : Finset ι) {P : ι → ℕ → PowerSeries ℂ}
    (h : ∀ i ∈ s, ∀ p : ℕ, p.Prime → constantCoeff (P i p) = 1) :
    eulerCoeff (fun p => ∏ i ∈ s, P i p) = ∏ i ∈ s, eulerCoeff (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eulerCoeff_one'
  | insert i s hi ih =>
    simp_rw [prod_insert hi]
    rw [← ih fun j hj => h j (mem_insert_of_mem hj),
      eulerCoeff_mul' (h i (mem_insert_self i s))
        fun p hp => cc_prod _ fun j hj => h j (mem_insert_of_mem hj) p hp]

theorem eulerCoeff_pow' {P : ℕ → PowerSeries ℂ} (h : ∀ p : ℕ, p.Prime → constantCoeff (P p) = 1)
    (n : ℕ) : eulerCoeff (fun p => P p ^ n) = eulerCoeff P ^ n := by
  have := eulerCoeff_prod' (range n) (P := fun _ => P) fun _ _ => h
  simpa [prod_const, card_range] using this

theorem prod_zC (Z : Finset ℂ) : ∏ z ∈ Z, zC z = eulerCoeff (Zloc Z) := by
  unfold Zloc zC
  exact (eulerCoeff_prod' Z fun z _ p _ => cc_inv_linear _).symm

theorem identity_A (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) :
    zetaC ^ k * Dcoef d ℓ e k Z α = Acoef d ℓ e α * ∏ z ∈ Z, zC z := by
  have h0 : ∀ p : ℕ, p.Prime → constantCoeff ((1 : PowerSeries ℂ) - C 1 * X)⁻¹ = 1 :=
    fun _ _ => cc_inv_linear 1
  rw [prod_zC, zetaC, ← eulerCoeff_pow' h0, Dcoef, eulerCoeff_mul' (fun p _ => by
      rw [map_pow, cc_inv_linear, one_pow]) fun p _ => cc_Dloc d ℓ e k Z α p, Acoef,
    eulerCoeff_mul' (fun p _ => cc_Aloc d ℓ e α p) fun p _ => cc_Zloc Z p]
  congr 1
  funext p
  have hu : (1 - C 1 * X : PowerSeries ℂ)⁻¹ ^ k * (1 - C 1 * X) ^ k = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_linear]; exact one_ne_zero),
      one_pow]
  rw [Dloc]
  linear_combination (Aloc d ℓ e α p * Zloc Z p) * hu

theorem identity_B (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) :
    zetaC ^ k * Bcoef d ℓ e α = (∏ z ∈ Z, zC z) * Dinv d ℓ e k Z α := by
  have h0 : ∀ p : ℕ, p.Prime → constantCoeff ((1 : PowerSeries ℂ) - C 1 * X)⁻¹ = 1 :=
    fun _ _ => cc_inv_linear 1
  rw [prod_zC, zetaC, ← eulerCoeff_pow' h0, Bcoef, eulerCoeff_mul' (fun p _ => by
      rw [map_pow, cc_inv_linear, one_pow]) fun p _ => cc_inv (cc_Aloc d ℓ e α p), Dinv,
    eulerCoeff_mul' (fun p _ => cc_Zloc Z p) fun p _ => cc_inv (cc_Dloc d ℓ e k Z α p)]
  congr 1
  funext p
  have hZ : Zloc Z p * (Zloc Z p)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_Zloc]; exact one_ne_zero)
  rw [Dloc, PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev, inv_pow']
  linear_combination -((1 - C 1 * X : PowerSeries ℂ)⁻¹ ^ k * (Aloc d ℓ e α p)⁻¹) * hZ

end Selberg.NearOne
