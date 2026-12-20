module

public import SelbergOrthogonality.Automorphic.JPSS.Unram
public import SelbergOrthogonality.Automorphic.RS.EulerWhit
public import SelbergOrthogonality.Automorphic.Defs
public import SelbergOrthogonality.Automorphic.JPSS.Proj
public import SelbergOrthogonality.Automorphic.JPSS.Split

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.RS Selberg.Automorphic

variable {m n : ℕ}

def detSum (a : (Fin m → ℕ) → ℂ) (N : ℕ) : ℂ := ∑ t ∈ Nat.finMulAntidiag m N, a t

theorem detSum_zero (a : (Fin m → ℕ) → ℂ) : detSum a 0 = 0 := by
  simp [detSum, Nat.finMulAntidiag_zero_right]

theorem detSum_one (a : (Fin m → ℕ) → ℂ) : detSum a 1 = a 1 := by
  rw [detSum, Nat.finMulAntidiag_one, sum_singleton]
  rfl

theorem gcd_mul_gcd_of_dvd {t N₁ N₂ : ℕ} (h : N₁.Coprime N₂) (ht : t ∣ N₁ * N₂) :
    t.gcd N₁ * t.gcd N₂ = t := by
  rw [← Nat.Coprime.gcd_mul t h, Nat.gcd_eq_left ht]

theorem prod_gcd_eq {N₁ N₂ : ℕ} (h : N₁.Coprime N₂) {t : Fin m → ℕ}
    (ht : t ∈ Nat.finMulAntidiag m (N₁ * N₂)) :
    ∏ i, (t i).gcd N₁ = N₁ ∧ ∏ i, (t i).gcd N₂ = N₂ := by
  have hdvd : ∀ i, t i ∣ N₁ * N₂ := fun i => Nat.dvd_of_mem_finMulAntidiag ht i
  have hP : (∏ i, (t i).gcd N₁) * ∏ i, (t i).gcd N₂ = N₁ * N₂ := by
    rw [← prod_mul_distrib]
    simp_rw [gcd_mul_gcd_of_dvd h (hdvd _)]
    exact (Nat.mem_finMulAntidiag.mp ht).1
  have c1 : (∏ i, (t i).gcd N₁).Coprime N₂ :=
    Nat.Coprime.prod_left fun i _ => h.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  have c2 : (∏ i, (t i).gcd N₂).Coprime N₁ :=
    Nat.Coprime.prod_left fun i _ => h.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  constructor
  · refine Nat.dvd_antisymm ?_ ?_
    · exact c1.dvd_of_dvd_mul_right (hP ▸ dvd_mul_right _ _)
    · exact c2.symm.dvd_of_dvd_mul_right (hP ▸ dvd_mul_right _ _)
  · refine Nat.dvd_antisymm ?_ ?_
    · exact c2.dvd_of_dvd_mul_left (hP ▸ dvd_mul_left _ _)
    · exact c1.symm.dvd_of_dvd_mul_left (hP ▸ dvd_mul_left _ _)

theorem detSum_mul (a : (Fin m → ℕ) → ℂ)
    (ha : ∀ t₁ t₂ : Fin m → ℕ, ∏ i, t₁ i ≠ 0 → ∏ i, t₂ i ≠ 0 →
      (∏ i, t₁ i).Coprime (∏ i, t₂ i) → a (t₁ * t₂) = a t₁ * a t₂)
    {N₁ N₂ : ℕ} (h : N₁.Coprime N₂) : detSum a (N₁ * N₂) = detSum a N₁ * detSum a N₂ := by
  rcases eq_or_ne N₁ 0 with rfl | h1
  · simp [detSum_zero]
  rcases eq_or_ne N₂ 0 with rfl | h2
  · simp [detSum_zero]
  unfold detSum
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun q => q.1 * q.2) (fun t => (fun i => (t i).gcd N₁, fun i => (t i).gcd N₂))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t₁, t₂⟩ hq
    rw [mem_product] at hq
    rw [Nat.mem_finMulAntidiag]
    refine ⟨?_, mul_ne_zero h1 h2⟩
    simp only [Pi.mul_apply, prod_mul_distrib]
    rw [(Nat.mem_finMulAntidiag.mp hq.1).1, (Nat.mem_finMulAntidiag.mp hq.2).1]
  · intro t ht
    obtain ⟨e1, e2⟩ := prod_gcd_eq h ht
    rw [mem_product, Nat.mem_finMulAntidiag, Nat.mem_finMulAntidiag]
    exact ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩
  · rintro ⟨t₁, t₂⟩ hq
    rw [mem_product] at hq
    have d1 : ∀ i, t₁ i ∣ N₁ := fun i => Nat.dvd_of_mem_finMulAntidiag hq.1 i
    have d2 : ∀ i, t₂ i ∣ N₂ := fun i => Nat.dvd_of_mem_finMulAntidiag hq.2 i
    simp only
    ext i
    · simp only [Pi.mul_apply]
      rw [Nat.Coprime.gcd_mul_right_cancel _ (h.symm.coprime_dvd_left (d2 i)),
        Nat.gcd_eq_left (d1 i)]
    · simp only [Pi.mul_apply]
      rw [Nat.Coprime.gcd_mul_left_cancel _ (h.coprime_dvd_left (d1 i)), Nat.gcd_eq_left (d2 i)]
  · intro t ht
    funext i
    exact gcd_mul_gcd_of_dvd h (Nat.dvd_of_mem_finMulAntidiag ht i)
  · rintro ⟨t₁, t₂⟩ hq
    rw [mem_product] at hq
    have e1 := (Nat.mem_finMulAntidiag.mp hq.1).1
    have e2 := (Nat.mem_finMulAntidiag.mp hq.2).1
    refine (ha t₁ t₂ (e1 ▸ h1) (e2 ▸ h2) ?_).symm
    rw [e1, e2]
    exact h

theorem detSum_prime_pow (a : (Fin m → ℕ) → ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    detSum a (p ^ e) = ∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, a fun i => p ^ l i := by
  unfold detSum
  symm
  refine sum_nbij' (fun l i => p ^ l i) (fun t i => (t i).factorization p) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have hl : ∑ i, l i = e := (mem_piAntidiag.mp hl).1
    rw [Nat.mem_finMulAntidiag]
    refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
    rw [prod_pow_eq_pow_sum, hl]
  · intro t ht
    have hpow : ∀ i, t i = p ^ (t i).factorization p := fun i => by
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mem_finMulAntidiag ht i)
      rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
    rw [mem_piAntidiag]
    refine ⟨?_, fun i _ => mem_univ i⟩
    have h := (Nat.mem_finMulAntidiag.mp ht).1
    rw [prod_congr rfl fun i _ => hpow i, prod_pow_eq_pow_sum] at h
    exact Nat.pow_right_injective hp.two_le h
  · intro l _
    funext i
    simp only
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro t ht
    funext i
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mem_finMulAntidiag ht i)
    simp only
    rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
  · intro l _
    rfl

def detDir (a : (Fin m → ℕ) → ℂ) (s : ℂ) : ArithmeticFunction ℂ where
  toFun N := detSum a N * (N : ℂ) ^ (-s)
  map_zero' := by simp [detSum_zero]

theorem isMultiplicative_detDir (a : (Fin m → ℕ) → ℂ) (ha1 : a 1 = 1)
    (ha : ∀ t₁ t₂ : Fin m → ℕ, ∏ i, t₁ i ≠ 0 → ∏ i, t₂ i ≠ 0 →
      (∏ i, t₁ i).Coprime (∏ i, t₂ i) → a (t₁ * t₂) = a t₁ * a t₂)
    (s : ℂ) : (detDir a s).IsMultiplicative := by
  refine ⟨?_, fun {N₁ N₂} h => ?_⟩
  · simp [detDir, detSum_one, ha1]
  · simp only [detDir, ArithmeticFunction.coe_mk]
    rw [detSum_mul a ha h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem hasProd_detSum (a : (Fin m → ℕ) → ℂ) (ha1 : a 1 = 1)
    (ha : ∀ t₁ t₂ : Fin m → ℕ, ∏ i, t₁ i ≠ 0 → ∏ i, t₂ i ≠ 0 →
      (∏ i, t₁ i).Coprime (∏ i, t₂ i) → a (t₁ * t₂) = a t₁ * a t₂)
    {s : ℂ} (hsum : Summable fun N : ℕ => ‖detSum a N * (N : ℂ) ^ (-s)‖) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ,
        (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, a fun i => (p : ℕ) ^ l i) * ((p : ℂ) ^ (-s)) ^ e)
      (∑' N : ℕ, detSum a N * (N : ℂ) ^ (-s)) := by
  have h := (isMultiplicative_detDir a ha1 ha s).eulerProduct_hasProd hsum
  have hl : ∀ (p : Nat.Primes) (e : ℕ), detDir a s ((p : ℕ) ^ e) =
      (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, a fun i => (p : ℕ) ^ l i) * ((p : ℂ) ^ (-s)) ^ e :=
    fun p e => by
      simp only [detDir, ArithmeticFunction.coe_mk]
      rw [detSum_prime_pow a p.2 e, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
        Complex.cpow_nat_mul]
  simp only [hl] at h
  exact h

theorem hasSum_piAntidiag_of_partIdx {b : (Fin m → ℕ) → ℂ} (hb : ∀ l, ¬ Antitone l → b l = 0)
    {x L : ℂ} (h : HasSum (fun μ : Selberg.Automorphic.PartIdx m => b μ.2.1 * x ^ μ.1) L) :
    HasSum (fun e : ℕ => (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, b l) * x ^ e) L := by
  refine h.sigma fun e => ?_
  convert hasSum_fintype _ using 1
  rw [sum_mul, ← sum_filter_of_ne (p := Antitone) fun l _ hl => ?_]
  · exact (sum_coe_sort _ fun l => b l * x ^ e).symm
  · by_contra ha
    exact hl (by rw [hb l ha, zero_mul])

theorem antitone_of_padv (hmn : m ≤ n) {l : Fin m → ℕ} (h : Antitone (padv (n := n) l)) :
    Antitone l := fun i j hij => by
  have := h (show Fin.castLE hmn i ≤ Fin.castLE hmn j from hij)
  rwa [padv_castLE, padv_castLE] at this

theorem hasSum_unram_local (hmn : m ≤ n) (q : ℝ) (hq : 0 < q) (β : Fin n → ℂ) (γ : Fin m → ℂ)
    (W : (Fin n → ℕ) → ℂ) (W' : (Fin m → ℕ) → ℂ)
    (hW : ∀ l, Antitone l → W l = (q : ℂ) ^ (-cw l) * MvPolynomial.aeval β (schur l) * W 0)
    (hW' : ∀ l, Antitone l → W' l = (q : ℂ) ^ (-cw l) * MvPolynomial.aeval γ (schur l) * W' 0)
    (hW0 : ∀ l, ¬ Antitone l → W l = 0)
    (x : ℂ) (hβ : ∀ i, ‖β i‖ ^ 2 * ‖x‖ < 1) (hγ : ∀ j, ‖γ j‖ ^ 2 * ‖x‖ < 1) :
    HasSum (fun e : ℕ => (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e,
        W (padv (n := n) l) * conj (W' l) * (q : ℂ) ^ (cw (padv (n := n) l) + cw l)) * x ^ e)
      (W 0 * conj (W' 0) * (∏ q : Fin n × Fin m, (1 - β q.1 * conj (γ q.2) * x))⁻¹) := by
  refine hasSum_piAntidiag_of_partIdx (fun l hl => ?_)
    (unram_local_sum_pad hmn q hq β γ W W' hW hW' x hβ hγ)
  rw [hW0 _ fun h => hl (antitone_of_padv hmn h), zero_mul, zero_mul]

def eulerCoef (c : ℕ → (Fin m → ℕ) → ℂ) (t : Fin m → ℕ) : ℂ :=
  ∏ p ∈ (∏ i, t i).primeFactors, c p fun i => (t i).factorization p

theorem eulerCoef_one (c : ℕ → (Fin m → ℕ) → ℂ) : eulerCoef c 1 = 1 := by
  simp [eulerCoef]

theorem eulerCoef_mul (c : ℕ → (Fin m → ℕ) → ℂ) {t₁ t₂ : Fin m → ℕ} (h1 : ∏ i, t₁ i ≠ 0)
    (h2 : ∏ i, t₂ i ≠ 0) (h : (∏ i, t₁ i).Coprime (∏ i, t₂ i)) :
    eulerCoef c (t₁ * t₂) = eulerCoef c t₁ * eulerCoef c t₂ := by
  have n1 : ∀ i, t₁ i ≠ 0 := fun i => (prod_ne_zero_iff.mp h1) i (mem_univ i)
  have n2 : ∀ i, t₂ i ≠ 0 := fun i => (prod_ne_zero_iff.mp h2) i (mem_univ i)
  unfold eulerCoef
  simp only [Pi.mul_apply, prod_mul_distrib]
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    congr 1
    funext i
    have hp2 : ¬ p ∣ t₂ i := fun hd => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have d1 : p ∣ ∏ i, t₁ i := Nat.dvd_of_mem_primeFactors hp
      have d2 : p ∣ ∏ i, t₂ i := hd.trans (dvd_prod_of_mem _ (mem_univ i))
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd d1 d2))
    rw [Nat.factorization_mul (n1 i) (n2 i), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp2, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    congr 1
    funext i
    have hp1 : ¬ p ∣ t₁ i := fun hd => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have d2 : p ∣ ∏ i, t₂ i := Nat.dvd_of_mem_primeFactors hp
      have d1 : p ∣ ∏ i, t₁ i := hd.trans (dvd_prod_of_mem _ (mem_univ i))
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd d1 d2))
    rw [Nat.factorization_mul (n1 i) (n2 i), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp1, zero_add]

theorem eulerCoef_prime_pow (c : ℕ → (Fin m → ℕ) → ℂ) {p : ℕ} (hp : p.Prime)
    (hc : c p 0 = 1) (l : Fin m → ℕ) : eulerCoef c (fun i => p ^ l i) = c p l := by
  unfold eulerCoef
  rw [prod_pow_eq_pow_sum]
  by_cases he : ∑ i, l i = 0
  · have hl : l = 0 := funext fun i => by
      have := (sum_eq_zero_iff.mp he) i (mem_univ i)
      simpa using this
    subst hl
    simp [hc]
  · rw [Nat.primeFactors_prime_pow he hp, prod_singleton]
    congr 1
    funext i
    rw [hp.factorization_pow, Finsupp.single_eq_same]

theorem hasProd_eulerCoef (c : ℕ → (Fin m → ℕ) → ℂ) (hc : ∀ p, c p 0 = 1) {s : ℂ}
    (hsum : Summable fun N : ℕ => ‖detSum (eulerCoef c) N * (N : ℂ) ^ (-s)‖) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ,
        (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, c p l) * ((p : ℂ) ^ (-s)) ^ e)
      (∑' N : ℕ, detSum (eulerCoef c) N * (N : ℂ) ^ (-s)) := by
  have h := hasProd_detSum (eulerCoef c) (eulerCoef_one c)
    (fun t₁ t₂ h1 h2 h => eulerCoef_mul c h1 h2 h) hsum
  convert h using 4 with p e
  congr 1
  exact sum_congr rfl fun l _ => (eulerCoef_prime_pow c p.2 (hc p) l).symm

theorem hasProd_eulerCoef_from (c : ℕ → (Fin m → ℕ) → ℂ) (hc : ∀ p, c p 0 = 1) {N : ℕ}
    (hN : ∀ p, p < N → ∀ l, l ≠ 0 → c p l = 0) {s : ℂ}
    (hsum : Summable fun N : ℕ => ‖detSum (eulerCoef c) N * (N : ℂ) ^ (-s)‖) :
    HasProd (fun p : primesFrom N => ∑' e : ℕ,
        (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, c p l) * (((p : ℕ) : ℂ) ^ (-s)) ^ e)
      (∑' N : ℕ, detSum (eulerCoef c) N * (N : ℂ) ^ (-s)) := by
  have h := hasProd_eulerCoef c hc hsum
  let g : primesFrom N → Nat.Primes := fun p => ⟨p, p.2.1⟩
  have hg : Function.Injective g := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  rw [← hg.hasProd_iff] at h
  · exact h
  · rintro ⟨p, hp⟩ hpr
    have hpN : p < N := by
      by_contra hle
      exact hpr ⟨⟨p, hp, not_lt.mp hle⟩, rfl⟩
    have h0 : ∀ e, (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, c p l) *
        ((p : ℂ) ^ (-s)) ^ e = if e = 0 then 1 else 0 := fun e => by
      rcases eq_or_ne e 0 with rfl | he
      · have : piAntidiag (univ : Finset (Fin m)) 0 = {0} := by
          ext l
          simp [funext_iff]
        simp [this, hc]
      · rw [ite_eq_right he, sum_eq_zero fun l hl => hN p hpN l fun h0 => he ?_, zero_mul]
        have := (mem_piAntidiag.mp hl).1
        simpa [h0] using this.symm
    simp only [h0]
    exact tsum_ite_eq 0 1

def jcoef (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) (p : ℕ) (l : Fin m → ℕ) :
    ℂ :=
  open Classical in
  if N ≤ p then sph p (β p) (padv (n := m + k) l) * conj (sph p (γ p) l) *
    ((√(p : ℝ) : ℝ) : ℂ) ^ (cw (padv (n := m + k) l) + cw l) else if l = 0 then 1 else 0

theorem sph_zero (p : ℕ) (β : Fin n → ℂ) : sph p β 0 = 1 := by
  have h0 : cw (0 : Fin n → ℕ) = 0 := by simp [cw]
  have ha : Antitone (0 : Fin n → ℕ) := fun _ _ _ => le_rfl
  simp [sph, ha, h0, schur_zero]

theorem padv_zero' : padv (n := n) (0 : Fin m → ℕ) = 0 := funext fun i => by
  simp [padv]

theorem jcoef_zero (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) (p : ℕ) :
    jcoef k N β γ p 0 = 1 := by
  have h0 : cw (0 : Fin m → ℕ) = 0 := by simp [cw]
  have h1 : cw (0 : Fin (m + k) → ℕ) = 0 := by simp [cw]
  unfold jcoef
  by_cases hN : N ≤ p
  · simp [hN, padv_zero', sph_zero, h0, h1]
  · simp [hN]

theorem jcoef_of_lt (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) {p : ℕ} (hp : p < N)
    {l : Fin m → ℕ} (hl : l ≠ 0) : jcoef k N β γ p l = 0 := by
  simp [jcoef, not_le.mpr hp, hl]

theorem hasSum_jcoef (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) {p : ℕ}
    (hp : p.Prime) (hpN : N ≤ p) (x : ℂ) (hβ : ∀ i, ‖β p i‖ ^ 2 * ‖x‖ < 1)
    (hγ : ∀ j, ‖γ p j‖ ^ 2 * ‖x‖ < 1) :
    HasSum (fun e : ℕ => (∑ l ∈ piAntidiag (univ : Finset (Fin m)) e, jcoef k N β γ p l) * x ^ e)
      (∏ q : Fin (m + k) × Fin m, (1 - β p q.1 * conj (γ p q.2) * x))⁻¹ := by
  classical
  have hq : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have h := hasSum_unram_local (Nat.le_add_right m k) (√(p : ℝ)) hq (β p) (γ p) (sph p (β p))
    (sph p (γ p)) (fun l hl => by rw [sph_zero, mul_one]; simp [sph, hl])
    (fun l hl => by rw [sph_zero, mul_one]; simp [sph, hl])
    (fun l hl => by simp [sph, hl]) x hβ hγ
  rw [sph_zero, sph_zero, map_one, mul_one, one_mul] at h
  convert h using 3 with e
  refine sum_congr rfl fun l _ => ?_
  simp [jcoef, hpN]

theorem rankinFactor_eq {k : ℕ} (S T : ParameterSystem) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ)
    {p : ℕ} (hS : S p = univ.val.map (β p)) (hT : T p = univ.val.map (γ p)) (s : ℂ) :
    rankinFactor S T p s =
      (∏ q : Fin (m + k) × Fin m, (1 - β p q.1 * conj (γ p q.2) * (p : ℂ) ^ (-s)))⁻¹ := by
  rw [rankinFactor, hS, hT, Fintype.prod_prod_type, ← prod_inv_distrib]
  simp only [Multiset.map_map, Function.comp_def]
  rw [← Finset.prod_eq_multiset_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_eq_multiset_prod, ← prod_inv_distrib]

theorem hasProd_rankin (S T : ParameterSystem) (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ)
    (γ : ℕ → Fin m → ℂ) (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p)) {s : ℂ}
    (hβ : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1)
    (hγ : ∀ p ∈ primesFrom N, ∀ j, ‖γ p j‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1)
    (hsum : Summable fun M : ℕ => ‖detSum (eulerCoef (jcoef k N β γ)) M * (M : ℂ) ^ (-s)‖) :
    HasProd (fun p : primesFrom N => rankinFactor S T p s)
      (∑' M : ℕ, detSum (eulerCoef (jcoef k N β γ)) M * (M : ℂ) ^ (-s)) := by
  have h := hasProd_eulerCoef_from (jcoef k N β γ) (jcoef_zero k N β γ)
    (fun p hp l hl => jcoef_of_lt k N β γ hp hl) hsum
  convert h using 2 with p
  obtain ⟨p, hp⟩ := p
  rw [rankinFactor_eq S T β γ (hS p hp) (hT p hp)]
  exact ((hasSum_jcoef k N β γ hp.1 hp.2 _ (hβ p hp) (hγ p hp)).tsum_eq).symm

theorem fiber_eq {M : ℕ} (hM : M ≠ 0) :
    (fun u : Fin m → ℕ => ∏ i, u i) ⁻¹' {M} = ↑(Nat.finMulAntidiag m M) := by
  ext u
  simp [Nat.mem_finMulAntidiag, hM]

theorem tsum_fiber_eq (a : (Fin m → ℕ) → ℂ) {s : ℂ} (hs : s ≠ 0) (M : ℕ) :
    ∑' u : (fun u : Fin m → ℕ => ∏ i, u i) ⁻¹' {M}, a u * (((∏ i, u.1 i : ℕ) : ℂ) ^ (-s)) =
      detSum a M * (M : ℂ) ^ (-s) := by
  rcases eq_or_ne M 0 with rfl | hM
  · have h0 : ∀ u : (fun u : Fin m → ℕ => ∏ i, u i) ⁻¹' {0},
        a u * (((∏ i, u.1 i : ℕ) : ℂ) ^ (-s)) = 0 := fun u => by
      rw [show (∏ i, u.1 i) = 0 from u.2, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs),
        mul_zero]
    simp only [h0, tsum_zero, detSum_zero, zero_mul]
  · rw [fiber_eq hM, Finset.tsum_subtype' (Nat.finMulAntidiag m M)
      (fun u => a u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))), detSum, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [(Nat.mem_finMulAntidiag.mp hu).1]

theorem detSum_series_of_tuple (a : (Fin m → ℕ) → ℂ) {s : ℂ} (hs : s ≠ 0)
    (h : Summable fun u : Fin m → ℕ => ‖a u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))‖) :
    Summable (fun M : ℕ => ‖detSum a M * (M : ℂ) ^ (-s)‖) ∧
      HasSum (fun M : ℕ => detSum a M * (M : ℂ) ^ (-s))
        (∑' u : Fin m → ℕ, a u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))) := by
  have hF := h.of_norm.hasSum.tsum_fiberwise (fun u : Fin m → ℕ => ∏ i, u i)
  have hN := h.hasSum.tsum_fiberwise (fun u : Fin m → ℕ => ∏ i, u i)
  refine ⟨hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun M => ?_, ?_⟩
  · rw [← tsum_fiber_eq a hs M]
    exact norm_tsum_le_tsum_norm ((h.subtype _))
  · simpa only [tsum_fiber_eq a hs] using hF

theorem hasProd_rankin_tuple (S T : ParameterSystem) (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ)
    (γ : ℕ → Fin m → ℂ) (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p)) {s : ℂ} (hs : s ≠ 0)
    (hβ : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1)
    (hγ : ∀ p ∈ primesFrom N, ∀ j, ‖γ p j‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1)
    (hsum : Summable fun u : Fin m → ℕ =>
      ‖eulerCoef (jcoef k N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))‖) :
    HasProd (fun p : primesFrom N => rankinFactor S T p s)
      (∑' u : Fin m → ℕ, eulerCoef (jcoef k N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))) := by
  obtain ⟨h1, h2⟩ := detSum_series_of_tuple _ hs hsum
  rw [← h2.tsum_eq]
  exact hasProd_rankin S T k N β γ hS hT hβ hγ h1

section blkLoc

open Selberg.Automorphic.Reduce Selberg.Automorphic.Local

variable {k : ℕ}

theorem blkM_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (A : Matrix (Fin m) (Fin m) R) : (blkM R m k A).map f = blkM R' m k (A.map f) := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Matrix.map_apply, blkM_cc]
  · simp only [Matrix.map_apply, blkM_cn, map_zero]
  · simp only [Matrix.map_apply, blkM_nc, map_zero]
  · simp only [Matrix.map_apply, blkM_nn, Matrix.one_apply]
    split_ifs <;> simp

theorem blk_liftGL (v : Place) (a : GL (Fin m) (Loc v)) :
    blk FiniteAdeles m k (liftGL v a) = liftGL v (blk (Loc v) m k a) := by
  refine Units.ext (matrix_ext_loc fun w => ?_)
  rw [coe_blk]
  change (blkM FiniteAdeles m k (liftMat v (a : Matrix (Fin m) (Fin m) (Loc v)))).map (evalAt w) =
    loc w (liftMat v (blkM (Loc v) m k (a : Matrix (Fin m) (Fin m) (Loc v))))
  rw [blkM_map]
  change blkM (Loc w) m k (loc w (liftMat v _)) = _
  by_cases h : w = v
  · subst h
    rw [loc_liftMat_self, loc_liftMat_self]
  · rw [loc_liftMat_of_ne h, loc_liftMat_of_ne h, map_one]

theorem blk_ofP (v : Place) (g : GL (Fin m) ℚ_[pr v]) :
    blk (Loc v) m k (ofP v g) = ofP v (blk ℚ_[pr v] m k g) := by
  refine Units.ext ?_
  rw [coe_blk]
  change blkM (Loc v) m k ((g : Matrix (Fin m) (Fin m) ℚ_[pr v]).map (eL v).symm.toRingHom) =
    (blkM ℚ_[pr v] m k (g : Matrix (Fin m) (Fin m) ℚ_[pr v])).map (eL v).symm.toRingHom
  rw [blkM_map]

theorem blk_pD {p : ℕ} [Fact p.Prime] (lam : Fin m → ℤ) :
    blk ℚ_[p] m k (pD lam) = pD (padv (n := m + k) lam) := by
  refine Units.ext ?_
  rw [coe_blk]
  ext i j
  change blkM ℚ_[p] m k (Matrix.diagonal fun i => (p : ℚ_[p]) ^ lam i) i j =
    Matrix.diagonal (fun i => (p : ℚ_[p]) ^ padv (n := m + k) lam i) i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [blkM_cc, Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp [padv]
  · rw [blkM_cn, Matrix.diagonal_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [blkM_nc, Matrix.diagonal_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [blkM_nn, Matrix.one_apply, Matrix.diagonal_apply]
    simp [padv]

theorem localComponent_blk (v : Place) (h : GL (Fin m) FiniteAdeles) :
    localComponent v (blk FiniteAdeles m k h) = blkM (Loc v) m k (localComponent v h) := by
  rw [localComponent_eq_loc, localComponent_eq_loc, coe_blk]
  exact blkM_map (evalAt v) _

end blkLoc

section whitT

open Selberg.Automorphic.Reduce Selberg.Automorphic.Local Selberg.Automorphic.Cusp

variable {k : ℕ}

theorem padv_cast (l : Fin m → ℕ) :
    padv (n := n) (fun i => (l i : ℤ)) = fun i => ((padv (n := n) l i : ℕ) : ℤ) := funext fun i => by
  simp only [padv]
  split_ifs <;> simp

theorem whit_sep {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (β : ℕ → Fin n → ℂ) (T : Finset Place)
    (hE : ∀ v ∈ T, ExactAt φ (pr v) (β (pr v))) (lam : Place → Fin n → ℕ) (y : GL (Fin n) ℝ)
    (g g' : GL (Fin n) FiniteAdeles)
    (hg : ∀ v ∈ T, ∃ κ ∈ congr (p := pr v) n 0, toP v (locG v g) = pN (lam v) * κ)
    (hg' : ∀ v ∈ T, toP v (locG v g') ∈ congr (p := pr v) n 0)
    (hgg' : ∀ w ∉ T, localComponent w g = localComponent w g') :
    whit φ (y, g) = (∏ v ∈ T, sph (pr v) (β (pr v)) (lam v)) * whit φ (y, g') := by
  classical
  induction T using Finset.induction_on generalizing g g' with
  | empty =>
    have : g = g' := Units.ext (matrix_ext_loc fun w => by
      rw [← localComponent_eq_loc, ← localComponent_eq_loc, hgg' w (Finset.notMem_empty w)])
    rw [this, prod_empty, one_mul]
  | insert v T hvT ih =>
    have hvT' : v ∈ insert v T := mem_insert_self v T
    have hK := (hE v hvT' v (asIdeal_eq_span_pr v)).1
    obtain ⟨κ, hκ, hgv⟩ := hg v hvT'
    obtain ⟨x, hx, hxv, hxw⟩ := peel v g
    obtain ⟨x', hx', hxv', hxw'⟩ := peel v g'
    have hloc : locG v g = ofP v (pN (lam v)) * ofP v κ := by
      rw [← map_mul, ← hgv, ofP_toP]
    have h1 : whit φ (y, g) = sph (pr v) (β (pr v)) (lam v) * whit φ (y, x) := by
      rw [hx, hloc, map_mul, ← mul_assoc]
      rw [whit_Kv v hK (y, x * liftGL v (ofP v (pN (lam v)))) _ (liftGL_mem_Kv v hκ)]
      exact locW_pN hφ (hE v hvT') (g := (y, x)) hxv (lam v)
    have h2 : whit φ (y, g') = whit φ (y, x') := by
      rw [hx']
      refine whit_Kv v hK (y, x') _ ?_
      have := liftGL_mem_Kv v (hg' v hvT')
      rwa [ofP_toP] at this
    have h3 := ih (fun w hw => hE w (mem_insert_of_mem hw)) x x'
      (fun w hw => by
        have hne : w ≠ v := fun e => hvT (e ▸ hw)
        obtain ⟨κ', hκ', e'⟩ := hg w (mem_insert_of_mem hw)
        refine ⟨κ', hκ', ?_⟩
        rw [← e']
        congr 1
        exact Units.ext (by rw [val_locG, val_locG, hxw w hne]))
      (fun w hw => by
        have hne : w ≠ v := fun e => hvT (e ▸ hw)
        have e : locG w x' = locG w g' := Units.ext (by rw [val_locG, val_locG, hxw' w hne])
        rw [e]
        exact hg' w (mem_insert_of_mem hw))
      (fun w hw => by
        by_cases hwv : w = v
        · rw [hwv, hxv, hxv']
        · rw [hxw w hwv, hxw' w hwv]
          exact hgg' w (by simp [hwv, hw]))
    rw [h1, h3, h2, prod_insert hvT]
    ring

end whitT

section global

open Selberg.Automorphic.Arch Selberg.Automorphic.Measure Selberg.Automorphic.Reduce MeasureTheory
open scoped Pointwise

variable {k : ℕ}

def jF (m k : ℕ) (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ) (h : AdelicGL m) : ℂ :=
  W (iota m k h) * conj (W' h) * Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ))

def logT (t : PosQ m) : Fin m → ℝ := fun i => Real.log (t.1 i : ℝ)

def cT (t : PosQ m) (s : ℂ) : ℂ :=
  Complex.exp (-(s * ((∑ i, logT t i : ℝ) : ℂ)) + (rhoB (logT t) : ℂ))

theorem map_dP (t : PosQ m) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (dP t) = expDiag (logT t) := by
  refine Units.ext ?_
  change (Matrix.diagonal t.1).map (algebraMap ℚ ℝ) = Matrix.diagonal fun i => Real.exp (logT t i)
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1
  funext i
  rw [logT, Real.exp_log (by exact_mod_cast t.2 i)]
  rfl

theorem dP_smul (t : PosQ m) (y : GL (Fin m) ℝ) (κ : GL (Fin m) FiniteAdeles) :
    dP t • ((y, κ) : AdelicGL m) = (expDiag (logT t) * y, ratGL m (dP t) * κ) :=
  Prod.ext (by rw [smul_fst, map_dP]) (smul_snd _ _)

def jT (m k : ℕ) (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ) (t : PosQ m) : ℂ :=
  ∫ κ in (Kf m : Set (GL (Fin m) FiniteAdeles)),
    ((iwC (haarB m) : ℝ) : ℂ) * (cT t (s - (k : ℂ) / 2) *
      iwInt m (fun y => W (iota m k (y, ratGL m (dP t) * κ)) *
        conj (W' (y, ratGL m (dP t) * κ))) (s - (k : ℂ) / 2)) ∂haarF m

theorem jF_smul (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ)
    (hQ : ∀ n ∈ unipSub ℚ m, ∀ x, W (iota m k (n • x)) * conj (W' (n • x)) =
      W (iota m k x) * conj (W' x)) :
    ∀ n ∈ unipSub ℚ m, ∀ x, jF m k W W' s (n • x) = jF m k W W' s x := by
  intro n hn x
  simp only [jF]
  rw [hQ n hn x, smul_def, adNorm_mul, adNorm_rationalPoint, one_mul]

theorem jpss_term (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ)
    (hR : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      W (iota m k (u * y, g)) * conj (W' (u * y, g)) = W (iota m k (y, g)) * conj (W' (y, g)))
    (t : PosQ m) (hint_t : IntegrableOn (fun x => jF m k W W' s (dP t • x)) (boxA m) (haarA m)) :
    ∫ x in boxA m, jF m k W W' s (dP t • x) ∂haarA m = jT m k W W' s t := by
  set Φ : AdelicGL m → ℂ := fun x => W (iota m k (dP t • x)) * conj (W' (dP t • x)) with hΦdef
  have hcongr : ∀ x ∈ boxA m, jF m k W W' s (dP t • x) = Φ x *
      Complex.exp ((s - (k : ℂ) / 2) * Real.log |((x.1 : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ).det|) := by
    intro x hx
    simp only [jF, Φ]
    rw [smul_def, adNorm_mul, adNorm_rationalPoint, one_mul, adNorm_of_mem_Kf hx.2]
  rw [setIntegral_congr_fun measurableSet_boxA hcongr]
  have hΦ : ∀ (u y : GL (Fin m) ℝ) κ, UnipU u → Φ (u * y, κ) = Φ (y, κ) := by
    intro u y κ hu
    simp only [Φ, dP_smul]
    set D := expDiag (logT t)
    have hD : D = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (dP t) := (map_dP t).symm
    have hc : UnipU (D * u * D⁻¹) := by
      rw [hD, dP, map_diagGL]
      exact conj_mem_unipSub _ hu
    rw [show D * (u * y) = D * u * D⁻¹ * (D * y) by group]
    exact hR _ _ _ hc
  rw [setIntegral_boxA (s - (k : ℂ) / 2) hΦ (hint_t.congr_fun hcongr measurableSet_boxA)]
  refine setIntegral_congr_fun isOpen_Kf.measurableSet fun κ _ => ?_
  congr 1
  have e : (fun y => Φ (y, κ)) = fun y => (fun y => W (iota m k (y, ratGL m (dP t) * κ)) *
      conj (W' (y, ratGL m (dP t) * κ))) (expDiag (logT t) * y) := by
    funext y
    simp only [Φ, dP_smul]
  rw [e, cT]
  exact iwInt_shift (fun y => W (iota m k (y, ratGL m (dP t) * κ)) *
    conj (W' (y, ratGL m (dP t) * κ))) (logT t) (s - (k : ℂ) / 2)

theorem jpss_tsum (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ)
    (hQ : ∀ n ∈ unipSub ℚ m, ∀ x, W (iota m k (n • x)) * conj (W' (n • x)) =
      W (iota m k x) * conj (W' x))
    (hR : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      W (iota m k (u * y, g)) * conj (W' (u * y, g)) = W (iota m k (y, g)) * conj (W' (y, g)))
    (hint : IntegrableOn (jF m k W W' s) (fundH (unipSub ℚ m)) (haarA m)) :
    ∫ h in fundH (unipSub ℚ m), jF m k W W' s h ∂haarA m = ∑' t : PosQ m, jT m k W W' s t := by
  have hQF := jF_smul W W' s hQ
  rw [integral_fundH_tsum hQF hint]
  exact tsum_congr fun t =>
    jpss_term W W' s hR t (integrableOn_boxA (integrableOn_domD hQF hint) t)

theorem summable_jT (W : AdelicGL (m + k) → ℂ) (W' : AdelicGL m → ℂ) (s : ℂ)
    (hQ : ∀ n ∈ unipSub ℚ m, ∀ x, W (iota m k (n • x)) * conj (W' (n • x)) =
      W (iota m k x) * conj (W' x))
    (hR : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      W (iota m k (u * y, g)) * conj (W' (u * y, g)) = W (iota m k (y, g)) * conj (W' (y, g)))
    (hint : IntegrableOn (jF m k W W' s) (fundH (unipSub ℚ m)) (haarA m)) :
    Summable fun t : PosQ m => ‖jT m k W W' s t‖ := by
  have hQF := jF_smul W W' s hQ
  have hD := integrableOn_domD hQF hint
  refine (summable_boxA hD).congr fun t => ?_
  rw [jpss_term W W' s hR t (integrableOn_boxA hD t)]

end global

section ratLoc

open Selberg.Automorphic.Reduce Selberg.Automorphic.Local Selberg.Automorphic.Measure
  Selberg.Automorphic.Cusp

variable {k : ℕ}

theorem mem_Kf_iff_local {g : GL (Fin n) FiniteAdeles} :
    g ∈ Kf n ↔ ∀ v, toP v (locG v g) ∈ congr (p := pr v) n 0 := by
  constructor
  · intro h v
    refine mem_K_iff.mpr ⟨fun i j => (mem_integers_iff v _).mp ((h v).1 i j), fun i j => ?_⟩
    rw [← map_inv, ← map_inv]
    exact (mem_integers_iff v _).mp ((h v).2 i j)
  · intro h v
    obtain ⟨h1, h2⟩ := mem_K_iff.mp (h v)
    rw [← map_inv, ← map_inv] at h2
    exact ⟨fun i j => (mem_integers_iff v _).mpr (h1 i j),
      fun i j => (mem_integers_iff v _).mpr (h2 i j)⟩

theorem toP_locG_ratGL_apply (v : Place) (γ : GL (Fin n) ℚ) (i j : Fin n) :
    (toP v (locG v (ratGL n γ)) : Matrix (Fin n) (Fin n) ℚ_[pr v]) i j =
      (((γ : Matrix (Fin n) (Fin n) ℚ) i j : ℚ) : ℚ_[pr v]) :=
  eq_ratCast ((eL v).toRingHom.comp ((evalAt v).comp (algebraMap ℚ FiniteAdeles))) _

def unitP (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q ≠ 0) : ℚ_[p]ˣ :=
  Units.mk0 ((q : ℚ_[p]) * (p : ℚ_[p]) ^ (-padicValRat p q))
    (mul_ne_zero (by exact_mod_cast hq)
      (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)))

theorem norm_unitP (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q ≠ 0) :
    ‖((unitP p q hq : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [unitP, Units.val_mk0, norm_mul, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq,
    Padic.norm_p_zpow, neg_neg]
  push_cast
  rw [← zpow_add₀ hp, neg_add_cancel, zpow_zero]

theorem diagGL_mem_congr {p : ℕ} [Fact p.Prime] (w : Fin m → ℚ_[p]ˣ)
    (hw : ∀ i, ‖((w i : ℚ_[p]ˣ) : ℚ_[p])‖ = 1) : diagGL w ∈ congr (p := p) m 0 := by
  apply mem_K_of_det
  · intro i j
    change ‖(Matrix.diagonal (fun i => ((w i : ℚ_[p]ˣ) : ℚ_[p])) : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · rw [hw]
    · simp
  · change ‖(Matrix.diagonal (fun i => ((w i : ℚ_[p]ˣ) : ℚ_[p])) : Matrix (Fin m) (Fin m) ℚ_[p]).det‖ = 1
    rw [Matrix.det_diagonal, norm_prod]
    exact Finset.prod_eq_one fun i _ => hw i

def wP (v : Place) (t : PosQ m) : Fin m → ℚ_[pr v]ˣ := fun i => unitP (pr v) (t.1 i) (t.2 i).ne'

theorem wP_mem (v : Place) (t : PosQ m) : diagGL (wP v t) ∈ congr (p := pr v) m 0 :=
  diagGL_mem_congr _ fun _ => norm_unitP _ _ _

theorem toP_locG_dP (v : Place) (t : PosQ m) :
    toP v (locG v (ratGL m (dP t))) =
      pD (p := pr v) (fun i => padicValRat (pr v) (t.1 i)) * diagGL (wP v t) := by
  have hp : ((pr v : ℕ) : ℚ_[pr v]) ≠ 0 := by exact_mod_cast (Fact.out : (pr v).Prime).ne_zero
  refine Units.ext ?_
  ext i j
  rw [toP_locG_ratGL_apply, coe_dP, Units.val_mul, coe_pD]
  change _ = (Matrix.diagonal _ * Matrix.diagonal (fun i => ((wP v t i : ℚ_[pr v]ˣ) : ℚ_[pr v])) :
    Matrix (Fin m) (Fin m) ℚ_[pr v]) i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp only [wP, unitP, Units.val_mk0]
    rw [mul_left_comm, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, mul_one]
  · simp

theorem toP_locG_blk (v : Place) (g : GL (Fin m) FiniteAdeles) :
    toP v (locG v (blk FiniteAdeles m k g)) = blk ℚ_[pr v] m k (toP v (locG v g)) := by
  refine Units.ext ?_
  rw [coe_blk]
  change ((blkM FiniteAdeles m k (g : Matrix (Fin m) (Fin m) FiniteAdeles)).map (evalAt v)).map
      (eL v).toRingHom =
    blkM ℚ_[pr v] m k (((g : Matrix (Fin m) (Fin m) FiniteAdeles).map (evalAt v)).map
      (eL v).toRingHom)
  rw [blkM_map, blkM_map]

theorem blk_mem_congr {p : ℕ} [Fact p.Prime] {κ : GL (Fin m) ℚ_[p]}
    (hκ : κ ∈ congr (p := p) m 0) : blk ℚ_[p] m k κ ∈ congr (p := p) (m + k) 0 := by
  obtain ⟨h1, h2⟩ := mem_K_iff.mp hκ
  have key : ∀ A : Matrix (Fin m) (Fin m) ℚ_[p], Integral A → Integral (blkM ℚ_[p] m k A) := by
    intro A hA i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [blkM_cc]
      exact hA i j
    · rw [blkM_cn]
      simp
    · rw [blkM_nc]
      simp
    · rw [blkM_nn, Matrix.one_apply]
      split_ifs <;> simp
  refine mem_K_iff.mpr ⟨?_, ?_⟩
  · rw [coe_blk]
    exact key _ h1
  · rw [← map_inv, coe_blk]
    exact key _ h2

theorem whit_eq_zero_of_loc {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} (hK : KInv v φ)
    (y : GL (Fin n) ℝ) (g : GL (Fin n) FiniteAdeles) {lam : Fin n → ℤ} (hlam : ¬ Antitone lam)
    {κ : GL (Fin n) ℚ_[pr v]} (hκ : κ ∈ congr (p := pr v) n 0)
    (hg : toP v (locG v g) = pD lam * κ) : whit φ (y, g) = 0 := by
  obtain ⟨x', hx, hv, -⟩ := peel v g
  have e : whit φ (y, g) = locW φ v (y, x') (pD lam * κ) := by
    change whit φ (y, g) = whit φ (y, x' * liftGL v (ofP v (pD lam * κ)))
    rw [← hg, ofP_toP, ← hx]
  rw [e, locW_K hK _ _ _ hκ]
  exact locW_pD_eq_zero hφ hK hv hlam

theorem whit_iota_sep {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) (T : Finset Place)
    (hE : ∀ v ∈ T, ExactAt φ (pr v) (β (pr v))) (hE' : ∀ v ∈ T, ExactAt φ' (pr v) (γ (pr v)))
    (lam : Place → Fin m → ℕ) (y : GL (Fin m) ℝ) (g g' : GL (Fin m) FiniteAdeles)
    (hg : ∀ v ∈ T, ∃ κ ∈ congr (p := pr v) m 0, toP v (locG v g) = pN (lam v) * κ)
    (hg' : ∀ v ∈ T, toP v (locG v g') ∈ congr (p := pr v) m 0)
    (hgg' : ∀ w ∉ T, localComponent w g = localComponent w g') :
    whit φ (iota m k (y, g)) * conj (whit φ' (y, g)) =
      (∏ v ∈ T, sph (pr v) (β (pr v)) (padv (n := m + k) (lam v)) *
          conj (sph (pr v) (γ (pr v)) (lam v))) *
        (whit φ (iota m k (y, g')) * conj (whit φ' (y, g'))) := by
  have h1 := whit_sep hφ β T hE (fun v => padv (n := m + k) (lam v)) (blk ℝ m k y)
    (blk FiniteAdeles m k g) (blk FiniteAdeles m k g')
    (fun v hv => by
      obtain ⟨κ, hκ, e⟩ := hg v hv
      refine ⟨blk ℚ_[pr v] m k κ, blk_mem_congr hκ, ?_⟩
      rw [toP_locG_blk, e, map_mul, pN, blk_pD, padv_cast]
      rfl)
    (fun v hv => by
      rw [toP_locG_blk]
      exact blk_mem_congr (hg' v hv))
    (fun w hw => by rw [localComponent_blk, localComponent_blk, hgg' w hw])
  have h2 := whit_sep hφ' γ T hE' lam y g g' hg hg' hgg'
  change whit φ (blk ℝ m k y, blk FiniteAdeles m k g) * _ =
    _ * (whit φ (blk ℝ m k y, blk FiniteAdeles m k g') * _)
  rw [h1, h2, map_mul, map_prod, prod_mul_distrib]
  ring

end ratLoc

section assemble

open Selberg.Automorphic.Reduce Selberg.Automorphic.Local Selberg.Automorphic.Measure
  Selberg.Automorphic.Cusp Selberg.Automorphic.Arch MeasureTheory Rat.HeightOneSpectrum

variable {k N : ℕ}

theorem padv_not_antitone (hk : 0 < k) {μ : Fin m → ℤ} {i : Fin m} (hi : μ i < 0) :
    ¬ Antitone (padv (n := m + k) μ) := by
  intro h
  have h1 := h (show (⟨i, by omega⟩ : Fin (m + k)) ≤ ⟨m, by omega⟩ from
    Fin.mk_le_mk.mpr (by omega))
  simp only [padv, i.2, lt_irrefl, ↓reduceDIte] at h1
  exact absurd h1 (not_le.mpr hi)

theorem whit_iota_eq_zero (hk : 0 < k) {φ : AdelicGL (m + k) → ℂ} (hφ : WhitOK φ) {v : Place}
    (hK : KInv v φ) (t : PosQ m) {i : Fin m} (hi : padicValRat (pr v) (t.1 i) < 0)
    (y : GL (Fin m) ℝ) {κ : GL (Fin m) FiniteAdeles} (hκ : κ ∈ Kf m) :
    whit φ (iota m k (y, ratGL m (dP t) * κ)) = 0 := by
  change whit φ (blk ℝ m k y, blk FiniteAdeles m k (ratGL m (dP t) * κ)) = 0
  refine whit_eq_zero_of_loc hφ hK _ _
    (padv_not_antitone hk (μ := fun i => padicValRat (pr v) (t.1 i)) hi)
    (blk_mem_congr (mul_mem (wP_mem v t) (mem_Kf_iff_local.mp hκ v))) ?_
  rw [toP_locG_blk, map_mul (locG v), map_mul (toP v), toP_locG_dP, mul_assoc,
    map_mul (blk ℚ_[pr v] m k), blk_pD]

theorem jT_eq_zero (hk : 0 < k) {φ : AdelicGL (m + k) → ℂ} (φ' : AdelicGL m → ℂ) (hφ : WhitOK φ)
    {v : Place} (hK : KInv v φ) (s : ℂ) (t : PosQ m) {i : Fin m}
    (hi : padicValRat (pr v) (t.1 i) < 0) : jT m k (whit φ) (whit φ') s t = 0 := by
  unfold jT
  rw [setIntegral_congr_fun isOpen_Kf.measurableSet (g := fun _ => (0 : ℂ)) fun κ hκ => ?_,
    integral_zero]
  simp only [whit_iota_eq_zero hk hφ hK t hi _ hκ, zero_mul]
  simp [iwInt]

def uQ (u : UNat m N) : PosQ m := ⟨fun i => (u.1 i : ℚ), fun i => Nat.cast_pos.mpr (u.2 i).1⟩

theorem pr_injective : Function.Injective pr := fun _ _ h =>
  primesEquiv.injective (Subtype.ext h)

def Tu (u : UNat m N) : Finset Place :=
  (∏ i, u.1 i).primeFactors.preimage pr pr_injective.injOn

def lamU (u : UNat m N) (v : Place) : Fin m → ℕ := fun i => (u.1 i).factorization (pr v)

theorem mem_Tu {u : UNat m N} {v : Place} : v ∈ Tu u ↔ pr v ∈ (∏ i, u.1 i).primeFactors :=
  Finset.mem_preimage

theorem pr_symm (p : ℕ) (hp : p.Prime) : pr (primesEquiv.symm ⟨p, hp⟩) = p :=
  congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))

theorem prod_Tu (u : UNat m N) (g : ℕ → ℂ) :
    ∏ v ∈ Tu u, g (pr v) = ∏ p ∈ (∏ i, u.1 i).primeFactors, g p :=
  Finset.prod_preimage pr _ _ g fun p hp hpr =>
    absurd ⟨_, pr_symm p (Nat.prime_of_mem_primeFactors hp)⟩ hpr

theorem UNat.prod_ne_zero (u : UNat m N) : ∏ i, u.1 i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (u.2 i).1.ne'

theorem UNat.le_of_mem (u : UNat m N) {p : ℕ} (hp : p ∈ (∏ i, u.1 i).primeFactors) : N ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp (Nat.dvd_of_mem_primeFactors hp)
  exact (u.2 i).2 p hpp hi

theorem lamU_eq_zero {u : UNat m N} {v : Place} (hv : v ∉ Tu u) : lamU u v = 0 := by
  funext i
  simp only [lamU, Pi.zero_apply]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  apply hv
  rw [mem_Tu, Nat.mem_primeFactors]
  exact ⟨Fact.out, h.trans (Finset.dvd_prod_of_mem _ (mem_univ i)), u.prod_ne_zero⟩

theorem toP_locG_uQ (u : UNat m N) (v : Place) :
    toP v (locG v (ratGL m (dP (uQ u)))) = pN (lamU u v) * Reduce.diagGL (wP v (uQ u)) := by
  rw [toP_locG_dP, pN]
  congr 2
  funext i
  exact padicValRat_natCast' Fact.out _

theorem pN_zero' (v : Place) : pN (p := pr v) (0 : Fin m → ℕ) = 1 := by
  rw [pN, ← pD_zero]
  rfl

def epsU (u : UNat m N) : GL (Fin m) FiniteAdeles :=
  (adD (Tu u) fun v i => (lamU u v i : ℤ))⁻¹ * ratGL m (dP (uQ u))

theorem epsU_mem (u : UNat m N) : epsU u ∈ Kf m := by
  refine mem_Kf_iff_local.mpr fun v => ?_
  rw [epsU, map_mul, map_mul, map_inv, map_inv, toP_locG_uQ]
  by_cases hv : v ∈ Tu u
  · rw [toP_locG_adD _ _ hv]
    change (pN (lamU u v))⁻¹ * (pN (lamU u v) * _) ∈ _
    rw [inv_mul_cancel_left]
    exact wP_mem v _
  · have h1 : locG v (adD (Tu u) fun v i => (lamU u v i : ℤ)) = 1 :=
      Units.ext (by rw [val_locG, localComponent_adD_of_notMem _ _ hv, Units.val_one])
    rw [h1, map_one, inv_one, one_mul, lamU_eq_zero hv, pN_zero', one_mul]
    exact wP_mem v _

theorem dP_mulAU (x : SPos m N × UNat m N) : dP (mulAU x) = dP x.1.1 * dP (uQ x.2) := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_dP, coe_dP, coe_dP, Matrix.diagonal_mul_diagonal]
  rfl

theorem logT_mulAU (x : SPos m N × UNat m N) :
    logT (mulAU x) = logT x.1.1 + logT (uQ x.2) := by
  funext i
  simp only [logT, Pi.add_apply, mulAU, uQ]
  push_cast
  exact Real.log_mul (by exact_mod_cast (x.1.1.2 i).ne') (by exact_mod_cast (x.2.2 i).1.ne')

theorem cT_mulAU (x : SPos m N × UNat m N) (s : ℂ) :
    cT (mulAU x) s = cT x.1.1 s * cT (uQ x.2) s := by
  simp only [cT, logT_mulAU, rhoB_add, Pi.add_apply, Finset.sum_add_distrib]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sep_point {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ)
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (x : SPos m N × UNat m N) (y : GL (Fin m) ℝ) {κ : GL (Fin m) FiniteAdeles} (hκ : κ ∈ Kf m) :
    whit φ (iota m k (y, ratGL m (dP (mulAU x)) * κ)) *
        conj (whit φ' (y, ratGL m (dP (mulAU x)) * κ)) =
      (∏ v ∈ Tu x.2, sph (pr v) (β (pr v)) (padv (n := m + k) (lamU x.2 v)) *
          conj (sph (pr v) (γ (pr v)) (lamU x.2 v))) *
        (whit φ (iota m k (y, ratGL m (dP x.1.1) * (epsU x.2 * κ))) *
          conj (whit φ' (y, ratGL m (dP x.1.1) * (epsU x.2 * κ)))) := by
  obtain ⟨a, u⟩ := x
  have hN : ∀ v ∈ Tu u, N ≤ pr v := fun v hv => u.le_of_mem (mem_Tu.mp hv)
  have hra : ∀ v, N ≤ pr v → toP v (locG v (ratGL m (dP a.1))) ∈ congr (p := pr v) m 0 := by
    intro v hv
    rw [toP_locG_dP]
    have : (fun i => padicValRat (pr v) (a.1.1 i)) = 0 := funext fun i => a.2 i (pr v) Fact.out hv
    rw [this, pD_zero, one_mul]
    exact wP_mem v _
  have hdec : ratGL m (dP (mulAU (a, u))) * κ =
      ratGL m (dP a.1) * (adD (Tu u) fun v i => (lamU u v i : ℤ)) * (epsU u * κ) := by
    rw [dP_mulAU, map_mul, epsU]
    group
  refine whit_iota_sep hφ hφ' β γ (Tu u) (fun v hv => hE v (hN v hv))
    (fun v hv => hE' v (hN v hv)) (lamU u) y _ _ (fun v hv => ?_) (fun v hv => ?_) (fun w hw => ?_)
  · refine ⟨Reduce.diagGL (wP v (mulAU (a, u))) * toP v (locG v κ),
      mul_mem (wP_mem v _) (mem_Kf_iff_local.mp hκ v), ?_⟩
    have e : (fun i => padicValRat (pr v) ((mulAU (a, u)).1 i)) =
        fun i => ((lamU u v i : ℕ) : ℤ) := funext fun i => by
      rw [padicValRat_mulAU _ i Fact.out, a.2 i (pr v) Fact.out (hN v hv), zero_add]
      rfl
    rw [map_mul (locG v), map_mul (toP v), toP_locG_dP, mul_assoc, e]
    rfl
  · simp only [map_mul]
    exact mul_mem (hra v (hN v hv)) (mul_mem (mem_Kf_iff_local.mp (epsU_mem u) v)
      (mem_Kf_iff_local.mp hκ v))
  · rw [hdec]
    simp only [localComponent_mul', localComponent_adD_of_notMem _ _ hw, mul_one]

theorem iwInt_const_mul (c : ℂ) (F : GL (Fin m) ℝ → ℂ) (s : ℂ) :
    iwInt m (fun y => c * F y) s = c * iwInt m F s := by
  simp only [iwInt, mul_assoc]
  exact integral_const_mul c _

theorem setIntegral_Kf_mul_left (f : GL (Fin m) FiniteAdeles → ℂ) {ε : GL (Fin m) FiniteAdeles}
    (hε : ε ∈ Kf m) :
    ∫ κ in (Kf m : Set (GL (Fin m) FiniteAdeles)), f (ε * κ) ∂haarF m =
      ∫ κ in (Kf m : Set (GL (Fin m) FiniteAdeles)), f κ ∂haarF m := by
  have hK : MeasurableSet (Kf m : Set (GL (Fin m) FiniteAdeles)) := isOpen_Kf.measurableSet
  rw [← integral_indicator hK, ← integral_indicator hK,
    ← integral_mul_left_eq_self ((Kf m : Set (GL (Fin m) FiniteAdeles)).indicator f) ε]
  congr 1
  funext κ
  by_cases hκ : κ ∈ Kf m
  · rw [Set.indicator_of_mem hκ, Set.indicator_of_mem (mul_mem hε hκ)]
  · have h1 : ε * κ ∉ Kf m := fun h => hκ (by simpa using mul_mem (inv_mem hε) h)
    rw [Set.indicator_of_notMem hκ, Set.indicator_of_notMem h1]

theorem jT_mulAU {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ)
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (x : SPos m N × UNat m N) (s : ℂ) :
    jT m k (whit φ) (whit φ') s (mulAU x) =
      (cT (uQ x.2) (s - (k : ℂ) / 2) *
        ∏ v ∈ Tu x.2, sph (pr v) (β (pr v)) (padv (n := m + k) (lamU x.2 v)) *
          conj (sph (pr v) (γ (pr v)) (lamU x.2 v))) * jT m k (whit φ) (whit φ') s x.1.1 := by
  have hK : MeasurableSet (Kf m : Set (GL (Fin m) FiniteAdeles)) := isOpen_Kf.measurableSet
  set G : GL (Fin m) FiniteAdeles → ℂ := fun κ => ((iwC (haarB m) : ℝ) : ℂ) *
    (cT x.1.1 (s - (k : ℂ) / 2) * iwInt m (fun y => whit φ (iota m k (y, ratGL m (dP x.1.1) * κ)) *
      conj (whit φ' (y, ratGL m (dP x.1.1) * κ))) (s - (k : ℂ) / 2)) with hG
  have key : ∀ κ ∈ (Kf m : Set (GL (Fin m) FiniteAdeles)),
      ((iwC (haarB m) : ℝ) : ℂ) * (cT (mulAU x) (s - (k : ℂ) / 2) *
        iwInt m (fun y => whit φ (iota m k (y, ratGL m (dP (mulAU x)) * κ)) *
          conj (whit φ' (y, ratGL m (dP (mulAU x)) * κ))) (s - (k : ℂ) / 2)) =
      (cT (uQ x.2) (s - (k : ℂ) / 2) *
        ∏ v ∈ Tu x.2, sph (pr v) (β (pr v)) (padv (n := m + k) (lamU x.2 v)) *
          conj (sph (pr v) (γ (pr v)) (lamU x.2 v))) * G (epsU x.2 * κ) := by
    intro κ hκ
    have e : (fun y => whit φ (iota m k (y, ratGL m (dP (mulAU x)) * κ)) *
        conj (whit φ' (y, ratGL m (dP (mulAU x)) * κ))) = fun y =>
        (∏ v ∈ Tu x.2, sph (pr v) (β (pr v)) (padv (n := m + k) (lamU x.2 v)) *
          conj (sph (pr v) (γ (pr v)) (lamU x.2 v))) *
        (whit φ (iota m k (y, ratGL m (dP x.1.1) * (epsU x.2 * κ))) *
          conj (whit φ' (y, ratGL m (dP x.1.1) * (epsU x.2 * κ)))) :=
      funext fun y => sep_point hφ hφ' β γ hE hE' x y hκ
    rw [e, iwInt_const_mul, cT_mulAU, hG]
    ring
  unfold jT
  rw [setIntegral_congr_fun hK key, integral_const_mul, setIntegral_Kf_mul_left G (epsU_mem x.2)]

end assemble

section coef

open Selberg.Automorphic.Reduce Selberg.Automorphic.Arch Rat.HeightOneSpectrum

variable {k N : ℕ}

theorem rhoB_eq_sum (z : Fin m → ℝ) : rhoB z = ∑ i, z i * ((m : ℝ) - 1 - 2 * (i : ℕ)) := by
  have h1 : ∀ i : Fin m, ∑ j, (if i < j then z i else 0) = z i * ((m : ℝ) - 1 - (i : ℕ)) := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    have hi := i.2
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : ∀ j : Fin m, ∑ i, (if i < j then z j else 0) = z j * (j : ℕ) := by
    intro j
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_gt_eq_Iio, Fin.card_Iio]
    ring
  have e : rhoB z = ∑ i, ∑ j, (if i < j then z i else 0) -
      ∑ j, ∑ i, (if i < j then z j else 0) := by
    rw [rhoB, Finset.sum_comm (f := fun j i => if i < j then z j else 0),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cw_padv (l : Fin m → ℕ) :
    cw (padv (n := m + k) l) = cw l + k * ∑ i, (l i : ℤ) := by
  simp only [cw]
  rw [Fin.sum_univ_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h0 : ∀ j : Fin k, ((padv (n := m + k) l (Fin.natAdd m j) : ℕ) : ℤ) *
      (((m + k : ℕ) : ℤ) - 1 - 2 * ((Fin.natAdd m j : Fin (m + k)) : ℕ)) = 0 := fun j => by
    simp [padv]
  rw [Finset.sum_congr rfl fun j _ => h0 j, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : padv (n := m + k) l (Fin.castAdd k i) = l i := by
    simp [padv, i.2]
  rw [hp]
  simp only [Fin.val_castAdd]
  push_cast
  ring

theorem log_u (u : UNat m N) (i : Fin m) :
    Real.log (u.1 i : ℝ) = ∑ p ∈ (∏ i, u.1 i).primeFactors,
      ((u.1 i).factorization p : ℝ) * Real.log p := by
  have hsub : (u.1 i).primeFactors ⊆ (∏ i, u.1 i).primeFactors :=
    Nat.primeFactors_mono (Finset.dvd_prod_of_mem _ (mem_univ i)) u.prod_ne_zero
  have e : u.1 i = ∏ p ∈ (∏ i, u.1 i).primeFactors, p ^ (u.1 i).factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (u.2 i).1.ne']
    exact Finsupp.prod_of_support_subset _ (by rw [Nat.support_factorization]; exact hsub) _
      fun p _ => pow_zero p
  conv_lhs => rw [e]
  push_cast
  rw [Real.log_prod fun p hp => pow_ne_zero _
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

theorem sum_log_u (u : UNat m N) :
    ∑ i, Real.log (u.1 i : ℝ) = ∑ p ∈ (∏ i, u.1 i).primeFactors,
      (∑ i, ((u.1 i).factorization p : ℝ)) * Real.log p := by
  simp_rw [log_u u, Finset.sum_mul]
  exact Finset.sum_comm

theorem rhoB_log_u (u : UNat m N) :
    rhoB (fun i => Real.log (u.1 i : ℝ)) = ∑ p ∈ (∏ i, u.1 i).primeFactors,
      (cw (fun i => (u.1 i).factorization p) : ℝ) * Real.log p := by
  rw [rhoB_eq_sum]
  simp_rw [log_u u, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [cw]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem logT_uQ (u : UNat m N) : logT (uQ u) = fun i => Real.log (u.1 i : ℝ) := by
  funext i
  simp [logT, uQ]

theorem cT_uQ (u : UNat m N) (s : ℂ) :
    cT (uQ u) s = ∏ p ∈ (∏ i, u.1 i).primeFactors,
      Complex.exp ((-s * ∑ i, ((u.1 i).factorization p : ℂ) +
        (cw (fun i => (u.1 i).factorization p) : ℂ)) * (Real.log p : ℂ)) := by
  rw [cT, logT_uQ, sum_log_u, rhoB_log_u, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem cpow_uQ (u : UNat m N) (s : ℂ) :
    (((∏ i, u.1 i : ℕ) : ℂ) ^ (-s)) = ∏ p ∈ (∏ i, u.1 i).primeFactors,
      Complex.exp (-s * (∑ i, ((u.1 i).factorization p : ℂ)) * (Real.log p : ℂ)) := by
  have hM : ((∏ i, u.1 i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast u.prod_ne_zero
  have hlog : Real.log ((∏ i, u.1 i : ℕ) : ℝ) = ∑ i, Real.log (u.1 i : ℝ) := by
    push_cast
    exact Real.log_prod fun i _ => by exact_mod_cast (u.2 i).1.ne'
  rw [Complex.cpow_def_of_ne_zero hM, ← Complex.natCast_log, hlog, sum_log_u,
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem sqrt_zpow_eq {p : ℕ} (hp : 0 < p) (z : ℤ) :
    ((√(p : ℝ) : ℝ) : ℂ) ^ z = Complex.exp ((z : ℂ) / 2 * (Real.log p : ℂ)) := by
  rw [← Complex.ofReal_zpow, ← Real.rpow_intCast,
    Real.rpow_def_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp)),
    Real.log_sqrt (by positivity), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem exp_coef {p : ℕ} (hp : 0 < p) (l : Fin m → ℕ) (s : ℂ) :
    Complex.exp ((-(s - (k : ℂ) / 2) * ∑ i, (l i : ℂ) + (cw l : ℂ)) * (Real.log p : ℂ)) =
      ((√(p : ℝ) : ℝ) : ℂ) ^ (cw (padv (n := m + k) l) + cw l) *
        Complex.exp (-s * (∑ i, (l i : ℂ)) * (Real.log p : ℂ)) := by
  rw [sqrt_zpow_eq hp, ← Complex.exp_add, cw_padv]
  congr 1
  push_cast
  ring

theorem cT_coef (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) (u : UNat m N) (s : ℂ) :
    cT (uQ u) (s - (k : ℂ) / 2) *
        ∏ v ∈ Tu u, sph (pr v) (β (pr v)) (padv (n := m + k) (lamU u v)) *
          conj (sph (pr v) (γ (pr v)) (lamU u v)) =
      eulerCoef (jcoef k N β γ) u.1 * (((∏ i, u.1 i : ℕ) : ℂ) ^ (-s)) := by
  have hT := prod_Tu u fun p => sph p (β p) (padv (n := m + k) fun i => (u.1 i).factorization p) *
    conj (sph p (γ p) fun i => (u.1 i).factorization p)
  rw [show (∏ v ∈ Tu u, sph (pr v) (β (pr v)) (padv (n := m + k) (lamU u v)) *
      conj (sph (pr v) (γ (pr v)) (lamU u v))) = _ from hT, cT_uQ, cpow_uQ, eulerCoef,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpN := u.le_of_mem hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  simp only [jcoef, hpN, ↓reduceIte]
  rw [exp_coef hpp.pos]
  ring

end coef

section final

open Selberg.Automorphic.Reduce Selberg.Automorphic.Local Selberg.Automorphic.Measure
  Selberg.Automorphic.Cusp Selberg.Automorphic.Arch MeasureTheory Rat.HeightOneSpectrum

variable {k : ℕ}

theorem support_euler {N : ℕ} (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) {s : ℂ}
    (hs : s ≠ 0) :
    Function.support (fun u : Fin m → ℕ =>
      eulerCoef (jcoef k N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))) ⊆
      {u | ∀ i, 0 < u i ∧ ∀ p : ℕ, p.Prime → p ∣ u i → N ≤ p} := by
  intro u hu
  have hM : ∏ i, u i ≠ 0 := by
    intro h0
    apply hu
    simp only
    rw [h0, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs), mul_zero]
  have hpos : ∀ i, 0 < u i := fun i =>
    Nat.pos_of_ne_zero fun h => hM (Finset.prod_eq_zero (mem_univ i) h)
  refine fun i => ⟨hpos i, fun p hp hpu => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hu
  have hmem : p ∈ (∏ i, u i).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpu.trans (Finset.dvd_prod_of_mem _ (mem_univ i)), hM⟩
  have hl : (fun j => (u j).factorization p) ≠ 0 := by
    intro h
    have := congrFun h i
    simp only [Pi.zero_apply] at this
    exact (hp.factorization_pos_of_dvd (hpos i).ne' hpu).ne' this
  simp only [eulerCoef]
  rw [Finset.prod_eq_zero hmem (jcoef_of_lt k N β γ hlt hl), zero_mul]

theorem jpss_euler (hk : 0 < k) {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ}
    (hφ : WhitOK φ) (hφ' : WhitOK φ') (S T : ParameterSystem) (N : ℕ)
    (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ)
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p)) {s : ℂ} (hs : s ≠ 0)
    (hβ : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1)
    (hγ : ∀ p ∈ primesFrom N, ∀ j, ‖γ p j‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1)
    (hsum : Summable fun u : Fin m → ℕ =>
      ‖eulerCoef (jcoef k N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))‖)
    (hQ : ∀ n ∈ unipSub ℚ m, ∀ x, whit φ (iota m k (n • x)) * conj (whit φ' (n • x)) =
      whit φ (iota m k x) * conj (whit φ' x))
    (hR : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      whit φ (iota m k (u * y, g)) * conj (whit φ' (u * y, g)) =
        whit φ (iota m k (y, g)) * conj (whit φ' (y, g)))
    (hint : IntegrableOn (jF m k (whit φ) (whit φ') s) (fundH (unipSub ℚ m)) (haarA m)) :
    ∃ L', HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧
      ∫ h in fundH (unipSub ℚ m), jF m k (whit φ) (whit φ') s h ∂haarA m =
        (∑' a : SPos m N, jT m k (whit φ) (whit φ') s a.1) * L' := by
  refine ⟨_, hasProd_rankin_tuple S T k N β γ hS hT hs hβ hγ hsum, ?_⟩
  have hsupp : Function.support (jT m k (whit φ) (whit φ') s) ⊆
      Set.range (mulAU (m := m) (N := N)) := by
    intro t ht
    refine exists_mulAU t fun i p hp hpN => ?_
    by_contra hneg
    push Not at hneg
    have hv := pr_symm p hp
    apply ht
    refine jT_eq_zero hk _ hφ
      (hE _ (by rw [hv]; exact hpN) _ (asIdeal_eq_span_pr _)).1 s t (i := i) ?_
    rw [hv]
    exact hneg
  rw [jpss_tsum _ _ s hQ hR hint, ← mulAU_injective.tsum_eq hsupp]
  have hterm : ∀ x : SPos m N × UNat m N, jT m k (whit φ) (whit φ') s (mulAU x) =
      jT m k (whit φ) (whit φ') s x.1.1 *
        (eulerCoef (jcoef k N β γ) x.2.1 * (((∏ i, x.2.1 i : ℕ) : ℂ) ^ (-s))) := fun x => by
    rw [jT_mulAU hφ hφ' β γ hE hE' x s, cT_coef β γ x.2 s]
    ring
  simp_rw [hterm]
  have hsA : Summable fun a : SPos m N => ‖jT m k (whit φ) (whit φ') s a.1‖ :=
    (summable_jT _ _ s hQ hR hint).comp_injective Subtype.val_injective
  have hsB : Summable fun u : UNat m N =>
      ‖eulerCoef (jcoef k N β γ) u.1 * (((∏ i, u.1 i : ℕ) : ℂ) ^ (-s))‖ :=
    hsum.comp_injective Subtype.val_injective
  have hU : ∑' u : UNat m N, eulerCoef (jcoef k N β γ) u.1 * (((∏ i, u.1 i : ℕ) : ℂ) ^ (-s)) =
      ∑' u : Fin m → ℕ, eulerCoef (jcoef k N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-s)) :=
    tsum_subtype_eq_of_support_subset (support_euler β γ hs)
  rw [← hU, tsum_mul_tsum_of_summable_norm hsA hsB]

theorem blk_real (y : GL (Fin m) ℝ) : blk ℝ m k y = blkGL m k y := rfl

end final

end Selberg.Automorphic.JPSS
