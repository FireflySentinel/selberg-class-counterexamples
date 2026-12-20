module

public import SelbergOrthogonality.NearOne.LocalAlg
public import SelbergOrthogonality.NearOne.One

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.NearOne

def PR (z : ℂ) : Prop := z.im = 0 ∧ 0 < z.re

theorem pr_one : PR 1 := ⟨Complex.one_im, by simp⟩

theorem PR.mul {z w : ℂ} (hz : PR z) (hw : PR w) : PR (z * w) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_im, hz.1, hw.1]
    ring
  · rw [Complex.mul_re, hz.1, hw.1]
    simpa using mul_pos hz.2 hw.2

theorem PR.div_nat {z : ℂ} (hz : PR z) {k : ℕ} (hk : 0 < k) : PR (z / k) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.div_natCast_im, hz.1, zero_div]
  · rw [Complex.div_natCast_re]
    exact div_pos hz.2 (by exact_mod_cast hk)

def nop (f : PowerSeries ℂ) : PowerSeries ℂ := mk fun n => (n : ℂ) * coeff n f

theorem coeff_nop (f : PowerSeries ℂ) (n : ℕ) : coeff n (nop f) = n * coeff n f := by
  simp [nop, coeff_mk]

theorem nop_mul (f g : PowerSeries ℂ) : nop (f * g) = nop f * g + f * nop g := by
  ext n
  simp only [coeff_nop, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← mem_antidiagonal.mp hx]
  push_cast
  ring

def HasLog (f L : PowerSeries ℂ) : Prop := nop f = f * L

theorem HasLog.mul {f g L M : PowerSeries ℂ} (hf : HasLog f L) (hg : HasLog g M) :
    HasLog (f * g) (L + M) := by
  unfold HasLog at *
  rw [nop_mul, hf, hg]
  ring

theorem hasLog_one : HasLog 1 0 := by
  unfold HasLog
  ext n
  simp only [mul_zero, map_zero, coeff_nop, coeff_one]
  split_ifs with h <;> simp [h]

theorem HasLog.prod {ι : Type*} (s : Finset ι) {f L : ι → PowerSeries ℂ}
    (h : ∀ i ∈ s, HasLog (f i) (L i)) : HasLog (∏ i ∈ s, f i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLog_one
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

def psumL (c : ℂ) : PowerSeries ℂ := mk fun n => if n = 0 then 0 else c ^ n

theorem hasLog_geom (c : ℂ) : HasLog (geom c) (psumL c) := by
  unfold HasLog
  ext n
  rw [coeff_nop, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geom, psumL, coeff_mk]
  rw [sum_range_succ, Nat.sub_self]
  simp only [↓reduceIte, mul_zero, add_zero]
  rw [sum_congr rfl (g := fun _ => c ^ n) fun k hk => ?_]
  · rw [sum_const, card_range, nsmul_eq_mul]
  · have hk' := mem_range.mp hk
    simp only [show n - k ≠ 0 by omega, ↓reduceIte]
    rw [← pow_add, Nat.add_sub_cancel' hk'.le]

theorem coeff_nop_eq {f L : PowerSeries ℂ} (h : HasLog f L) (k : ℕ) :
    (k : ℂ) * coeff k f = ∑ j ∈ range (k + 1), coeff j L * coeff (k - j) f := by
  rw [← coeff_nop, h, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem HasLog.coeff_zero {f L : PowerSeries ℂ} (h0 : constantCoeff f = 1) (h : HasLog f L) :
    coeff 0 L = 0 := by
  simpa [coeff_zero_eq_constantCoeff_apply, h0] using (coeff_nop_eq h 0).symm

theorem pr_coeff_of_hasLog {f L : PowerSeries ℂ} (h0 : constantCoeff f = 1) (h : HasLog f L)
    (hL : ∀ j, 1 ≤ j → PR (coeff j L)) (k : ℕ) : PR (coeff k f) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeff_zero_eq_constantCoeff_apply, h0]
      exact pr_one
    · have hterm : ∀ j ∈ range (k + 1), (coeff j L * coeff (k - j) f).im = 0 ∧
          0 ≤ (coeff j L * coeff (k - j) f).re := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [h.coeff_zero h0, zero_mul]
          simp
        · have := (hL j hj0).mul (ih (k - j) (by omega))
          exact ⟨this.1, this.2.le⟩
      have hs : PR (∑ j ∈ range (k + 1), coeff j L * coeff (k - j) f) := by
        refine ⟨?_, ?_⟩
        · rw [Complex.im_sum]
          exact sum_eq_zero fun j hj => (hterm j hj).1
        · rw [Complex.re_sum]
          refine sum_pos' (fun j hj => (hterm j hj).2) ⟨k, self_mem_range_succ k, ?_⟩
          rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, h0, mul_one]
          exact (hL k hk).2
      rw [← coeff_nop_eq h k] at hs
      have := hs.div_nat hk
      rwa [mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0)] at this

theorem pr_eulerCoeff {P : ℕ → PowerSeries ℂ} (hP : ∀ p : ℕ, p.Prime → ∀ k, PR (coeff k (P p)))
    {n : ℕ} (hn : 0 < n) : PR (eulerCoeff P n) := by
  rw [Boundary.eulerCoeff_apply_of_ne_zero P hn.ne', Finsupp.prod]
  refine prod_induction _ PR (fun _ _ ha hb => ha.mul hb) pr_one fun p hp => hP p ?_ _
  rw [Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp

theorem hasLog_of_newton {θ C : ℝ} {b : ℕ → ℕ → ℂ} {P : ℕ → PowerSeries ℂ}
    (h : EulerData (eulerCoeff P) θ C b) {p : ℕ} (hp : p.Prime) (h1 : constantCoeff (P p) = 1) :
    HasLog (P p) (mk fun j => (j : ℂ) * b p j) := by
  unfold HasLog
  ext k
  rw [coeff_nop, mul_comm (P p), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hn := h.newton hp k
  simp only [Boundary.eulerCoeff_prime_pow P hp h1] at hn
  rw [hn]
  simp only [coeff_mk]
  refine sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · have : j = 0 := by
      rw [mem_range] at hj
      rw [mem_Icc] at hj'
      omega
    subst this
    simp

theorem positivity_of_hasLog {P : ℕ → PowerSeries ℂ} (hS : SelbergClass (eulerCoeff P))
    (hP : ∀ p : ℕ, p.Prime → constantCoeff (P p) = 1 ∧
      ∃ L, HasLog (P p) L ∧ ∀ j, 1 ≤ j → PR (coeff j L)) :
    Positivity (eulerCoeff P) := by
  obtain ⟨θ, C, b, h⟩ := hS.eulerData
  have hb : ∀ p : ℕ, p.Prime → ∀ j, 1 ≤ j → PR (b p j) := by
    intro p hp j hj
    obtain ⟨h1, L, hL, hpos⟩ := hP p hp
    have hE := hasLog_of_newton h hp h1
    have hne : P p ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have heq : L = mk fun j => (j : ℂ) * b p j := mul_left_cancel₀ hne (hL.symm.trans hE)
    have hc := hpos j hj
    rw [heq, coeff_mk] at hc
    have := hc.div_nat hj
    rwa [mul_div_cancel_left₀ _ (by exact_mod_cast (show j ≠ 0 by omega) : (j : ℂ) ≠ 0)] at this
  refine ⟨fun n hn => pr_eulerCoeff (fun p hp k => ?_) hn, logCoeff b,
    ⟨fun n hn => eulerLog_eq_zero b hn, fun s hs =>
      ⟨h.LSeriesSummable_eulerLog hs, h.LSeries_eq_exp hs⟩⟩, fun p k hp hk => ?_⟩
  · obtain ⟨h1, L, hL, hpos⟩ := hP p hp
    exact pr_coeff_of_hasLog h1 hL hpos k
  · rw [logCoeff_apply, eulerLog_prime_pow b hp hk]
    exact hb p hp k hk

theorem hasLog_inv_prod {m : ℕ} (v : Fin m → ℂ) (hv : ∀ j, 1 ≤ j → PR (∑ i, v i ^ j)) :
    constantCoeff (∏ i, (1 - C (v i) * X))⁻¹ = 1 ∧
      ∃ L, HasLog (∏ i, (1 - C (v i) * X))⁻¹ L ∧ ∀ j, 1 ≤ j → PR (coeff j L) := by
  refine ⟨?_, ∑ i, psumL (v i), ?_, fun j hj => ?_⟩
  · rw [constantCoeff_inv, map_prod]
    simp
  · rw [inv_prod]
    simp only [inv_linear]
    exact HasLog.prod _ fun i _ => hasLog_geom (v i)
  · rw [map_sum]
    simp only [psumL, coeff_mk, show j ≠ 0 by omega, ↓reduceIte]
    exact hv j hj

theorem positivity_localFactor {d ℓ e : ℕ} (he : 1 ≤ e) {U : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ p : ℕ, p.Prime → p ≠ ℓ → ∃ v : Fin d → ℂ,
      ((U p).charpolyRev : PowerSeries ℂ) = ∏ i, (1 - C (v i) * X) ∧
        ∀ j, 1 ≤ j → PR (∑ i, v i ^ j))
    (hS : SelbergClass (eulerCoeff (localFactor d ℓ e U))) :
    Positivity (eulerCoeff (localFactor d ℓ e U)) := by
  refine positivity_of_hasLog hS fun p hp => ?_
  by_cases h : p = ℓ
  · have e1 : localFactor d ℓ e U p = (∏ _i : Fin e, (1 - C (1 : ℂ) * X))⁻¹ := by
      simp only [localFactor, h, ↓reduceIte]
      rw [prod_const, card_univ, Fintype.card_fin, map_one, one_mul]
    rw [e1]
    refine hasLog_inv_prod (fun _ => 1) fun j _ => ?_
    have e2 : ∑ _i : Fin e, ((fun _ : Fin e => (1 : ℂ)) _i) ^ j = e := by simp
    rw [e2]
    exact ⟨Complex.natCast_im e, by rw [Complex.natCast_re]; exact_mod_cast he⟩
  · obtain ⟨v, hv, hpos⟩ := hU p hp h
    have e1 : localFactor d ℓ e U p = (∏ i, (1 - C (v i) * X))⁻¹ := by
      simp only [localFactor, h, ↓reduceIte, hv]
    rw [e1]
    exact hasLog_inv_prod v hpos

end Selberg.NearOne
