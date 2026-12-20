module

public import SelbergOrthogonality.Artin.ArtinLogSeries

@[expose] public section

noncomputable section
open NumberField Module ArithmeticFunction Asymptotics Filter LSeries

namespace Selberg.Artin

theorem zeta_product_of_prime_powers {ι : Type} [Fintype ι] (c : ι → PrimChar)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {b : ℕ} (hdeg : finrank ℚ L ≤ b)
    {B : ℕ} (h : ∀ p k : ℕ, p.Prime → B < p → 0 < k →
      (b : ℂ) * (NumberField.vonMangoldt L (p ^ k) : ℂ) =
        (finrank ℚ L : ℂ) * ((NumberField.vonMangoldt K (p ^ k) : ℂ) +
          ∑ i, artinMangoldt (c i) (p ^ k))) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s : ℂ | 0 < s.re} ∧
      (∀ s, E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
        entireZeta L s ^ b * E s =
          (s - 1) ^ (b - finrank ℚ L) *
            (entireZeta K s * ∏ i, LSeries (twist artinL (c i)) s) ^ finrank ℚ L := by
  let q := finrank ℚ L
  let vK : ℕ → ℂ := fun n => NumberField.vonMangoldt K n
  let vL : ℕ → ℂ := fun n => NumberField.vonMangoldt L n
  let v : ℕ → ℂ := vK + ∑ i, artinMangoldt (c i)
  let A : ℕ → ℂ := ∑ _ : Fin b, vL
  let D : ℕ → ℂ := ∑ _ : Fin q, v
  let e := D - A
  have hvK : vK =O[⊤] ⇑Λ := NumberField.isBigO_vonMangoldt K
  have hvL : vL =O[⊤] ⇑Λ := NumberField.isBigO_vonMangoldt L
  have hv : v =O[⊤] ⇑Λ := hvK.add (.sum fun i _ => artinMangoldt_isBigO (c i))
  have hA : A =O[⊤] ⇑Λ := .sum fun _ _ => hvL
  have hD : D =O[⊤] ⇑Λ := .sum fun _ _ => hv
  have he : e =O[⊤] ⇑Λ := hD.sub hA
  have smooth : (B + 1).smoothNumbers.indicator e = e := Set.indicator_eq_self.2 fun n hn => by
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1
      (of_not_not (mt (eq_zero_of_isBigO_vonMangoldt he) hn))
    refine Nat.mem_smoothNumbers'.2 fun r hr hd => ?_
    obtain rfl := Nat.prime_eq_prime_of_dvd_pow hr hp hd
    contrapose! hn
    have hval := h r k hp (by omega) hk
    simpa [e, D, A, v, vK, vL, q, Finset.sum_fn, nsmul_eq_mul, sub_eq_zero, mul_add] using hval.symm
  have abscissa : abscissaOfAbsConv (fun n => e n / Real.log n) ≤ (0 : ℝ) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      .div_log (smooth ▸ summable_indicator_smoothNumbers (s := y) he hy)
  refine ⟨ofLogDeriv e, .cexp <| (LSeries_differentiableOn _).mono fun s hs =>
    abscissa.trans_lt (mod_cast hs), fun _ => ofLogDeriv_ne_zero, fun s hs => ?_⟩
  have hV : ofLogDeriv v s = dedekindZeta K s * ∏ i, LSeries (twist artinL (c i)) s := by
    change ofLogDeriv (vK + ∑ i, artinMangoldt (c i)) s = _
    rw [ofLogDeriv_add hvK (.sum fun i _ => artinMangoldt_isBigO (c i)) hs,
      ofLogDeriv_sum _ (fun i => artinMangoldt_isBigO (c i)) hs]
    simp only [← artinL_ofLogDeriv _ hs]
    rw [show ofLogDeriv vK s = dedekindZeta K s from (dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs).symm]
  have hAL : ofLogDeriv A s = dedekindZeta L s ^ b := by
    change ofLogDeriv (∑ _ : Fin b, vL) s = _
    rw [ofLogDeriv_sum _ (fun _ => hvL) hs]
    rw [show ofLogDeriv vL s = dedekindZeta L s from (dedekindZeta_eq_ofLogDeriv_vonMangoldt L hs).symm]
    simp
  have hDK : ofLogDeriv D s = (dedekindZeta K s * ∏ i, LSeries (twist artinL (c i)) s) ^ q := by
    change ofLogDeriv (∑ _ : Fin q, v) s = _
    rw [ofLogDeriv_sum _ (fun _ => hv) hs, hV]
    simp
  have hprod : dedekindZeta L s ^ b * ofLogDeriv e s =
      (dedekindZeta K s * ∏ i, LSeries (twist artinL (c i)) s) ^ q := by
    rw [← hAL, ← hDK, ← ofLogDeriv_add hA he hs, show A + e = D by dsimp [e]; abel]
  rw [entireZeta_eq_sub_one_mul_dedekindZeta L hs, entireZeta_eq_sub_one_mul_dedekindZeta K hs]
  change ((s - 1) * dedekindZeta L s) ^ b * ofLogDeriv e s =
    (s - 1) ^ (b - q) * ((s - 1) * dedekindZeta K s * ∏ i, LSeries (twist artinL (c i)) s) ^ q
  rw [mul_pow, mul_assoc, hprod]
  rw [show (s - 1) * dedekindZeta K s * (∏ i, LSeries (twist artinL (c i)) s) =
      (s - 1) * (dedekindZeta K s * ∏ i, LSeries (twist artinL (c i)) s) by ring]
  rw [mul_pow (s - 1) (dedekindZeta K s * ∏ i, LSeries (twist artinL (c i)) s) q,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hdeg]

end Selberg.Artin
