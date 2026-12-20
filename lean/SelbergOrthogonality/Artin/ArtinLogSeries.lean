module

public import SelbergOrthogonality.Artin.CubicTrace

@[expose] public section

noncomputable section
open ArithmeticFunction Asymptotics Filter

namespace Selberg.Artin

private theorem norm_cubicTrace_le (p k : ℕ) : ‖cubicTrace p k‖ ≤ 2 := by
  unfold cubicTrace
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    simp only [Function.comp_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (artinSatake_norm p a ha)
  · rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    exact_mod_cast artinSatake_card p

theorem artinMangoldt_isBigO (χ : PrimChar) : artinMangoldt χ =O[⊤] ⇑Λ := by
  refine IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
  simp only [artinMangoldt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (DirichletCharacter.norm_le_one _ _) (norm_cubicTrace_le _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)) vonMangoldt_nonneg

theorem artinL_ofLogDeriv (χ : PrimChar) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twist artinL χ) s = LSeries.ofLogDeriv (artinMangoldt χ) s := by
  let a : ℕ → ℂ := fun n => artinMangoldt χ n / Real.log n
  let f : ℕ → ℂ := LSeries.term a s
  have hf : Summable f := (LSeriesSummable_of_isBigO_vonMangoldt (artinMangoldt_isBigO χ) hs).div_log
  have hsupp : Function.support f ⊆ {n | IsPrimePow n} := by
    intro n hn
    contrapose! hn
    simp [f, a, LSeries.term, artinMangoldt, vonMangoldt_eq_zero_iff.mpr hn]
  have hpairs : HasSum (fun i : Nat.Primes × ℕ => f (i.1.val ^ (i.2 + 1))) (LSeries a s) := by
    have hsub := (hasSum_subtype_iff_of_support_subset hsupp).2 hf.hasSum
    change HasSum _ (∑' n, f n)
    convert Nat.Primes.prodNatEquiv.hasSum_iff.2 hsub using 1
    funext i
    rcases i with ⟨p, k⟩
    simp only [Function.comp_apply, Nat.Primes.coe_prodNatEquiv_apply]
  have hlocal (p : Nat.Primes) (k : ℕ) :
      f (p.val ^ (k + 1)) = ((artinSatake p).map (· ^ (k + 1))).sum *
        (χ.χ p * (p : ℂ) ^ (-s)) ^ (k + 1) / ((k : ℂ) + 1) := by
    have hp := p.prop
    have hlog : (Real.log p.val : ℂ) ≠ 0 := by exact_mod_cast hp.log_ne_zero
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    unfold f a artinMangoldt cubicTrace
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), hp.pow_minFac (Nat.succ_ne_zero k),
      hp.factorization_pow, Finsupp.single_eq_same, vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      vonMangoldt_apply_prime hp]
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, map_pow, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, mul_pow, ← Complex.cpow_nat_mul,
      ← Complex.natCast_cpow_natCast_mul]
    field_simp
    rw [Complex.cpow_neg, div_eq_mul_inv]
  have hsum : HasSum (fun p : Nat.Primes => Automorphic.psumL (artinSatake p)
      (χ.χ p * (p : ℂ) ^ (-s))) (LSeries a s) := by
    apply hpairs.prod_fiberwise
    intro p
    have hfiber := (hpairs.summable.prod_factor p).hasSum
    simpa only [hlocal, Automorphic.psumL] using hfiber
  have hprod := (Automorphic.hasProd_twist (D := 2) (fun p _ => artinSatake_card p)
    (fun p _ => artinSatake_norm p) χ hs).2
  exact hprod.unique hsum.cexp

end Selberg.Artin
