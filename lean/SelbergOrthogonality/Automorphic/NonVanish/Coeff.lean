module

public import SelbergOrthogonality.Automorphic.Mult.Strict
public import SelbergOrthogonality.Automorphic.NonVanish.Landau
public import SelbergOrthogonality.Automorphic.NonVanish.Newton

@[expose] public section

noncomputable section

open Filter Topology Complex LSeries
open scoped ComplexConjugate

namespace Selberg.Automorphic

def nvCoeff (P : ParameterSystem) (N₀ : ℕ) (n : ℕ) : ℝ :=
  if IsPrimePow n ∧ N₀ ≤ n.minFac then
    Complex.normSq (powSum (P n.minFac) (n.factorization n.minFac)) / (n.factorization n.minFac : ℝ)
  else 0

theorem nvCoeff_nonneg (P : ParameterSystem) (N₀ n : ℕ) : 0 ≤ nvCoeff P N₀ n := by
  unfold nvCoeff
  split_ifs
  · exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem nvCoeff_pow (P : ParameterSystem) (N₀ : ℕ) {p : ℕ} (hp : p.Prime) (hN : N₀ ≤ p)
    {m : ℕ} (hm : m ≠ 0) :
    nvCoeff P N₀ (p ^ m) = Complex.normSq (powSum (P p) m) / (m : ℝ) := by
  have hpp : IsPrimePow (p ^ m) := hp.isPrimePow.pow hm
  have hmin : (p ^ m).minFac = p := Nat.Prime.pow_minFac hp hm
  unfold nvCoeff
  simp only [hpp, hmin, hN, and_self, ↓reduceIte, Nat.factorization_pow_self hp]

theorem nvCoeff_eq_zero (P : ParameterSystem) (N₀ : ℕ) {n : ℕ}
    (h : ∀ p, p.Prime → N₀ ≤ p → ∀ j : ℕ, p ^ (j + 1) ≠ n) : nvCoeff P N₀ n = 0 := by
  unfold nvCoeff
  split_ifs with hc
  · exfalso
    obtain ⟨hpp, hN⟩ := hc
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [Nat.Prime.pow_minFac hp hk.ne'] at hN
    exact h p hp hN (k - 1) (by rw [Nat.sub_add_cancel hk])
  · rfl

theorem nv_pow_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i j : ℕ}
    (h : p ^ (i + 1) = q ^ (j + 1)) : p = q ∧ i = j := by
  have hpq : p = q := by
    have h1 := Nat.Prime.pow_minFac hp (Nat.succ_ne_zero i)
    rw [h, Nat.Prime.pow_minFac hq (Nat.succ_ne_zero j)] at h1
    exact h1.symm
  subst hpq
  exact ⟨rfl, by simpa using Nat.pow_right_injective hp.two_le h⟩

theorem nv_hasProd_exp {ι : Type*} {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) {V : ℂ}
    (h : HasProd (fun i => ((Real.exp (R i) : ℝ) : ℂ)) V) :
    HasSum R (Real.log ‖V‖) ∧ V = ((Real.exp (Real.log ‖V‖) : ℝ) : ℂ) := by
  have hn : HasProd (fun i => Real.exp (R i)) ‖V‖ := by
    have := h.map (normHom : ℂ →*₀ ℝ) continuous_norm
    convert this using 1
    · funext i
      simp
    · rfl
  have hge : 1 ≤ ‖V‖ := by
    refine ge_of_tendsto' hn fun F => ?_
    rw [← Real.exp_sum]
    exact Real.one_le_exp (Finset.sum_nonneg fun i _ => hR i)
  have hs : HasSum R (Real.log ‖V‖) := by
    have ht := ((Real.continuousAt_log (by linarith)).tendsto).comp hn
    refine ht.congr fun F => ?_
    simp only [Function.comp_apply]
    rw [← Real.exp_sum, Real.log_exp]
  refine ⟨hs, ?_⟩
  have h2 := hs.rexp.map Complex.ofRealHom Complex.continuous_ofReal
  exact h.unique (by simpa [Function.comp_def] using h2)

theorem nv_pow_rpow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (y : ℝ) : (x ^ k) ^ y = (x ^ y) ^ k := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_comm (k : ℝ) y, Real.rpow_mul hx,
    Real.rpow_natCast]

theorem nv_local_exp (P : ParameterSystem) {p : ℕ} (hp : p.Prime)
    (hP : ∀ α ∈ P p, ‖α‖ ^ 2 ≤ p) {s : ℝ} (hs : 1 < s) :
    HasSum (fun m : ℕ => Complex.normSq (powSum (P p) m) * ((p : ℝ) ^ (-s)) ^ m / m)
      (∑' m : ℕ, Complex.normSq (powSum (P p) m) * ((p : ℝ) ^ (-s)) ^ m / m) ∧
    rankinFactor P P p s =
      ((Real.exp (∑' m : ℕ, Complex.normSq (powSum (P p) m) * ((p : ℝ) ^ (-s)) ^ m / m) : ℝ) : ℂ) := by
  obtain ⟨L, hL, he⟩ := rankinFactor_eq_exp P P p s
    fun α hα β hβ => norm_pair_lt hp.one_lt (hP α hα) (hP β hβ) (by simpa using hs)
  set r : ℕ → ℝ := fun m => Complex.normSq (powSum (P p) m) * ((p : ℝ) ^ (-s)) ^ m / m with hrdef
  have hr : (fun m : ℕ => powSum (P p) m * conj (powSum (P p) m) * ((p : ℂ) ^ (-(s : ℂ))) ^ m / m) =
      fun m => ((r m : ℝ) : ℂ) := by
    funext m
    rw [Complex.mul_conj, show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
    simp only [hrdef]
    push_cast
    ring
  rw [hr] at hL
  have hsr : Summable r := Complex.summable_ofReal.mp hL.summable
  have hLr : L = ((∑' m, r m : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact hL.tsum_eq.symm
  refine ⟨hsr.hasSum, ?_⟩
  rw [he, hLr, Complex.ofReal_exp]

theorem nv_euler (P : ParameterSystem) (N₀ : ℕ)
    (hP : ∀ p, p.Prime → N₀ ≤ p → ∀ α ∈ P p, ‖α‖ ^ 2 ≤ p) {s : ℝ} (hs : 1 < s) {V : ℂ}
    (hV : HasProd (fun p : primesFrom N₀ => rankinFactor P P p s) V) :
    LSeriesSummable (fun n => (nvCoeff P N₀ n : ℂ)) s ∧
      V = exp (LSeries (fun n => (nvCoeff P N₀ n : ℂ)) s) := by
  set r : primesFrom N₀ → ℕ → ℝ := fun p m =>
    Complex.normSq (powSum (P p) m) * (((p : ℕ) : ℝ) ^ (-s)) ^ m / m with hrdef
  have hr0 : ∀ p m, 0 ≤ r p m := fun p m =>
    div_nonneg (mul_nonneg (Complex.normSq_nonneg _)
      (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) (Nat.cast_nonneg _)
  have hloc : ∀ p : primesFrom N₀, HasSum (r p) (∑' m, r p m) ∧
      rankinFactor P P p s = ((Real.exp (∑' m, r p m) : ℝ) : ℂ) := fun p =>
    nv_local_exp P p.2.1 (hP p p.2.1 p.2.2) hs
  have hR0 : ∀ p, 0 ≤ ∑' m, r p m := fun p => tsum_nonneg (hr0 p)
  have hfun : (fun p : primesFrom N₀ => rankinFactor P P p s) =
      fun p => ((Real.exp (∑' m, r p m) : ℝ) : ℂ) := funext fun p => (hloc p).2
  rw [hfun] at hV
  obtain ⟨hRs, hVe⟩ := nv_hasProd_exp hR0 hV
  have hprod : Summable (fun pm : primesFrom N₀ × ℕ => r pm.1 pm.2) :=
    (summable_prod_of_nonneg (fun pm => hr0 pm.1 pm.2)).mpr ⟨fun p => (hloc p).1.summable,
      hRs.summable⟩
  have hsum2 : HasSum (fun pm : primesFrom N₀ × ℕ => r pm.1 pm.2) (Real.log ‖V‖) := by
    have h := hprod.hasSum
    rw [hprod.tsum_prod] at h
    convert h using 1
    exact hRs.tsum_eq.symm
  have hsum3 : HasSum (fun pj : primesFrom N₀ × ℕ => r pj.1 (pj.2 + 1)) (Real.log ‖V‖) := by
    have hinj : Function.Injective (fun pj : primesFrom N₀ × ℕ => (pj.1, pj.2 + 1)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    refine (hinj.hasSum_iff (f := fun pm : primesFrom N₀ × ℕ => r pm.1 pm.2) ?_).mpr hsum2
    rintro ⟨p, m⟩ hm
    have hm0 : m = 0 := by
      by_contra h
      exact hm ⟨(p, m - 1), by simp only [Prod.mk.injEq, true_and]; omega⟩
    subst hm0
    simp [hrdef]
  set a : ℕ → ℝ := fun n => if n = 0 then 0 else nvCoeff P N₀ n * (n : ℝ) ^ (-s) with hadef
  have hg : Function.Injective (fun pj : primesFrom N₀ × ℕ => (pj.1 : ℕ) ^ (pj.2 + 1)) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨h1, h2⟩ := nv_pow_injective p.2.1 q.2.1 h
    exact Prod.ext (Subtype.ext h1) h2
  have hcomp : (a ∘ fun pj : primesFrom N₀ × ℕ => (pj.1 : ℕ) ^ (pj.2 + 1)) =
      fun pj => r pj.1 (pj.2 + 1) := by
    funext pj
    obtain ⟨p, j⟩ := pj
    have hpos : (p : ℕ) ^ (j + 1) ≠ 0 := pow_ne_zero _ p.2.1.ne_zero
    simp only [Function.comp_apply, hadef, hpos, ↓reduceIte, hrdef]
    rw [nvCoeff_pow P N₀ p.2.1 p.2.2 (Nat.succ_ne_zero j), Nat.cast_pow,
      nv_pow_rpow (Nat.cast_nonneg _)]
    ring
  have hsa : HasSum a (Real.log ‖V‖) := by
    refine (hg.hasSum_iff (f := a) ?_).mp (by rw [hcomp]; exact hsum3)
    intro n hn
    simp only [hadef]
    split_ifs with h0
    · rfl
    · rw [nvCoeff_eq_zero P N₀ (fun p hp hN j hpj => hn ⟨(⟨p, hp, hN⟩, j), hpj⟩), zero_mul]
  have hterm : term (fun n => (nvCoeff P N₀ n : ℂ)) s = fun n => (a n : ℂ) :=
    funext fun n => nv_term_ofReal _ s n
  have hLS : LSeriesHasSum (fun n => (nvCoeff P N₀ n : ℂ)) s (Real.log ‖V‖ : ℂ) := by
    rw [LSeriesHasSum, hterm]
    exact Complex.hasSum_ofReal.mpr hsa
  refine ⟨hLS.LSeriesSummable, ?_⟩
  rw [hLS.LSeries_eq, ← Complex.ofReal_exp]
  exact hVe

theorem nv_not_summable (P : ParameterSystem) (N₀ d : ℕ) (hd : 1 ≤ d)
    (hcard : ∀ p, p.Prime → N₀ ≤ p → 1 ≤ Multiset.card (P p) ∧ Multiset.card (P p) ≤ d)
    (hprod : ∀ p, p.Prime → N₀ ≤ p → ‖(P p).prod‖ = 1) :
    ¬ LSeriesSummable (fun n => (nvCoeff P N₀ n : ℂ)) (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
  intro hS
  set y : ℝ := (d : ℝ)⁻¹ with hy
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set a : ℕ → ℝ := fun n => if n = 0 then 0 else nvCoeff P N₀ n * (n : ℝ) ^ (-y) with hadef
  have ha : Summable a := by
    have h : term (fun n => (nvCoeff P N₀ n : ℂ)) y = fun n => (a n : ℂ) :=
      funext fun n => nv_term_ofReal _ y n
    rw [LSeriesSummable, h] at hS
    exact Complex.summable_ofReal.mp hS
  have hm : ∀ p : primesFrom N₀, ∃ m, 1 ≤ m ∧ m ≤ d ∧
      (2 : ℝ)⁻¹ ^ (d + 1) < ‖powSum (P p) m‖ := by
    intro p
    obtain ⟨h1, h2⟩ := hcard p p.2.1 p.2.2
    obtain ⟨m, hm1, hm2, hm3⟩ := nv_newton h1 (hprod p p.2.1 p.2.2)
    refine ⟨m, hm1, hm2.trans h2, lt_of_le_of_lt ?_ hm3⟩
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  choose m hm1 hmd hmc using hm
  set c : ℝ := (2 : ℝ)⁻¹ ^ (d + 1) with hcdef
  have hc : 0 < c := by positivity
  have hg : Function.Injective (fun p : primesFrom N₀ => (p : ℕ) ^ m p) := by
    intro p q h
    have h' : (p : ℕ) ^ ((m p - 1) + 1) = (q : ℕ) ^ ((m q - 1) + 1) := by
      rw [Nat.sub_add_cancel (hm1 p), Nat.sub_add_cancel (hm1 q)]
      exact h
    exact Subtype.ext (nv_pow_injective p.2.1 q.2.1 h').1
  have hsg : Summable (a ∘ fun p : primesFrom N₀ => (p : ℕ) ^ m p) := ha.comp_injective hg
  have hlow : ∀ p : primesFrom N₀,
      c ^ 2 / d * ((p : ℕ) : ℝ)⁻¹ ≤ (a ∘ fun p : primesFrom N₀ => (p : ℕ) ^ m p) p := by
    intro p
    have hp0 : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.2.1.pos
    have hp1 : 1 ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.1.one_lt.le
    have hpow : (p : ℕ) ^ m p ≠ 0 := pow_ne_zero _ p.2.1.ne_zero
    have hm0 : m p ≠ 0 := by have := hm1 p; omega
    simp only [Function.comp_apply, hadef, hpow, ↓reduceIte]
    rw [nvCoeff_pow P N₀ p.2.1 p.2.2 hm0, Nat.cast_pow, nv_pow_rpow hp0.le]
    have h1 : c ^ 2 ≤ Complex.normSq (powSum (P p) (m p)) := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ hc.le (hmc p).le 2
    have h2 : (m p : ℝ) ≤ d := by exact_mod_cast hmd p
    have h2' : (0 : ℝ) < m p := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have h3 : ((p : ℕ) : ℝ)⁻¹ ≤ (((p : ℕ) : ℝ) ^ (-y)) ^ m p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      have : y * m p ≤ 1 := by
        rw [hy, inv_mul_le_iff₀ hd0, mul_one]
        exact h2
      linarith
    calc c ^ 2 / d * ((p : ℕ) : ℝ)⁻¹
        ≤ Complex.normSq (powSum (P p) (m p)) / (m p : ℝ) * ((p : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (Complex.normSq_nonneg _) h1 h2' h2)
            (inv_nonneg.mpr hp0.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3
          (div_nonneg (Complex.normSq_nonneg _) h2'.le)
  have hsp : Summable fun p : primesFrom N₀ => c ^ 2 / d * ((p : ℕ) : ℝ)⁻¹ :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (div_nonneg (sq_nonneg c) hd0.le)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) hlow hsg
  have hsp' : Summable fun p : primesFrom N₀ => ((p : ℕ) : ℝ)⁻¹ :=
    (summable_mul_left_iff (div_ne_zero (pow_ne_zero 2 hc.ne') hd0.ne')).mp hsp
  have hI : Summable ((primesFrom N₀).indicator fun n : ℕ => (1 : ℝ) / n) := by
    refine summable_subtype_iff_indicator.mp ?_
    have h : ((fun n : ℕ => (1 : ℝ) / n) ∘ Subtype.val : primesFrom N₀ → ℝ) =
        fun p : primesFrom N₀ => ((p : ℕ) : ℝ)⁻¹ := funext fun p => one_div _
    rw [h]
    exact hsp'
  have hF : Summable ((Set.Iio N₀).indicator fun n : ℕ => (1 : ℝ) / n) := by
    refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => ?_
    have : ¬ n < N₀ := by simpa using hn
    simp [Set.indicator, this]
  refine not_summable_one_div_on_primes ((hI.add hF).of_nonneg_of_le (fun n => ?_) fun n => ?_)
  · exact Set.indicator_nonneg (fun k _ => by positivity) n
  · by_cases hp : n.Prime
    · by_cases hN : N₀ ≤ n
      · have h1 : n ∈ primesFrom N₀ := ⟨hp, hN⟩
        simp only [Set.indicator_of_mem h1, Set.indicator_of_mem (show n ∈ {p | p.Prime} from hp)]
        have : 0 ≤ (Set.Iio N₀).indicator (fun n : ℕ => (1 : ℝ) / n) n :=
          Set.indicator_nonneg (fun k _ => by positivity) n
        linarith
      · have h1 : n ∈ Set.Iio N₀ := Set.mem_Iio.mpr (not_le.mp hN)
        simp only [Set.indicator_of_mem h1, Set.indicator_of_mem (show n ∈ {p | p.Prime} from hp)]
        have : 0 ≤ (primesFrom N₀).indicator (fun n : ℕ => (1 : ℝ) / n) n :=
          Set.indicator_nonneg (fun k _ => by positivity) n
        linarith
    · rw [Set.indicator_of_notMem (show n ∉ {p | p.Prime} from hp)]
      exact add_nonneg (Set.indicator_nonneg (fun k _ => by positivity) n)
        (Set.indicator_nonneg (fun k _ => by positivity) n)

end Selberg.Automorphic
