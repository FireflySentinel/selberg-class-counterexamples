module

public import SelbergOrthogonality.Artin.ArtinPrime
public import SelbergOrthogonality.Automorphic.Link

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Artin

lemma norm_chi_eq_one (χ : PrimChar) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ χ.q) : ‖χ.χ p‖ = 1 := by
  have hcop : Nat.Coprime p χ.q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpq
  have := DirichletCharacter.unit_norm_eq_one χ.χ (ZMod.unitOfCoprime p hcop)
  rwa [ZMod.coe_unitOfCoprime] at this

lemma chi_eq_zero (χ : PrimChar) {p : ℕ} (hp : p.Prime) (hpq : p ∣ χ.q) : χ.χ p = 0 := by
  refine MulChar.map_nonunit _ fun h => ?_
  have hc := (ZMod.isUnit_iff_coprime p χ.q).mp h
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hpq)

lemma norm_chi_sq (χ : PrimChar) {p : ℕ} (hp : p.Prime) :
    ‖χ.χ p‖ ^ 2 = if p ∣ χ.q then 0 else 1 := by
  split_ifs with h
  · rw [chi_eq_zero χ hp h, norm_zero]; norm_num
  · rw [norm_chi_eq_one χ hp h, one_pow]

lemma summable_ind {f : ℕ → ℝ} (hs : Summable (fun p : Nat.Primes => f p)) :
    Summable ({p : ℕ | p.Prime}.indicator f) :=
  (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime})).mp hs

lemma sum_primesTo_le_tsum {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (hs : Summable (fun p : Nat.Primes => f p))
    (x : ℝ) : ∑ p ∈ Selberg.primesTo x, f p ≤ ∑' p : Nat.Primes, f p := by
  have hsi := summable_ind hs
  have e : ∑' p : Nat.Primes, f p = ∑' k, {p : ℕ | p.Prime}.indicator f k :=
    tsum_subtype {p : ℕ | p.Prime} f
  rw [e]
  calc ∑ p ∈ Selberg.primesTo x, f p = ∑ p ∈ Selberg.primesTo x, {p : ℕ | p.Prime}.indicator f p := by
        refine sum_congr rfl fun p hp => ?_
        exact (Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from (mem_filter.mp hp).2) f).symm
    _ ≤ _ := hsi.sum_le_tsum _ fun k _ => Set.indicator_nonneg (fun k _ => hf k) k

theorem corr_sub_bound {b τ τ' : ℕ → ℝ} (χ : PrimChar) (hb : ∀ p, |b p| ≤ 2)
    (hτ' : ∀ p, |τ' p| ≤ 1)
    (hs : Summable (fun p : Nat.Primes => |τ p| / p)) (hs' : Summable (fun p : Nat.Primes => |τ' p| / p))
    {a a' : Coeff} (ha : ∀ p, p.Prime → a p = ((b p + τ p : ℝ) : ℂ))
    (ha' : ∀ p, p.Prime → a' p = ((b p + τ' p : ℝ) : ℂ)) :
    ∃ C, ∀ x, ‖corr (twist a χ) (twist a' χ) x - ((∑ p ∈ Selberg.primesTo x, b p ^ 2 / p : ℝ) : ℂ)‖
      ≤ C := by
  set K1 : ℝ := ∑ p ∈ χ.q.primeFactors, (4 : ℝ)
  set K2 : ℝ := ∑' p : Nat.Primes, (3 * |τ p| / p + 2 * |τ' p| / p)
  refine ⟨K1 + K2, fun x => ?_⟩
  have hterm : ∀ p ∈ Selberg.primesTo x, twist a χ p * conj (twist a' χ p) / (p : ℂ) =
      ((((b p + τ p) * (b p + τ' p) * ‖χ.χ p‖ ^ 2) / p : ℝ) : ℂ) := by
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    simp only [twist, ArithmeticFunction.coe_mk]
    rw [ha p hpp, ha' p hpp]
    have hc : (χ.χ p) * conj (χ.χ p) = (‖χ.χ p‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    rw [← hc]
    ring
  have hcorr : corr (twist a χ) (twist a' χ) x =
      ((∑ p ∈ Selberg.primesTo x, ((b p + τ p) * (b p + τ' p) * ‖χ.χ p‖ ^ 2) / p : ℝ) : ℂ) := by
    unfold corr
    rw [sum_congr rfl hterm]
    push_cast
    rfl
  rw [hcorr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sum_sub_distrib]
  have hsplit : ∀ p ∈ Selberg.primesTo x,
      ((b p + τ p) * (b p + τ' p) * ‖χ.χ p‖ ^ 2) / p - b p ^ 2 / p =
        b p ^ 2 * (‖χ.χ p‖ ^ 2 - 1) / p + (b p * (τ p + τ' p) + τ p * τ' p) * ‖χ.χ p‖ ^ 2 / p := by
    intro p _; ring
  rw [sum_congr rfl hsplit, sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ Selberg.primesTo x, |b p ^ 2 * (‖χ.χ p‖ ^ 2 - 1) / p|
        = ∑ p ∈ (Selberg.primesTo x).filter (· ∣ χ.q), |b p ^ 2 * (‖χ.χ p‖ ^ 2 - 1) / p| := by
          rw [sum_filter_of_ne]
          intro p hp hne
          by_contra hq
          apply hne
          rw [norm_chi_sq χ (mem_filter.mp hp).2, ite_eq_right hq]
          simp
      _ ≤ ∑ p ∈ (Selberg.primesTo x).filter (· ∣ χ.q), (4 : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
          have hpq : p ∣ χ.q := (mem_filter.mp hp).2
          rw [norm_chi_sq χ hpp, ite_eq_left hpq]
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
          have hb2 : b p ^ 2 ≤ 4 := by
            have := hb p
            nlinarith [abs_nonneg (b p), sq_abs (b p)]
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < p)]
          rw [div_le_iff₀ (by linarith)]
          have : |b p ^ 2 * (0 - 1)| = b p ^ 2 := by
            rw [zero_sub, mul_neg_one, abs_neg, abs_of_nonneg (sq_nonneg _)]
          rw [this]
          nlinarith
      _ ≤ K1 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by norm_num
          intro p hp
          have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
          rw [Nat.mem_primeFactors]
          exact ⟨hpp, (mem_filter.mp hp).2, χ.pos.ne'⟩
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ p ∈ Selberg.primesTo x,
        |(b p * (τ p + τ' p) + τ p * τ' p) * ‖χ.χ p‖ ^ 2 / p| ≤ 3 * |τ p| / p + 2 * |τ' p| / p := by
      intro p hp
      have hpp : p.Prime := (mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hχ : ‖χ.χ p‖ ^ 2 ≤ 1 := by
        rw [norm_chi_sq χ hpp]; split_ifs <;> norm_num
      have hχ0 : 0 ≤ ‖χ.χ p‖ ^ 2 := sq_nonneg _
      rw [abs_div, abs_of_pos hp0, abs_mul, abs_of_nonneg hχ0]
      have h1 : |b p * (τ p + τ' p) + τ p * τ' p| ≤ 3 * |τ p| + 2 * |τ' p| := by
        have e1 := abs_add_le (b p * (τ p + τ' p)) (τ p * τ' p)
        rw [abs_mul, abs_mul] at e1
        have e2 := abs_add_le (τ p) (τ' p)
        have hb' := hb p
        have hτ'' := hτ' p
        have : |b p| * |τ p + τ' p| ≤ 2 * (|τ p| + |τ' p|) :=
          mul_le_mul hb' e2 (abs_nonneg _) (by norm_num)
        have : |τ p| * |τ' p| ≤ |τ p| := by
          nlinarith [abs_nonneg (τ p), abs_nonneg (τ' p)]
        linarith
      rw [div_le_iff₀ hp0]
      have : 3 * |τ p| / p + 2 * |τ' p| / p = (3 * |τ p| + 2 * |τ' p|) / p := by ring
      rw [this, div_mul_cancel₀ _ hp0.ne']
      calc |b p * (τ p + τ' p) + τ p * τ' p| * ‖χ.χ p‖ ^ 2
          ≤ (3 * |τ p| + 2 * |τ' p|) * 1 :=
            mul_le_mul h1 hχ hχ0 (by positivity)
        _ = _ := mul_one _
    refine (sum_le_sum hle).trans ?_
    have hsum : Summable (fun p : Nat.Primes => 3 * |τ p| / p + 2 * |τ' p| / p) := by
      have h1 := hs.mul_left 3
      have h2 := hs'.mul_left 2
      refine (h1.add h2).congr fun p => ?_
      ring
    exact sum_primesTo_le_tsum (fun p => by positivity) hsum x

theorem sumAsymp_artin (hH : ∃ L₁ : ℂ, L₁ ≠ 0 ∧
      Tendsto (fun σ : ℝ => LSeries artinL σ) (𝓝[>] 1) (𝓝 L₁))
    {τ τ' : ℕ → ℝ} (χ : PrimChar) (hτ' : ∀ p, |τ' p| ≤ 1)
    (hs : Summable (fun p : Nat.Primes => |τ p| / p)) (hs' : Summable (fun p : Nat.Primes => |τ' p| / p))
    {a a' : Coeff} (ha : ∀ p, p.Prime → a p = ((bt p + τ p : ℝ) : ℂ))
    (ha' : ∀ p, p.Prime → a' p = ((bt p + τ' p : ℝ) : ℂ)) :
    SumAsymp (twist a χ) (twist a' χ) 1 loglog := by
  obtain ⟨C1, h1⟩ := corr_sub_bound χ abs_bt_le hτ' hs hs' ha ha'
  obtain ⟨C2, h2⟩ := artprime hH
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [h2] with x hx
  have e : corr (twist a χ) (twist a' χ) x - 1 * (loglog x : ℂ) =
      (corr (twist a χ) (twist a' χ) x - ((∑ p ∈ Selberg.primesTo x, bt p ^ 2 / p : ℝ) : ℂ)) +
        (((∑ p ∈ Selberg.primesTo x, bt p ^ 2 / p - Real.log (Real.log x) : ℝ)) : ℂ) := by
    unfold loglog
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (h1 x) ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hx

theorem summable_sq_twist {τ : ℕ → ℝ} (χ : PrimChar) (hτ : ∀ p, |τ p| ≤ 1)
    (hs : Summable (fun p : Nat.Primes => |τ p| / p)) {a : Coeff}
    (ha : ∀ p, p.Prime → a p = ((τ p : ℝ) : ℂ)) :
    Summable (fun p : Nat.Primes => ‖twist a χ p‖ ^ 2 / (p : ℝ)) := by
  refine hs.of_nonneg_of_le (fun p => by positivity) fun p => ?_
  simp only [twist, ArithmeticFunction.coe_mk]
  rw [ha p p.2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  refine div_le_div_of_nonneg_right ?_ hp0.le
  have h1 := DirichletCharacter.norm_le_one χ.χ (p : ZMod χ.q)
  have h2 := hτ p
  have h3 := abs_nonneg (τ p)
  have h4 := norm_nonneg (χ.χ p)
  calc (|τ p| * ‖χ.χ p‖) ^ 2 ≤ (|τ p| * 1) ^ 2 := by gcongr
    _ = |τ p| * |τ p| := by ring
    _ ≤ |τ p| * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = |τ p| := mul_one _

end Selberg.Artin
