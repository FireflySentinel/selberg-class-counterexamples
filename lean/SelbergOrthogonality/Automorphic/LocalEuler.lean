module

public import SelbergOrthogonality.Automorphic.LocalFactor
public import SelbergOrthogonality.Boundary.Growth
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.Automorphic

open Selberg

def psumL (S : Multiset ℂ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, (S.map (· ^ (k + 1))).sum * w ^ (k + 1) / ((k : ℂ) + 1)

theorem norm_mul_lt {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ < 1) : ‖a * w‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hw

theorem hasSum_psumL {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (S.map (· ^ (k + 1))).sum * w ^ (k + 1) / ((k : ℂ) + 1))
      (S.map fun a => -Complex.log (1 - a * w)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have h1 := Complex.hasSum_taylorSeries_neg_log' (norm_mul_lt (hS a (Multiset.mem_cons_self _ _)) hw)
    have h2 := ih fun b hb => hS b (Multiset.mem_cons_of_mem hb)
    have := h1.add h2
    simp only [Multiset.map_cons, Multiset.sum_cons]
    convert this using 1
    funext k
    ring

theorem exp_sum_neg_log {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (S.map fun a => -Complex.log (1 - a * w)).sum =
      (S.map fun a => (1 - a * w)⁻¹).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.exp_add, Multiset.map_cons,
      Multiset.prod_cons, ih fun b hb => hS b (Multiset.mem_cons_of_mem hb)]
    congr 1
    have hne : 1 - a * w ≠ 0 := by
      intro h
      have h1 := norm_mul_lt (hS a (Multiset.mem_cons_self _ _)) hw
      rw [← sub_eq_zero.mp h] at h1
      simp at h1
    rw [Complex.exp_neg, Complex.exp_log hne]

theorem exp_psumL {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (psumL S w) = (S.map fun a => (1 - a * w)⁻¹).prod := by
  rw [psumL, (hasSum_psumL hS hw).tsum_eq, exp_sum_neg_log hS hw]

theorem hasSum_localFactor {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun e => ‖coeff e (LParam.localFactor S) * w ^ e‖) ∧
      HasSum (fun e => coeff e (LParam.localFactor S) * w ^ e)
        (S.map fun a => (1 - a * w)⁻¹).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [localFactor_eq]
    simp only [Multiset.map_zero, Multiset.prod_zero]
    have e : (fun e => coeff e (1 : PowerSeries ℂ) * w ^ e) = fun e => if e = 0 then 1 else 0 := by
      funext e
      rcases e with _ | e <;> simp [coeff_one]
    rw [e]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun e he => ?_, hasSum_ite_eq 0 1⟩
    rw [Finset.mem_singleton] at he
    simp [he]
  | cons a S ih =>
    obtain ⟨hsum, hval⟩ := ih fun b hb => hS b (Multiset.mem_cons_of_mem hb)
    have ha := norm_mul_lt (hS a (Multiset.mem_cons_self _ _)) hw
    set f : ℕ → ℂ := fun e => coeff e (geomS a) * w ^ e
    set g : ℕ → ℂ := fun e => coeff e (LParam.localFactor S) * w ^ e
    have ef : f = fun e => (a * w) ^ e := by
      funext e
      simp only [f, geomS, coeff_mk, mul_pow]
    have hf : Summable fun e => ‖f e‖ := by
      rw [ef]
      simp only [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) ha
    have hfv : HasSum f (1 - a * w)⁻¹ := by
      rw [ef]
      exact hasSum_geometric_of_norm_lt_one ha
    have e1 : ∀ e, coeff e (LParam.localFactor (a ::ₘ S)) * w ^ e =
        ∑ kl ∈ antidiagonal e, f kl.1 * g kl.2 := by
      intro e
      rw [localFactor_eq, Multiset.map_cons, Multiset.prod_cons, ← localFactor_eq, coeff_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [← HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
      simp only [f, g]
      ring
    have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hsum
    refine ⟨hs.congr fun e => by rw [e1 e], ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ← hfv.tsum_eq, ← hval.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hsum]
    convert hs.of_norm.hasSum using 1
    funext e
    exact e1 e

theorem localValue_localFactor {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Boundary.localValue (fun e => coeff e (LParam.localFactor S)) w = Complex.exp (psumL S w) := by
  rw [exp_psumL hS hw, Boundary.localValue, (hasSum_localFactor hS hw).2.tsum_eq]

theorem localFactor_map_mul (S : Multiset ℂ) (c : ℂ) :
    LParam.localFactor (S.map (· * c)) = rescale c (LParam.localFactor S) := by
  rw [localFactor_eq, localFactor_eq, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  ext n
  simp [geomS, coeff_rescale, mul_pow, mul_comm]

theorem norm_coeff_localFactor_le {S : Multiset ℂ} (hS : ∀ a ∈ S, ‖a‖ ≤ 1) (e : ℕ) :
    ‖coeff e (LParam.localFactor S)‖ ≤ ((e : ℝ) + 1) ^ Multiset.card S := by
  induction S using Multiset.induction_on generalizing e with
  | empty =>
    rw [localFactor_eq]
    rcases e with _ | e <;> simp [coeff_one]
  | cons a S ih =>
    have ih' := ih (fun b hb => hS b (Multiset.mem_cons_of_mem hb))
    have ha := hS a (Multiset.mem_cons_self _ _)
    rw [localFactor_eq, Multiset.map_cons, Multiset.prod_cons, ← localFactor_eq, coeff_mul,
      Multiset.card_cons, pow_succ, mul_comm]
    calc ‖∑ kl ∈ antidiagonal e, coeff kl.1 (geomS a) * coeff kl.2 (LParam.localFactor S)‖
        ≤ ∑ kl ∈ antidiagonal e, ‖coeff kl.1 (geomS a) * coeff kl.2 (LParam.localFactor S)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _kl ∈ antidiagonal e, ((e : ℝ) + 1) ^ Multiset.card S := by
          refine Finset.sum_le_sum fun kl hkl => ?_
          have hk := HasAntidiagonal.mem_antidiagonal.mp hkl
          rw [norm_mul]
          have h1 : ‖coeff kl.1 (geomS a)‖ ≤ 1 := by
            simp only [geomS, coeff_mk, norm_pow]
            exact pow_le_one₀ (norm_nonneg _) ha
          have h2 : ((kl.2 : ℝ) + 1) ^ Multiset.card S ≤ ((e : ℝ) + 1) ^ Multiset.card S := by
            gcongr
            exact_mod_cast (show kl.2 ≤ e by omega)
          calc ‖coeff kl.1 (geomS a)‖ * ‖coeff kl.2 (LParam.localFactor S)‖
              ≤ 1 * ((kl.2 : ℝ) + 1) ^ Multiset.card S :=
                mul_le_mul h1 (ih' kl.2) (norm_nonneg _) zero_le_one
            _ ≤ _ := by rw [one_mul]; exact h2
      _ = ((e : ℝ) + 1) * ((e : ℝ) + 1) ^ Multiset.card S := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring

theorem twist_localFactor (S : ℕ → Multiset ℂ) (χ : PrimChar) :
    twist (eulerCoeff fun p => LParam.localFactor (S p)) χ =
      eulerCoeff fun p => LParam.localFactor ((S p).map (· * χ.χ p)) := by
  ext n
  show eulerCoeff _ n * χ.χ n = eulerCoeff _ n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eulerCoeff]
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn, Boundary.eulerCoeff_apply_of_ne_zero _ hn]
  simp only [localFactor_map_mul, coeff_rescale]
  rw [Finsupp.prod_mul, mul_comm]
  congr 1
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Nat.cast_finsuppProd, map_finsuppProd]
  simp only [Nat.cast_pow, map_pow]

theorem norm_prime_cpow_lt {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa using hs)

theorem psumL_map_mul (S : Multiset ℂ) (c w : ℂ) : psumL (S.map (· * c)) w = psumL S (c * w) := by
  unfold psumL
  congr 1
  funext k
  rw [Multiset.map_map]
  simp only [Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_right]
  ring

theorem hasProd_twist {D : ℕ} {S : ℕ → Multiset ℂ} (hc : ∀ p, p.Prime → Multiset.card (S p) ≤ D)
    (hS : ∀ p, p.Prime → ∀ a ∈ S p, ‖a‖ ≤ 1) (χ : PrimChar) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twist (eulerCoeff fun p => LParam.localFactor (S p)) χ) s ∧
      HasProd (fun p : Nat.Primes => Complex.exp (psumL (S p) (χ.χ p * (p : ℂ) ^ (-s))))
        (LSeries (twist (eulerCoeff fun p => LParam.localFactor (S p)) χ) s) := by
  rw [twist_localFactor]
  have hS' : ∀ p, p.Prime → ∀ a ∈ (S p).map (· * χ.χ p), ‖a‖ ≤ 1 := by
    intro p hp a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    rw [norm_mul]
    simpa using mul_le_mul (hS p hp b hb) (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      zero_le_one
  have hg : ∀ p : ℕ, p.Prime →
      Boundary.CoeffGrowth D (fun e => coeff e (LParam.localFactor ((S p).map (· * χ.χ p)))) := by
    intro p hp
    refine ⟨(localFactor_coeff _).1, fun e => (norm_coeff_localFactor_le (hS' p hp) e).trans ?_⟩
    have : Multiset.card ((S p).map (· * χ.χ p)) ≤ D := by simpa using hc p hp
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) this
  have hsum := Boundary.lseriesSummable_of_growth hg hs
  refine ⟨hsum, ?_⟩
  have h := Boundary.eulerProduct_hasProd_lseries (fun p _ => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (localFactor_coeff _).1) hsum
  convert h using 1
  funext p
  rw [localValue_localFactor (hS' p p.2) (norm_prime_cpow_lt p.2 (by linarith)), psumL_map_mul]

end Selberg.Automorphic
