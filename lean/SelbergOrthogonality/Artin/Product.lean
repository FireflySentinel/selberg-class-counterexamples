module

public import SelbergOrthogonality.Artin.LocalArtin
public import SelbergOrthogonality.Artin.Euler
public import SelbergOrthogonality.Automorphic.LocalEuler
public import SelbergOrthogonality.Automorphic.LocalRep
public import SelbergOrthogonality.Automorphic.Laws
public import SelbergOrthogonality.Reflection.Main

@[expose] public section

noncomputable section

open Polynomial PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin

namespace Types

variable {d : ℕ} (T : Types d)

def sat (τ : ℕ → ℝ) (p : ℕ) : Multiset ℂ := (T.Q p (τ p)).roots.map Inv.inv

def Fc (τ : ℕ → ℝ) : Coeff := eulerCoeff fun p => LParam.localFactor (T.sat τ p)

def Ac : Coeff := eulerCoeff fun p => LParam.localFactor (T.B p)

theorem card_sat (τ : ℕ → ℝ) (p : ℕ) : Multiset.card (T.sat τ p) = d := by
  rw [sat, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, T.natDegree_Q]

theorem norm_sat {τ : ℕ → ℝ} {p : ℕ} (hτ : |τ p| < 1) : ∀ a ∈ T.sat τ p, ‖a‖ = 1 := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
  have hU := T.unitPoly_Q p hτ
  rw [norm_inv, hU.unit_root r ((mem_roots hU.ne_zero).mp hr), inv_one]

theorem conj_sat (τ : ℕ → ℝ) (p : ℕ) : (T.sat τ p).map (starRingEnd ℂ) = T.sat τ p := by
  rw [sat, Multiset.map_map]
  have e : (starRingEnd ℂ) ∘ Inv.inv = Inv.inv ∘ (starRingEnd ℂ) := by
    funext z; simp [map_inv₀]
  rw [e, ← Multiset.map_map, T.Q_roots_conj]

theorem prod_sat (τ : ℕ → ℝ) (p : ℕ) : (T.sat τ p).prod = 1 := by
  rw [sat, Q, prod_recip_bQ (by have := T.n_ge p; omega) (ε_cases d), List.length_cons, ε,
    ← add_assoc, T.n_add p, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem nodup_sat {τ : ℕ → ℝ} {p : ℕ} (hτ : |τ p| < 1) : (T.sat τ p).Nodup :=
  (bQ_roots_nodup (by have := T.n_ge p; omega) (ε_cases d) (T.W_norm p hτ)).map inv_injective

theorem psum_sat (τ : ℕ → ℝ) (p k : ℕ) : ((T.sat τ p).map (· ^ k)).sum = T.S p k (τ p) := by
  rw [sat, Multiset.map_map]
  rfl

theorem localUnitParams {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) :
    Automorphic.LocalUnitParams d (T.sat τ) :=
  fun p _ => ⟨T.card_sat τ p, T.norm_sat (hτ p), T.conj_sat τ p, T.prod_sat τ p⟩

def alp (τ : ℕ → ℝ) (p : ℕ) (j : Fin d) : ℂ :=
  (T.sat τ p).toList.get (Fin.cast (by rw [Multiset.length_toList, T.card_sat]) j)

theorem map_alp (τ : ℕ → ℝ) (p : ℕ) : Finset.univ.val.map (T.alp τ p) = T.sat τ p := by
  have h : (T.sat τ p).toList.length = d := by rw [Multiset.length_toList, T.card_sat]
  rw [Fin.univ_val_map]
  have e : List.ofFn (T.alp τ p) = (T.sat τ p).toList := by
    rw [List.ofFn_congr h.symm]
    exact List.ofFn_get _
  rw [e, Multiset.coe_toList]

theorem unitEuler_Fc {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) : UnitEuler d (T.Fc τ) (T.alp τ) := by
  refine ⟨fun p _ => ⟨fun j => T.norm_sat (hτ p) _ ?_, fun i j hij => ?_⟩, ?_⟩
  · rw [← Multiset.mem_toList]
    exact List.get_mem _ _
  · have hn : (T.sat τ p).toList.Nodup := by
      rw [← Multiset.coe_nodup, Multiset.coe_toList]
      exact T.nodup_sat (hτ p)
    have := (List.Nodup.get_inj_iff hn).mp hij
    exact Fin.cast_injective _ this
  · unfold Fc
    congr 1
    funext p
    rw [unitFactor, LParam.localFactor, ← T.map_alp τ p, Multiset.map_map]
    rfl

theorem Fc_prime (τ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : T.Fc τ p = τ p + T.bpow p 1 := by
  rw [Fc, Automorphic.eulerCoeff_localFactor_prime _ hp]
  have h := T.psum_sat τ p 1
  simp only [pow_one, Multiset.map_id'] at h
  rw [h, T.S_low p hp _ le_rfl (by norm_num), pow_one]

theorem Fc_real (τ : ℕ → ℝ) (n : ℕ) : (T.Fc τ n).im = 0 := by
  have h : ∀ p, ∀ j, (coeff j (LParam.localFactor (T.sat τ p))).im = 0 := by
    intro p j
    have := Automorphic.coeff_localFactor_conj (T.sat τ p) j
    rw [T.conj_sat] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  rw [Fc]
  by_cases hn : n = 0
  · subst hn; simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn, Finsupp.prod]
  induction n.factorization.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Complex.mul_im, ih, h, zero_mul, mul_zero, add_zero]

theorem B_norm_le (p : ℕ) : ∀ a ∈ T.B p, ‖a‖ ≤ 1 := T.B_norm p

theorem s_eq (P : Reflection.Params) (hts : P.ts ≤ 1 / 2) (hCL : T.CLval ≤ P.CL) (p : Nat.Primes)
    (k : ℕ) (t : ℝ) :
    (((T.local' P hts hCL).s p k t : ℝ) : ℂ) = T.S p k t - T.bpow p k := by
  show (((T.S p k t).re - (T.bpow p k).re : ℝ) : ℂ) = _
  apply Complex.ext <;> simp [T.S_real, T.bpow_real]

theorem exp_psumL_sat (P : Reflection.Params) (hts : P.ts ≤ 1 / 2) (hCL : T.CLval ≤ P.CL)
    (τ : ℕ → ℝ) (p : Nat.Primes) (hτ : |τ p| < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (Automorphic.psumL (T.sat τ p) w) =
      Complex.exp (Automorphic.psumL (T.B p) w) * Reflection.Lfac (T.local' P hts hCL) p (τ p) w := by
  have h1 := Automorphic.hasSum_psumL (fun a ha => (T.norm_sat hτ a ha).le) hw
  have h2 := Automorphic.hasSum_psumL (T.B_norm_le p) hw
  have h3 := h1.sub h2
  have e : (fun k : ℕ => ((T.sat τ p).map (· ^ (k + 1))).sum * w ^ (k + 1) / ((k : ℂ) + 1) -
      ((T.B p).map (· ^ (k + 1))).sum * w ^ (k + 1) / ((k : ℂ) + 1)) =
      fun k : ℕ => (((T.local' P hts hCL).s p (k + 1) (τ p) : ℝ) : ℂ) * w ^ (k + 1) / ((k : ℂ) + 1) := by
    funext k
    rw [T.s_eq, T.psum_sat]
    simp only [bpow]
    ring
  rw [e] at h3
  rw [Reflection.Lfac, h3.tsum_eq, Automorphic.psumL, Automorphic.psumL, h1.tsum_eq, h2.tsum_eq,
    ← Complex.exp_add]
  congr 1
  ring

theorem lseries_split (P : Reflection.Params) (hts : P.ts ≤ 1 / 2) (hCL : T.CLval ≤ P.CL)
    {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) (χ : PrimChar) {s : ℂ} (hs : 1 < s.re) {Fs : ℂ}
    (hF : HasProd (fun p : Nat.Primes =>
      Reflection.Lfac (T.local' P hts hCL) p (τ p) (χ.χ p * (p : ℂ) ^ (-s))) Fs) :
    LSeries (twist (T.Fc τ) χ) s = LSeries (twist T.Ac χ) s * Fs := by
  have hA := (Automorphic.hasProd_twist (D := d) (fun p _ => (T.card_sat τ p).le)
    (fun p _ a ha => (T.norm_sat (hτ p) a ha).le) χ hs).2
  have hB := (Automorphic.hasProd_twist (D := 2) (fun p _ => T.B_card p)
    (fun p _ => T.B_norm_le p) χ hs).2
  have hm := hB.mul hF
  have hfun : (fun p : Nat.Primes => Complex.exp (Automorphic.psumL (T.sat τ p)
      (χ.χ p * (p : ℂ) ^ (-s)))) = fun p : Nat.Primes =>
      Complex.exp (Automorphic.psumL (T.B p) (χ.χ p * (p : ℂ) ^ (-s))) *
        Reflection.Lfac (T.local' P hts hCL) p (τ p) (χ.χ p * (p : ℂ) ^ (-s)) := by
    funext p
    have hw : ‖χ.χ p * (p : ℂ) ^ (-s)‖ < 1 :=
      Automorphic.norm_mul_lt (DirichletCharacter.norm_le_one _ _)
        (Automorphic.norm_prime_cpow_lt p.2 (by linarith))
    exact T.exp_psumL_sat P hts hCL τ p (hτ p) hw
  unfold Fc at hA ⊢
  unfold Ac at hB ⊢
  rw [hfun] at hA
  exact hA.unique hm

end Types

end Selberg.Artin
