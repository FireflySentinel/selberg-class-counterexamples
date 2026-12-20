module

public import SelbergOrthogonality.Artin.Assemble
public import SelbergOrthogonality.Artin.Asymp
public import SelbergOrthogonality.Automorphic.Finals

@[expose] public section

noncomputable section

open Complex Filter
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection PowerRH

lemma par_bar (j : PrimChar) : par (charsP.bar j) = par j := by
  show (parity (pbar j) == 1) = (parity j == 1)
  rw [parity_pbar]

lemma archG_mul (d L : ℕ) (i : PrimChar) (s : ℂ) :
    archG charsP par (archTwists d L) i s * 1 =
      (i.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L i s := by
  rw [mul_one, archG, dim_archTwists, lprod_archTwists]
  simp [charsP]

theorem rhGamma (P : Params) (hr : P.r < 1 / 2) {d : ℕ} {A : ℝ}
    (ha : 1 < ((d : ℝ) - 2 * P.r) * P.θ) (hA : A < ((d : ℝ) - 2 * P.r) * P.θ)
    {ι : Type} (X : Chars ι) (pr : ι → Bool) (hqb : ∀ i, X.q (X.bar i) = X.q i)
    (hpr : ∀ i, pr (X.bar i) = pr i) (hX : ∀ a : ℝ, A < a → Summable (fun i => X.q i ^ (-a)))
    {ε : ℝ} (hε : 0 < ε) (ℓ0 : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (ω : ι → ℂ), (∀ i, ‖ω i‖ = 1) →
      (∀ i, ω (X.bar i) = conj (ω i)) → ∃ Γ : GammaData P X,
        (∀ i s, Γ.G i s = archG X pr (archTwists d L) i s) ∧
        (∀ i, Γ.ω i = ω i) ∧ (∀ i t, Γ.ℓ i t = Real.log (X.q i * (L + |t|))) ∧
        (∀ i t, ℓ0 ≤ Γ.ℓ i t) ∧ Γ.η ≤ ε ∧
        ∀ i t, Γ.E i t ≤ Real.exp (2 * P.θ * (C0 * d)) *
          (2 + |t|) ^ (-(((d : ℝ) - 2 * P.r) * P.θ)) := by
  have hθ0 := P.θ_pos
  have hθ := P.θ_lt
  have hr0 := P.r_pos
  have hd : 2 ≤ d := by
    by_contra h
    have h' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have : ((d : ℝ) - 2 * P.r) * P.θ ≤ 1 * P.θ :=
      mul_le_mul_of_nonneg_right (by linarith) hθ0.le
    linarith
  filter_upwards [gammaGen P hr (D := (d : ℝ)) ha hA (C := C0 * d)
    (mul_nonneg C0_nonneg (Nat.cast_nonneg d)) X hqb hX hε ℓ0, eventually_ge_atTop 1] with L hL hL1
  intro ω hω hωb
  have hlow : ∀ i (s : ℂ), 1 / 4 ≤ s.re → s.re ≤ 3 / 4 →
      (d : ℝ) / 2 * Real.log (X.q i) + Real.log (L + |s.im|) +
        ((d : ℝ) / 2 - 1) * Real.log (2 + |s.im|) - C0 * d ≤
          (logDeriv (archG X pr (archTwists d L) i) s).re := fun i s h1 _ => by
    have h := archG_low X pr (archTwists d L) (adm_archTwists d L) (big_archTwists hd L)
      (L := (L : ℝ)) (by exact_mod_cast hL1) (by exact_mod_cast le_weightK d L) i h1
    rw [dim_archTwists] at h
    exact h
  obtain ⟨Γ, e1, e2, e3, -, e5, e6, e7⟩ := hL ω hω hωb (archG X pr (archTwists d L))
    (fun i s hs => archG_diff X pr (archTwists d L) (adm_archTwists d L) i hs)
    (fun i => archG_bar X pr (archTwists d L) hqb hpr i)
    (fun i s => archG_conj X pr (archTwists d L) (adm_archTwists d L) i s) hlow
  exact ⟨Γ, e1, e2, e3, e5, e6, e7⟩

lemma lseries_Ac_rh {d : ℕ} (hd : 5 ≤ d) (χ : PrimChar) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twist (rhTypes d hd).Ac χ) s = 1 := by
  have h := (Automorphic.hasProd_twist (D := 0) (S := fun _ => 0) (fun p _ => by simp)
    (fun p _ a ha => by simp at ha) χ hs).2
  have e : (fun p : Nat.Primes => Complex.exp (Automorphic.psumL 0 (χ.χ p * (p : ℂ) ^ (-s)))) =
      fun _ => 1 := by
    funext p
    simp [Automorphic.psumL]
  rw [e] at h
  exact h.unique hasProd_one

lemma eq_one_of_q {χ : PrimChar} (h : χ.q = 1) : χ = PrimChar.one := by
  obtain ⟨q, hq, c, hc⟩ := χ
  simp only at h
  subst h
  have : c = 1 := Subsingleton.elim _ _
  subst this
  rfl

lemma archG_mul0 (d L : ℕ) (s : ℂ) :
    archG chars0 (fun _ => par PrimChar.one) (archTwists d L) () s * 1 =
      (PrimChar.one.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L PrimChar.one s := by
  rw [mul_one, archG, dim_archTwists, lprod_archTwists]
  simp [chars0, PrimChar.one]

def RHData (d L : ℕ) (X : PrimChar → Prop) (F : Coeff) (α : ℕ → Fin d → ℂ) : Prop :=
  IsEntire F ∧ HasDegree F d ∧ RealCoeff F ∧ UnitEuler d F α ∧
    ∀ χ : PrimChar, X χ → IsEntire (twist F χ) ∧
      Summable (fun p : Nat.Primes => ‖twist F χ p‖ ^ 2 / (p : ℝ)) ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ F Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ ∧
        ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0

theorem rhConclusion_of_data (h : RankinSelbergInput) {d L : ℕ} (hd : 1 ≤ d)
    {X : PrimChar → Prop} (hX : X PrimChar.one) {F : Coeff} {α : ℕ → Fin d → ℂ}
    (hD : RHData d L X F α) (hP : ∀ χ, X χ → PrimitiveFunction (twist F χ)) :
    RHConclusion d L X := by
  obtain ⟨hE, hG, hR, hU, hT⟩ := hD
  have hP1 := hP _ hX
  rw [twist_trivial] at hP1
  exact Automorphic.rhConclusion_of h hd hX hP1 hE hG hR hU fun χ hχ => ⟨hP χ hχ, hT χ hχ⟩

lemma Fc_prime_rh {d : ℕ} (hd : 5 ≤ d) (τ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    (rhTypes d hd).Fc τ p = ((τ p : ℝ) : ℂ) := by
  rw [Types.Fc_prime _ τ hp]
  simp [Types.bpow, rhTypes]

theorem rhData_of {d L : ℕ} (hd : 5 ≤ d) {X : PrimChar → Prop} (hX : X PrimChar.one)
    {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) (hτs : Summable (fun p : Nat.Primes => |τ p| / (p : ℝ)))
    (h : ∀ χ : PrimChar, X χ → IsEntire (twist ((rhTypes d hd).Fc τ) χ) ∧
      HasDegree (twist ((rhTypes d hd).Fc τ) χ) d ∧
      ∃ Λ : ℂ → ℂ, TwistCompletion d L χ ((rhTypes d hd).Fc τ) Λ ∧ FiniteOrder Λ ∧
        BoundedStrips Λ ∧ ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0) :
    RHData d L X ((rhTypes d hd).Fc τ) ((rhTypes d hd).alp τ) := by
  obtain ⟨hE1, hD1, -⟩ := h _ hX
  rw [twist_trivial] at hE1 hD1
  refine ⟨hE1, hD1, fun n => Types.Fc_real _ τ n, Types.unitEuler_Fc _ hτ, fun χ hχ => ?_⟩
  obtain ⟨hE, -, hΛ⟩ := h χ hχ
  exact ⟨hE, summable_sq_twist χ (fun p => (hτ p).le) hτs fun p hp => Fc_prime_rh hd τ hp, hΛ⟩

end Selberg.Artin
