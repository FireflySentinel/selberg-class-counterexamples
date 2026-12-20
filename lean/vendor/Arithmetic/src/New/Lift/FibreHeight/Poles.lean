module

public import New.Model.Adelic.Pencil.Capacity

@[expose] public section

open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal House

noncomputable section

variable {K P : Type} [Field K] [NumberField K] [Fintype P]

structure PoleDiscs (π : P → OnePoint (𝓞 K)) (r : P → ℝ≥0) where
  numerator : P → (𝓞 K)[X,Y]
  disc : P → (𝓞 K)[X,Y] →ₐ[𝓞 K] (𝓞 K)⟦X⟧
  injective : π.Injective
  pos v : 0 < r v
  isHomogeneous_numerator v : (numerator v).IsHomogeneous (Fintype.card P)
  valueAt_numerator_ne_zero v : valueAt (π v) (numerator v) ≠ 0
  constantCoeff_disc_X w i : constantCoeff (disc w (.X i)) = valueAt (π w) (.X i)
  exists_sizeLE_disc w F : ∃ a, SizeLE (r w) (disc w F) a
  exists_sizeLE v w : ∃ χ, SizeLE (r w) χ (r w / r v) ∧
    disc w (numerator v) * X = disc w (∏ u, localParameter (π u)) * χ

namespace PoleDiscs

variable {π : P → OnePoint (𝓞 K)} {r : P → ℝ≥0} (Λ : PoleDiscs π r) {c : ℕ}

open scoped Classical

local notation "l" v:max => localParameter (π v)
local notation "L" v:max => ∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w)
local notation "E" c:max => Fintype.card P * c

theorem constantCoeff_disc (w F) : constantCoeff (Λ.disc w F) = valueAt (π w) F := by
  induction F using MvPolynomial.induction_on <;> simp [*, Λ.constantCoeff_disc_X]

variable (c) in

def principalPart : P × Fin c → (𝓞 K)[X,Y]
  | (v, j) => (L v) * Λ.numerator v ^ j.1 * (∏ w, l w) ^ j.rev.1

local notation "B" c:max => Matrix.mapAlgebraMap K (coeffMatrix (E c) (Λ.principalPart c))

theorem isSection_principalPart (k) : IsSection (E c) (Λ.principalPart c k) := by
  obtain ⟨v, j⟩ := k
  have product (I : Finset P) : (∏ w ∈ I, l w).IsHomogeneous #I := by
    simpa using isHomogeneous_prod_localParameter π 1 I
  have degree := calc #{v}ᶜ + Fintype.card P * j + Fintype.card P * j.rev + #{v}
    _ = Fintype.card P * (j + j.rev + 1) := by linarith [card_compl_add_card {v}]
    _ = E c := by grind
  exact ⟨_, degree, ((product _).mul ((Λ.isHomogeneous_numerator v).pow j)).mul ((product _).pow _)⟩

variable (c) in

theorem exists_inverse_coeffMatrix : ∃ A : Matrix (P × Fin c) (Fin (E c)) K, (B c) * A = 1 := by
  have exact : ∀ k : P × Fin c, ∃ G,
      Λ.principalPart c k = l k.1 ^ k.2.rev.1 * G ∧ valueAt (π k.1) G ≠ 0 := by
    refine fun (v, j) => ⟨(L v) * Λ.numerator v ^ j.1 * (L v) ^ j.rev.1, ?_, ?_⟩
    · rw [principalPart, Fintype.prod_eq_mul_prod_compl v]
      ring
    · simp [prod_eq_zero_iff, Λ.injective.eq_iff, Λ.valueAt_numerator_ne_zero]
  have higher : ∀ i k : P × Fin c, k ≠ i → i.2.rev.1 ≤ k.2.rev.1 →
      l i.1 ^ (i.2.rev.1 + 1) ∣ Λ.principalPart c k := by
    rintro ⟨v, i⟩ ⟨u, j⟩ ne le
    have power {n} (le : n ≤ j.rev.1) : l v ^ n ∣ (∏ w, l w) ^ j.rev.1 :=
      pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem _ (mem_univ _)) le
    obtain rfl | other := eq_or_ne v u
    ·
      exact (power (by grind)).mul_left _
    ·
      have lagrange : l v ∣ L u := dvd_prod_of_mem _ (by simpa)
      exact pow_succ' (l v) _ ▸ mul_dvd_mul (lagrange.mul_right _) (power le)
  obtain ⟨J, ne⟩ : ∃ J : Matrix (P × Fin c) (Fin (E c)) (𝓞 K),
      (J * coeffMatrix (E c) (Λ.principalPart c)).det ≠ 0 :=
    ⟨_, formRows_mul_coeffMatrix _ Λ.isSection_principalPart ▸ det_jets_ne_zero exact higher⟩
  have unit : IsUnit (J.mapAlgebraMap K * B c) := by
    simpa [← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
  obtain ⟨A, inverse⟩ := unit.exists_left_inv
  use A * J.mapAlgebraMap K
  rwa [Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp), Matrix.mul_assoc]

theorem exists_isSmallOnDisc : letI s (v) := Real.log (r v)
    ∃ b : ℝ, ∀ c w, ∃ g, IsSmallOnDisc (Λ.principalPart c) ((π w).map (algebraMap _ K)) (r w)
      (fun k => b - (k.2 + 1 / 2) * s k.1 + (c - 1 / 2) * s w) g := by
  let s (v) := Real.log (r v)
  choose a lagrange_le using fun v w => Λ.exists_sizeLE_disc w (L v)
  obtain ⟨b, le_b⟩ := Finite.exists_le fun (v, w) => Real.log (a v w) + (s v - s w) / 2
  refine ⟨b, fun c w => ?_⟩
  let ε := Λ.disc w
  obtain ⟨t, param⟩ : X ∣ ε (l w) := X_dvd_iff.2 (by simp [ε, Λ.constantCoeff_disc])
  let V := t * ε (L w)
  have denominator : ε (∏ u, l u) = X * V := by
    rw [Fintype.prod_eq_mul_prod_compl w, map_mul, param, mul_assoc]
  choose χ χ_le quotient using (Λ.exists_sizeLE · w)
  have numerator (v) : ε (Λ.numerator v) = V * χ v :=
    mul_right_cancel₀ X_ne_zero (by linear_combination quotient v + χ v * denominator)
  have pole : constantCoeff (V * χ w) ≠ 0 := by
    simpa only [← numerator, ε, Λ.constantCoeff_disc] using Λ.valueAt_numerator_ne_zero w
  obtain ⟨hV, ht⟩ : constantCoeff V ≠ 0 ∧ constantCoeff t ≠ 0 := by grind
  have units : constantCoeff (V ^ (c - 1) * ε (localUnit (π w))) ≠ 0 := by
    simp [hV, ε, Λ.constantCoeff_disc]
  let g : P × Fin c → _ := fun (v, j) => ε (L v) * χ v ^ j.1 * X ^ j.rev.1
  have expand : ∀ k, ε (Λ.principalPart c k) = V ^ (c - 1) * g k := fun (v, j) => by
    simp only [principalPart, map_mul, map_pow, numerator, denominator,
      show c - 1 = j + j.rev by grind]
    ring
  let f := algebraMap (𝓞 K) K
  let x (i) := (ε (.X i)).map f
  have restrict (F : (𝓞 K)[X,Y]) : F.aeval x = (ε F).map f := by
    induction F using MvPolynomial.induction_on <;>
      simp [*, x, f, IsScalarTower.algebraMap_apply (𝓞 K) K K⟦X⟧]
  have forms : (localParameter ((π w).map f)).aeval x = (ε (l w)).map f ∧
      (localUnit ((π w).map f)).aeval x = (ε (localUnit (π w))).map f := by
    cases π w <;> simp [localParameter, localUnit, x]
  refine ⟨g, Λ.pos w, ?disc, fun (v, j) => ?_⟩
  case disc =>
    refine ⟨x, (V ^ (c - 1)).map f, ?_, ?_, fun k => by rw [restrict, expand, map_mul]⟩
    · have simple : constantCoeff (t.map f) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ht
      exact forms.1 ▸ order_eq_nat.2 (by simp [param, coeff_one_mul, simple])
    · rw [forms.2, ← map_mul]
      exact RingOfIntegers.coe_ne_zero_iff.2 units
  have radius_eq (v) : (r v : ℝ) = Real.exp (s v) := (Real.exp_log (Λ.pos v)).symm
  have orders : (j + j.rev + 1 : ℝ) = c := mod_cast by grind
  refine (((lagrange_le v w).mul ((χ_le v).pow j)).mul ((sizeLE_X _).pow j.rev)).mono ?_
  calc a v w * (r w / r v) ^ j.1 * r w ^ j.rev.1
    _ ≤ Real.exp (Real.log (a v w)) * (r w / r v) ^ j.1 * r w ^ j.rev.1 := by
        grw [← Real.le_exp_log]
    _ = Real.exp (Real.log (a v w) + j * (s w - s v) + j.rev * s w) := by
        simp only [radius_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_sub]
    _ ≤ Real.exp (b - (j + 1 / 2) * s v + (c - 1 / 2) * s w) :=
        Real.exp_le_exp.2 (by linear_combination le_b (v, w) + s w * orders)

theorem exists_sizeLE_localUnit_div_localParameter {p q : OnePoint (𝓞 K)} (ne : p ≠ q) {H : ℝ}
    (one_le : 1 ≤ H) (hp : ‖p.elim 0 id‖ ≤ H) (hq : ‖q.elim 0 id‖ ≤ H) {r}
    {y t : (𝓞 K)⟦X⟧} (y_le : SizeLE r y (2 * H)⁻¹) (zero : constantCoeff y = 0)
    (t_eq : t = C (valueAt q (localParameter p)) * y) :
    letI disc (F) := (localExpansion q F).aeval t
    ∃ χ, SizeLE r χ 1 ∧ t * disc (localUnit p) = disc (localParameter p) * χ := by
  have small {c : 𝓞 K} (le : ‖c‖ ≤ H) : SizeLE r (C c * y) 2⁻¹ :=
    ((sizeLE_C c).mul y_le).mono (by grw [le]; simp [field])
  have half : SizeLE r y 2⁻¹ := by simpa using small (norm_one.trans_le one_le)
  subst t_eq
  cases p <;> cases q
  case infty.infty => exact absurd rfl ne
  case infty.coe q =>
    exact ⟨_, ((half.mul half).add (small hq)).mono (by norm_num),
      by simp [localParameter, localUnit, mul_add, mul_comm]⟩
  case coe.infty p =>
    obtain ⟨χ, χ_le, eq⟩ :=
      (half.mul half).exists_div_one_sub (small hp) (by simp [zero]) two_inv_lt_one
    exact ⟨χ, χ_le.mono (by norm_num), by simpa [localParameter, localUnit] using eq.symm⟩
  case coe.coe p q =>
    obtain ⟨χ, χ_le, eq⟩ := half.exists_div_one_sub half.neg (by simp [zero]) two_inv_lt_one
    refine ⟨χ, χ_le.mono (by norm_num), ?_⟩
    simp [localParameter, localUnit]
    linear_combination (C p - C q) * eq

theorem nonempty_of_injective (injective : π.Injective) {H : ℝ≥0} (one_le : 1 ≤ H)
    (le : ∀ v, ‖(π v).elim 0 id‖ ≤ H) :
    Nonempty (PoleDiscs π fun _ => ((2 * H) ^ Fintype.card P ^ 2)⁻¹) := by
  let unit (v) := localUnit (π v)
  let δ (p : P × P) := valueAt (π p.2) (l p.1)
  let n := ∏ p ∈ univ.offDiag, δ p
  have n_ne : n ≠ 0 := prod_ne_zero_iff.2 fun (v, w) => by simpa [δ, injective.eq_iff] using Ne.symm
  let disc (w) := (Polynomial.aeval (C n * X)).comp (localExpansion (π w))
  set G := 2 * H
  set r := (G ^ Fintype.card P ^ 2)⁻¹
  have one_le_G : (1 : ℝ) ≤ G := mod_cast one_le_mul_of_one_le_of_one_le one_le_two one_le
  have δ_le : ∀ p, ‖δ p‖ ≤ G := fun (v, w) => by
    have sub_le := (norm_sub_le ..).trans (add_le_add (le w) (le v))
    cases hv : π v <;> cases hw : π w <;> simp_all [δ, G, localParameter, two_mul]
  have bounds (v w) : ∃ χ, SizeLE r χ 1 ∧ C n * X * disc w (unit v) = disc w (l v) * χ := by
    obtain rfl | ne := eq_or_ne v w
    ·
      exact ⟨1, sizeLE_one, by simp [disc, unit]⟩
    have mem : (v, w) ∈ univ.offDiag := by simpa
    let I := univ.offDiag.erase (v, w)
    have card_le : #I + 1 ≤ Fintype.card P ^ 2 :=
      (card_erase_lt_of_mem mem).trans_le ((card_le_univ _).trans_eq (by simp [sq]))
    have m_le : ‖∏ p ∈ I, δ p‖ * r ≤ (G : ℝ)⁻¹ := by
      grw [I.norm_prod_le, δ_le, prod_const, NNReal.coe_inv, NNReal.coe_pow, ← card_le]
      simp [pow_succ, field]
    exact exists_sizeLE_localUnit_div_localParameter (injective.ne ne) one_le (le v) (le w)
      (((sizeLE_C _).mul (sizeLE_X r)).mono m_le) (by simp)
      (by rw [← mul_assoc, ← map_mul, mul_prod_erase _ δ mem])
  exact ⟨{
    numerator v := .C n * ((L v) * unit v)
    disc
    injective
    pos _ := by positivity
    isHomogeneous_numerator v := by
      simpa [← card_compl_add_card {v}] using
        ((isHomogeneous_prod_localParameter π 1 {v}ᶜ).mul (isHomogeneous_localUnit _)).C_mul n
    valueAt_numerator_ne_zero := by simp [unit, n_ne, prod_eq_zero_iff, injective.eq_iff]
    constantCoeff_disc_X v := by cases h : π v <;> simp [disc, h]
    exists_sizeLE_disc _ _ := ((sizeLE_C n).mul (sizeLE_X _)).exists_aeval _
    exists_sizeLE v w := by
      obtain ⟨χ, χ_le, quotient⟩ := bounds v w
      refine ⟨χ, χ_le.mono (div_self (by positivity)).ge, ?_⟩
      simp only [Fintype.prod_eq_mul_prod_compl v, map_mul, MvPolynomial.algHom_C, algebraMap_eq]
      linear_combination disc w (L v) * quotient }⟩

end PoleDiscs
