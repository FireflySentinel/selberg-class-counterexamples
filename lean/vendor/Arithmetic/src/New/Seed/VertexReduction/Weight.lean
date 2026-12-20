module

public import Mathlib

@[expose] public section

open Finset AddMonoidAlgebra
open Matrix (vecCons vecTail)

namespace PlaneNet

abbrev Exponent (c : ℕ) := Fin c → ℤ

abbrev Weight (c : ℕ) := AddMonoidAlgebra ℝ (Exponent c)

variable {c m X : ℕ} {q a : ℤ} {τ : Exponent c} {cap : Fin c → ℕ}

variable (q τ) in

noncomputable def dyadic : Weight c := single τ ((-2) ^ (-q))

noncomputable abbrev term (τ : Exponent (c + 1)) : Weight (c + 1) := dyadic (τ 0) τ

theorem dyadic_mul {q' τ'} : dyadic q τ * dyadic q' τ' = dyadic (q + q') (τ + τ') := by
  simp [dyadic, zpow_add₀, -neg_add_rev, neg_add]

theorem prod_term {J : Type} (s : Finset J) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, term (τ j) = term (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp only [prod_cons, sum_cons, term, dyadic_mul, Pi.add_apply, *]

theorem neg_two_pow_mul_smul_dyadic : ((-2) ^ m * a) • dyadic q τ = a • dyadic (q - m) τ := by
  simp [dyadic, zpow_sub₀, div_eq_mul_inv, mul_assoc, mul_left_comm]

theorem Exponent.mem_Icc : τ ∈ Icc (-X : Exponent c) X ↔ ∀ i, |τ i| ≤ X := by
  simp [Pi.le_def, abs_le, forall_and]

instance : Nonempty (Icc (-X : Exponent c) X) := ⟨0, by simp⟩

theorem Exponent.card_Icc : #(Icc (-X : Exponent c) X) = (2 * X + 1) ^ c := by
  simp [Pi.card_Icc]
  congr
  omega

namespace Weight

variable (cap) in

noncomputable def read : Weight c →+ UnitAddCircle :=
  .mk' (·.coeff.sum fun τ x => if ∀ i, τ i ≤ cap i then (x : UnitAddCircle) else 0)
    (by simp [Finsupp.sum_add_index', ite_add_zero])

noncomputable def forget : Weight (c + 1) →+* Weight c :=
  mapDomainRingHom ℝ (.mk' (· ∘ .succ) fun _ _ => rfl)

@[simp] theorem read_dyadic : read cap (dyadic q τ) =
    if ∀ i, τ i ≤ cap i then (((-2) ^ (-q) : ℝ) : UnitAddCircle) else 0 := by
  simp [read, dyadic]

@[simp] theorem forget_dyadic {τ : Exponent (c + 1)} :
    forget (dyadic q τ) = dyadic q (vecTail τ) :=
  mapDomain_single

theorem coe_neg_two_zpow_eq_zero (ha : 0 ≤ a) : (((-2) ^ a : ℝ) : UnitAddCircle) = 0 := by
  lift a to ℕ using ha
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨(-2) ^ a, by simp⟩

theorem read_cons_dyadic {τ : Exponent (c + 1)} (kept : (∀ i, vecTail τ i ≤ cap i) → τ 0 ≤ m) :
    read (vecCons m cap) (dyadic q τ) = read cap (dyadic q (vecTail τ)) := by
  have within : (∀ i, τ i ≤ vecCons m cap i) ↔ ∀ i, vecTail τ i ≤ cap i :=
    Fin.forall_fin_succ.trans (and_iff_right_of_imp kept)
  simp only [read_dyadic, within]

theorem read_prod_term {I V : ℕ} {a : Fin I → ℕ} (ha : ∀ j, a j ≤ m) (hV : I * m ≤ V) :
    read ![V, V] (∏ j, term ![a j, m]) = (∏ j, ((-2) ^ a j)⁻¹ : ℝ) := by
  have halves : ∑ j, a j ≤ V := by grw [ha, Fin.sum_const, smul_eq_mul, hV]
  zify at hV
  simp [prod_term, halves, hV, prod_pow_eq_pow_sum, ← Nat.cast_sum]

noncomputable abbrev portTerm (m : ℕ) (τ : Exponent (c + 1)) : Weight (c + 2) :=
  dyadic (τ 0) (vecCons m τ)

theorem prod_portTerm {J : Type} (s : Finset J) (m : J → ℕ) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, portTerm (m j) (τ j) = portTerm (∑ j ∈ s, m j) (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp [portTerm, dyadic_mul, *]

noncomputable def twoAdic : Subring (Weight (c + 2)) :=
  .closure (.range fun τ => dyadic (τ 1 - τ 0) τ)

theorem read_cons_of_mem_twoAdic {cap : Fin (c + 1) → ℕ} {w} (mem : w ∈ twoAdic) :
    read (vecCons (cap 0) cap) w = read cap (forget w) := by
  refine AddMonoidHom.eqOn_closure (g := (read _).comp forget.toAddMonoidHom)
    (fun x product => ?_) (Subring.mem_closure_iff.1 mem)
  obtain ⟨τ, rfl⟩ : ∃ τ : Exponent _, dyadic (τ 1 - τ 0) τ = x := by
    induction product using Submonoid.closure_induction with
    | mem _ generator => exact generator
    | one => exact ⟨0, by simp [dyadic, one_def]⟩
    | mul _ _ _ _ left right =>
      obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := left, right
      exact ⟨τ + τ', by simp [dyadic_mul, add_sub_add_comm]⟩
  change read _ (dyadic _ τ) = read _ (forget (dyadic _ τ))
  rw [forget_dyadic]
  obtain low | high := le_total (τ 0) (τ 1)
  ·
    exact read_cons_dyadic fun within => low.trans (within 0)
  ·
    simp [coe_neg_two_zpow_eq_zero (sub_nonneg.2 high)]

end Weight

end PlaneNet
