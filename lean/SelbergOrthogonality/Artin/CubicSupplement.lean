module

public import SelbergOrthogonality.Artin.JacobiNorm
public import SelbergOrthogonality.Artin.JacobiCube
public import SelbergOrthogonality.Artin.CubicProduct
public import SelbergOrthogonality.Artin.Euler

@[expose] public section

noncomputable section
open Finset NumberField

namespace Selberg.Artin

private theorem psi_primary (y : O) :
    ψ (-1 + 3 * y) = 1 ↔ (cy y : ZMod 3) = 0 := by
  have h : ¬ lam ∣ -1 + 3 * y := by
    intro hd
    apply lam_prime.not_dvd_one
    simpa using (lam_dvd_three.mul_right y).sub hd
  let w := -y + 5 * y ^ 2 - 20 * y ^ 3 + 45 * y ^ 4 - 54 * y ^ 5 + 27 * y ^ 6
  have he : (-1 + 3 * y) ^ 6 - 1 = 9 * (y + 3 * w) := by unfold w; ring
  rw [ψ, ite_eq_right h, T_eq_of_U h he, cy_add, Int.cast_add, cy_three_mul_cast, add_zero,
    ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
    neg_eq_zero]

private theorem eta_mod_three (n : ℕ) : η ^ (n % 3) = η ^ n := by
  simpa only [← eisenstein_eta_primitive.eq_orderOf] using pow_mod_orderOf η n

private theorem eta_coordinate {a : O} (h : a = 1 ∨ a = η ∨ a = η ^ 2) :
    η ^ (cy a : ZMod 3).val = a := by
  rcases h with rfl | rfl | rfl
  · simp [cy_one]
  · rw [cy_η, Int.cast_one, show (1 : ZMod 3).val = 1 by decide, pow_one]
  · rw [η_sq, cy_sub, cy_neg, cy_η, cy_one, show (((-1 - 0 : ℤ) : ZMod 3)).val = 2 by decide,
      η_sq]

private theorem eta_sum {ι : Type} (S : Finset ι) (f : ι → O)
    (h : ∀ a ∈ S, f a = 1 ∨ f a = η ∨ f a = η ^ 2) :
    η ^ (cy (∑ a ∈ S, f a) : ZMod 3).val = ∏ a ∈ S, f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cy_zero]
  | @insert a S ha ih =>
    rw [sum_insert ha, cy_add, Int.cast_add, ZMod.val_add, eta_mod_three, pow_add, prod_insert ha,
      eta_coordinate (h a (mem_insert_self _ _)), ih (fun b hb => h b (mem_insert_of_mem hb))]

private theorem eta_val_eq_one (t : ZMod 3) : η ^ t.val = 1 ↔ t = 0 := by
  rw [eisenstein_eta_primitive.pow_eq_one_iff_dvd, ← ZMod.val_eq_zero t]
  have := t.val_lt
  omega

private theorem jacobi_primary {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) O) (hχ : orderOf χ = 3) :
    ψ (jacobiSum χ χ) = 1 ↔ (3 : ZMod p) ^ ((p - 1) / 3) = 1 := by
  have he : jacobiSum χ χ = -1 + 3 * (1 + ∑ a ∈ cubeSubgroup p, χ (a - 1)) := by
    rw [jacobiSum_cubic hp χ hχ]
    ring
  rw [he, psi_primary, cy_add, cy_one, zero_add, ← eta_val_eq_one,
    eta_sum (cubeSubgroup p) (fun a => χ (a - 1)) (fun a ha =>
      cubicChar_value hχ (sub_ne_zero.mpr (mem_filter.mp ha).2.2))]
  exact cubic_character_product hp χ hχ

theorem cubic_supplement {p : ℕ} (hp : p.Prime) (hp₁ : p % 3 = 1) :
    ψ (piOf p) = 1 ↔ (3 : ZMod p) ^ ((p - 1) / 3) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p)
    (show 3 ∣ Fintype.card (ZMod p) - 1 by rw [ZMod.card]; omega) eisenstein_eta_primitive
  let J := jacobiSum χ χ
  have hJ : nf J = p := cubic_jacobi_norm χ hχ
  have hπ := nf_piOf hp hp₁
  have hirr := irreducible_of_nf_prime hp hπ
  have hpri := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hd : piOf p ∣ J * σ J := by
    rw [mul_σ, hJ, ← hπ, ← mul_σ]
    exact dvd_mul_right _ _
  rw [← jacobi_primary hp₁ χ hχ]
  rcases hpri.dvd_or_dvd hd with ha | ha
  · rw [ψ_of_associated (hirr.associated_of_dvd (irreducible_of_nf_prime hp hJ) ha)]
  · rw [ψ_of_associated (hirr.associated_of_dvd
      (irreducible_of_nf_prime hp ((nf_σ J).trans hJ)) ha), ψ_σ]
    change (starRingEnd ℂ) (ψ J) = 1 ↔ ψ J = 1
    rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]

end Selberg.Artin
