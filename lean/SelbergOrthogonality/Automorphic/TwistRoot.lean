module

public import SelbergDefinitions.Statement.Langlands
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate ZMod

namespace Selberg.Automorphic

open Selberg

theorem sum_range_stdAddChar {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ a ∈ range q, f a * Complex.exp (2 * Real.pi * Complex.I * a / q) =
      ∑ x : ZMod q, f x * ZMod.stdAddChar x := by
  refine Finset.sum_nbij (fun a : ℕ => (a : ZMod q)) (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have := congrArg ZMod.val hab
    simp only [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] at this
    exact this
  · intro x _
    exact ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)), ZMod.natCast_zmod_val x⟩
  · intro a _
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

theorem charGaussSum_eq (χ : PrimChar) :
    letI : NeZero χ.q := ⟨χ.pos.ne'⟩
    charGaussSum χ = gaussSum χ.χ (ZMod.stdAddChar : AddChar (ZMod χ.q) ℂ) := by
  let : NeZero χ.q := ⟨χ.pos.ne'⟩
  exact sum_range_stdAddChar (fun x => χ.χ x)

theorem char_conj_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    conj (χ x) = χ⁻¹ x := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · exact (Complex.inv_eq_conj (by simpa only [hx.unit_spec] using χ.unit_norm_eq_one hx.unit)).symm
  · rw [χ.map_nonunit hx, map_zero, inv_zero]

theorem gauss_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)‖ = Real.sqrt q := by
  let G := gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)
  have hsum : (∑ j : ZMod q, ZMod.stdAddChar j * χ⁻¹ (-j)) = conj G := by
    unfold G gaussSum
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => ?_)
    have hnorm : ‖ZMod.stdAddChar j‖ = 1 := by simp [ZMod.stdAddChar_apply]
    simp only [Equiv.neg_apply, map_mul, char_conj_eq_inv]
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hnorm, Complex.conj_conj, mul_comm]
  have hdft : 𝓕 (𝓕 (χ : ZMod q → ℂ)) (-1) = (q : ℂ) := by
    rw [ZMod.dft_dft]
    simp
  rw [ZMod.dft_apply] at hdft
  simp only [mul_neg, mul_one, neg_neg, smul_eq_mul, hχ.fourierTransform_eq_inv_mul_gaussSum,
    ← mul_assoc] at hdft
  change (∑ j : ZMod q, ZMod.stdAddChar j * χ⁻¹ (-j) * G) = (q : ℂ) at hdft
  rw [← sum_mul, hsum, mul_comm (conj G), Complex.mul_conj'] at hdft
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hdft

theorem charGaussSum_norm (χ : PrimChar) : ‖charGaussSum χ‖ = Real.sqrt χ.q := by
  have : NeZero χ.q := ⟨χ.pos.ne'⟩
  rw [charGaussSum_eq]
  exact gauss_norm χ.prim

theorem char_neg_one_sq {q : ℕ} (χ : DirichletCharacter ℂ q) : χ (-1) ^ 2 = 1 := by
  rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]

theorem char_neg_one_cases {q : ℕ} (χ : DirichletCharacter ℂ q) : χ (-1) = 1 ∨ χ (-1) = -1 := by
  have h := char_neg_one_sq χ
  have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem char_neg_one_conj {q : ℕ} (χ : DirichletCharacter ℂ q) : conj (χ (-1)) = χ (-1) := by
  rcases char_neg_one_cases χ with h | h <;> rw [h] <;> simp

theorem gauss_conj_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, conj (χ x) * ZMod.stdAddChar x =
      χ (-1) * conj (gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)) := by
  unfold gaussSum
  rw [map_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => ?_)
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by simp [ZMod.stdAddChar_apply]
  simp only [Equiv.neg_apply, map_mul]
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hnorm]
  have : χ (-x) = χ (-1) * χ x := by rw [← map_mul, neg_one_mul]
  rw [this, map_mul, char_neg_one_conj, Complex.conj_conj]
  linear_combination (-(conj (χ x) * ZMod.stdAddChar x)) * char_neg_one_sq χ

theorem ConjChar.neg_one {χ χ' : PrimChar} (h : ConjChar χ χ') : χ'.χ (-1) = χ.χ (-1) := by
  have hq := h.1
  have h1 : ∀ (q : ℕ) (hq : 0 < q), ((q - 1 : ℕ) : ZMod q) = -1 := by
    intro q hq
    rw [Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have e1 := h1 χ'.q χ'.pos
  have e2 := h1 χ.q χ.pos
  rw [← e1, h.2, hq, e2, char_neg_one_conj]

theorem ConjChar.parity_eq {χ χ' : PrimChar} (h : ConjChar χ χ') : parity χ' = parity χ := by
  unfold parity
  rw [ConjChar.neg_one h]

theorem ConjChar.gauss {χ χ' : PrimChar} (h : ConjChar χ χ') :
    charGaussSum χ' = χ.χ (-1) * conj (charGaussSum χ) := by
  have : NeZero χ.q := ⟨χ.pos.ne'⟩
  have hs : charGaussSum χ' =
      ∑ a ∈ range χ.q, conj (χ.χ a) * Complex.exp (2 * Real.pi * Complex.I * a / χ.q) := by
    unfold charGaussSum
    simp only [h.2]
    rw [h.1]
  rw [hs, sum_range_stdAddChar (fun x => conj (χ.χ x)), gauss_conj_sum, charGaussSum_eq]

theorem sum_Icc_weightK_mod (d L : ℕ) :
    (∑ j ∈ Icc 1 (d / 2), weightK d L j) % 2 = d / 2 * (d % 2) % 2 := by
  have key : ∀ g : ℕ, (∑ j ∈ Icc 1 g, weightK d L j) % 2 = g * (d % 2) % 2 := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, one_mul]
      unfold weightK at ih ⊢
      generalize g * (d % 2) = x at ih ⊢
      omega
  exact key (d / 2)

theorem twistRoot_conj (d L : ℕ) {χ χ' : PrimChar} (h : ConjChar χ χ') :
    twistRoot d L χ' = conj (twistRoot d L χ) := by
  unfold twistRoot
  rw [ConjChar.gauss h, twistE, ConjChar.parity_eq h, ← twistE]
  set N : ℕ := (∑ j ∈ Icc 1 (d / 2), weightK d L j) + d % 2 * twistE d χ
  have hq : (χ'.q : ℝ) = χ.q := by exact_mod_cast h.1
  rw [hq, map_mul, map_pow, map_div₀, Complex.conj_ofReal, map_zpow₀, Complex.conj_I]
  have hpar : (N + parity χ * d) % 2 = 0 := by
    have h1 := sum_Icc_weightK_mod d L
    have h2 : twistE d χ = (d / 2 + parity χ) % 2 := rfl
    have hp : parity χ = 0 ∨ parity χ = 1 := by unfold parity; split_ifs <;> simp
    simp only [N]
    rw [h2]
    generalize (∑ j ∈ Icc 1 (d / 2), weightK d L j) = A at h1 ⊢
    rcases hp with hp | hp <;> rw [hp] <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> rw [hd] at h1 ⊢ <;> omega
  have hchi : χ.χ (-1) = (-1) ^ parity χ := by
    unfold parity
    split_ifs with hc
    · simp [hc]
    · rcases char_neg_one_cases χ.χ with h1 | h1
      · exact absurd h1 hc
      · simp [h1]
  have hI : Complex.I ^ (-(N : ℤ)) * (-1 : ℂ) ^ (parity χ * d) = (-Complex.I) ^ (-(N : ℤ)) := by
    have e1 : (-1 : ℂ) ^ (parity χ * d) = (-1) ^ N := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := N)]
      congr 1
      omega
    have e2 : (-1 : ℂ) ^ (-(N : ℤ)) = (-1) ^ N := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [e1, neg_eq_neg_one_mul Complex.I, mul_zpow, e2, mul_comm]
  rw [div_pow, mul_pow, hchi, ← pow_mul, ← hI]
  ring

theorem twistRoot_norm (d L : ℕ) (χ : PrimChar) : ‖twistRoot d L χ‖ = 1 := by
  unfold twistRoot
  have hq : 0 < Real.sqrt χ.q := Real.sqrt_pos.mpr (by exact_mod_cast χ.pos)
  rw [norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul, norm_pow, norm_div,
    charGaussSum_norm, Complex.norm_real, Real.norm_of_nonneg hq.le, div_self hq.ne', one_pow]

end Selberg.Automorphic
