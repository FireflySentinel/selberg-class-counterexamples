module

public import Mathlib

@[expose] public section

open OnePoint

namespace ParabolicBundle

variable (A : Type) [CommRing A]

def zeroOneInfty [Nontrivial A] : Fin 3 ↪ OnePoint A :=
  ⟨![(0 : A), (1 : A), ∞], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem coe_zeroOneInfty [Nontrivial A] :
    ⇑(zeroOneInfty A) = ![((0 : A) : OnePoint A), (1 : A), ∞] := rfl

variable {A}

theorem map_zeroOneInfty [Nontrivial A] {B : Type} [CommRing B] [Nontrivial B] (f : A →+* B)
    (v : Fin 3) : (zeroOneInfty A v).map f = zeroOneInfty B v := by
  fin_cases v <;> simp [coe_zeroOneInfty]

variable [CharZero A]

abbrev harmonicNode : Fin 3 → ℤ := ![0, 1, -1]

variable (A) in

def fourMarkedPoints : Option (Fin 3) ↪ OnePoint A :=
  .optionMap ⟨fun i => harmonicNode i, Int.cast_injective.comp (by decide)⟩

theorem fourMarkedPoints_apply (v) :
    fourMarkedPoints A v = v.elim ∞ fun i => ↑(harmonicNode i : A) := by
  cases v <;> rfl

theorem map_fourMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) (v) :
    (fourMarkedPoints A v).map f = fourMarkedPoints B v := by
  cases v <;> simp [fourMarkedPoints_apply]

theorem coe_notMem_range_fourMarkedPoints {I : A} (sq_eq : I ^ 2 = -1) :
    (I : OnePoint A) ∉ Set.range (fourMarkedPoints A) := by
  rintro ⟨v, eq⟩
  fin_cases v <;> cases eq <;> norm_num at sq_eq

section FourthRoots

variable {I : A} (sq_eq : I ^ 2 = -1)

def fourthRoots : Option (Fin 3) ↪ A :=
  ⟨(·.elim 1 ![-1, -I, I]), fun v w => by fin_cases v <;> fin_cases w <;> simp <;> grind⟩

theorem fourthRoots_apply (v) : fourthRoots sq_eq v = v.elim 1 ![-1, -I, I] := rfl

theorem fourthRoots_pow_four (v) : fourthRoots sq_eq v ^ 4 = 1 := by
  fin_cases v <;> simp [fourthRoots_apply] <;> grind

end FourthRoots

theorem exists_smul_fourthRoots {K : Type} [Field K] [CharZero K] [DecidableEq K] {I : K}
    (sq_eq : I ^ 2 = -1) : ∃ γ : GL (Fin 2) K,
      (∀ v, γ • (fourthRoots sq_eq v : OnePoint K) = fourMarkedPoints K v) ∧
        γ • ((0 : K) : OnePoint K) = I := by
  let γ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![I, I; -1, 1] (by simp; grind)
  have action (w : K) : γ • OnePoint.some w = if w = 1 then ∞ else ↑(I * (1 + w) / (1 - w)) := by
    simp [γ, smul_some_eq_ite, neg_add_eq_zero, mul_add, sub_eq_add_neg, add_comm]
  refine ⟨γ, fun v => ?_, by simp [action]⟩
  fin_cases v <;> simp [fourthRoots_apply, fourMarkedPoints_apply, action] <;> grind

variable (A) in

def negMarkedPoints (N : ℕ) : Option (Fin N) ↪ OnePoint A :=
  .optionMap ⟨fun i => -((i : ℕ) + 1), fun _ _ => by simp [Fin.ext_iff]⟩

theorem negMarkedPoints_apply {N : ℕ} (v) :
    negMarkedPoints A N v = v.elim ∞ fun i => ↑(-((i : ℕ) + 1) : A) := by
  cases v <;> rfl

theorem map_negMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) {N : ℕ} (v) :
    (negMarkedPoints A N v).map f = negMarkedPoints B N v := by
  cases v <;> simp [negMarkedPoints_apply]

end ParabolicBundle
