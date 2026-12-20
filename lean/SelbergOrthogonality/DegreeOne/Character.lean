module

public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

noncomputable section

namespace Selberg.DegreeOne

theorem periodic_shift {a : ArithmeticFunction ℂ} {Q : ℕ}
    (hper : ∀ n : ℕ, 1 ≤ n → a (n + Q) = a n) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    a (n + Q * k) = a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, ← add_assoc, hper _ (by omega), ih]

theorem periodic_eq {a : ArithmeticFunction ℂ} {Q : ℕ}
    (hper : ∀ n : ℕ, 1 ≤ n → a (n + Q) = a n) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (m : ZMod Q) = n) : a m = a n := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hmn).mp h
    have e : n = m + Q * k := by rw [← hk]; omega
    rw [e, periodic_shift hper hm]
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hnm).mp h.symm
    have e : m = n + Q * k := by rw [← hk]; omega
    rw [e, periodic_shift hper hn]

theorem cast_val_add {Q : ℕ} [NeZero Q] (x : ZMod Q) : ((x.val + Q : ℕ) : ZMod Q) = x := by
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

theorem exists_char_of_periodic {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) {Q : ℕ}
    (hQ : 0 < Q) (hper : ∀ n : ℕ, 1 ≤ n → a (n + Q) = a n) :
    ∃ ψ : DirichletCharacter ℂ Q, ∀ n : ℕ, 0 < n → n.Coprime Q → a n = ψ n := by
  classical
  have : NeZero Q := ⟨hQ.ne'⟩
  have hval : ∀ x : ZMod Q, 1 ≤ x.val + Q := fun x => by omega
  have hmul : ∀ x y : ZMod Q, IsUnit x → IsUnit y →
      a ((x * y).val + Q) = a (x.val + Q) * a (y.val + Q) := by
    intro x y hx hy
    obtain ⟨p, -, hp, hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod hx 0
    obtain ⟨p', hp'gt, hp', hp'y⟩ := Nat.forall_exists_prime_gt_and_eq_mod hy p
    have e1 : a (x.val + Q) = a p :=
      periodic_eq hper (hval x) hp.one_lt.le (by rw [cast_val_add, hpx])
    have e2 : a (y.val + Q) = a p' :=
      periodic_eq hper (hval y) hp'.one_lt.le (by rw [cast_val_add, hp'y])
    have e3 : a ((x * y).val + Q) = a (p * p') :=
      periodic_eq hper (hval _) (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hp'.ne_zero))
        (by rw [cast_val_add, Nat.cast_mul, hpx, hp'y])
    rw [e1, e2, e3, ha.map_mul_of_coprime ((Nat.coprime_primes hp hp').mpr (by omega))]
  let χ : MulChar (ZMod Q) ℂ :=
    { toFun := fun x => if IsUnit x then a (x.val + Q) else 0
      map_one' := by
        simp only [isUnit_one, ite_true]
        rw [periodic_eq hper (hval 1) le_rfl (by rw [cast_val_add, Nat.cast_one]), ha.map_one]
      map_mul' := by
        intro x y
        by_cases hx : IsUnit x
        · by_cases hy : IsUnit y
          · simp only [hx, hy, (hx.mul hy), ite_true]
            exact hmul x y hx hy
          · have hxy : ¬ IsUnit (x * y) := fun h => hy (isUnit_of_mul_isUnit_right h)
            simp only [hxy, hy, ite_false, mul_zero]
        · have hxy : ¬ IsUnit (x * y) := fun h => hx (isUnit_of_mul_isUnit_left h)
          simp only [hxy, hx, ite_false, zero_mul]
      map_nonunit' := fun x hx => by simp only [hx, ite_false] }
  refine ⟨χ, fun n hn hcop => ?_⟩
  have hu : IsUnit (n : ZMod Q) := (ZMod.isUnit_iff_coprime n Q).mpr hcop
  show a n = (if IsUnit (n : ZMod Q) then a ((n : ZMod Q).val + Q) else 0)
  rw [ite_eq_left hu]
  exact periodic_eq hper hn (hval _) (by rw [cast_val_add])

end Selberg.DegreeOne
