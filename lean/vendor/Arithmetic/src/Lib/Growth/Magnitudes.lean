module

public import Lib.Group.AddChar

@[expose] public section

open Finset AddChar

structure Magnitudes {k : ℕ} (K : Fin k → ℕ+) where
  var : Fin k → ℝ
  le_var : ∀ i, (K i : ℝ) ≤ var i

namespace Magnitudes

variable {k : ℕ} {K : Fin k → ℕ+} (𝓜 : Magnitudes K)

theorem var_pos (i : Fin k) : 0 < 𝓜.var i := (Nat.cast_pos.2 (K i).pos).trans_le (𝓜.le_var i)

instance (i : Fin k) : NeZero (𝓜.var i) := ⟨(𝓜.var_pos i).ne'⟩

def monomialBound (K : Fin k → ℕ+) (e : Fin k → ℤ) : ℚ :=
  ∏ i, (K i : ℚ) ^ max (e i) (-99)

variable {c c' : ℚ} {e e' : Fin k → ℤ} {x y : ℝ}

theorem monomial_pos (e : Fin k → ℤ) : 0 < laurentMonomial 𝓜.var e :=
  prod_pos (s := univ) fun i _ => zpow_pos (𝓜.var_pos i) _

theorem monomial_le_monomialBound (nonpos : e ≤ 0) :
    laurentMonomial 𝓜.var e ≤ monomialBound K e := by
  push_cast [laurentMonomial, monomialBound, coe_mk]
  refine prod_le_prod₀ (fun i _ => (zpow_pos (𝓜.var_pos i) _).le) fun i _ => ?_
  calc 𝓜.var i ^ e i ≤ (K i : ℝ) ^ e i := mod_cast
        Real.rpow_le_rpow_of_nonpos (z := e i) (by positivity) (𝓜.le_var i) (mod_cast nonpos i)
    _ ≤ (K i : ℝ) ^ max (e i) (-99) := zpow_le_zpow_right₀ (mod_cast (K i).pos) (le_max_left ..)

class IsMonomial (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  eq : x = c * laurentMonomial 𝓜.var e

class IsBoundedBy (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  abs_le : |x| ≤ c * laurentMonomial 𝓜.var e

section IsMonomial

instance : 𝓜.IsMonomial 1 1 0 := ⟨by simp⟩

instance (n : ℕ) [n.AtLeastTwo] : 𝓜.IsMonomial ofNat(n) n 0 := ⟨by simp; rfl⟩

variable [hx : 𝓜.IsMonomial x c e] [hy : 𝓜.IsMonomial y c' e']

instance : 𝓜.IsMonomial (x * y) (c * c') (e + e') :=
  ⟨by rw [hx.eq, hy.eq, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]⟩

instance : 𝓜.IsMonomial x⁻¹ c⁻¹ (-e) := ⟨by rw [hx.eq, Rat.cast_inv, map_neg_eq_inv, mul_inv]⟩

instance : 𝓜.IsMonomial (x / y) (c * c'⁻¹) (e + -e') := div_eq_mul_inv x y ▸ inferInstance

instance (n : ℕ) : 𝓜.IsMonomial (x ^ n) (c ^ n) (n • e) :=
  ⟨by rw [hx.eq, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩

instance (priority := low) : 𝓜.IsBoundedBy x |c| e :=
  ⟨by rw [hx.eq, Rat.cast_abs, abs_mul, abs_of_pos (𝓜.monomial_pos e)]⟩

end IsMonomial

theorem isMonomial_var (i : Fin k) : 𝓜.IsMonomial (𝓜.var i) 1 (Pi.single i 1) :=
  ⟨by simp [laurentMonomial, Pi.single_apply]⟩

section IsBounded

variable [hx : 𝓜.IsBoundedBy x c e]

theorem abs_le_of_exponent_le (x : ℝ) [hx : 𝓜.IsBoundedBy x c e] (le : e ≤ e') :
    |x| ≤ c * monomialBound K (e - e') * laurentMonomial 𝓜.var e' := by
  have nonneg : (0 : ℝ) ≤ c :=
    nonneg_of_mul_nonneg_left ((abs_nonneg x).trans hx.abs_le) (𝓜.monomial_pos e)
  have pos := 𝓜.monomial_pos e'
  calc |x| ≤ c * laurentMonomial 𝓜.var e := hx.abs_le
    _ = c * laurentMonomial 𝓜.var (e - e') * laurentMonomial 𝓜.var e' := by
      rw [mul_assoc, ← map_add_eq_mul, sub_add_cancel]
    _ ≤ _ := by grw [𝓜.monomial_le_monomialBound (sub_nonpos.2 le)]

instance (n : ℕ) : 𝓜.IsBoundedBy (x ^ n) (c ^ n) (n • e) :=
  ⟨by grw [abs_pow, hx.abs_le, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩

instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x * y) (c * c') (e + e') :=
  ⟨by
    rw [abs_mul, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg hx.abs_le hy.abs_le (abs_nonneg x) ((abs_nonneg y).trans hy.abs_le)⟩

instance [𝓜.IsBoundedBy y⁻¹ c' e'] : 𝓜.IsBoundedBy (x / y) (c * c') (e + e') :=
  div_eq_mul_inv x y ▸ inferInstance

instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x + y)
    (c * monomialBound K (e - e ⊔ e') + c' * monomialBound K (e' - e ⊔ e')) (e ⊔ e') :=
  ⟨by
    grw [abs_add_le, 𝓜.abs_le_of_exponent_le x (le_sup_left (b := e')),
      𝓜.abs_le_of_exponent_le y (le_sup_right (a := e))]
    simp [add_mul]⟩

theorem boundedBy_of_nonneg_of_le (le : y ≤ x)
    (nonneg : 0 ≤ y := by positivity) : 𝓜.IsBoundedBy y c e :=
  ⟨((abs_of_nonneg nonneg).trans_le le).trans ((le_abs_self x).trans hx.abs_le)⟩

theorem le_monomial [hy : 𝓜.IsMonomial y c' e']
    (le : (∀ i, e i ≤ e' i) ∧ c * monomialBound K (e - e') ≤ c' := by decide +kernel) :
    x ≤ y := by
  grw [le_abs_self x, 𝓜.abs_le_of_exponent_le x le.1, hy.eq]
  exact mul_le_mul_of_nonneg_right (mod_cast le.2) (𝓜.monomial_pos e').le

end IsBounded

end Magnitudes
