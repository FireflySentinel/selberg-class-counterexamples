module

public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.Compat

@[expose] public section

namespace Polynomial

variable {A k : Type*} [CommRing A] [Field k] {f : A[X]}

theorem exists_padic_root {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {r : ℤ} (dvd : ↑p ∣ f.eval r)
    (simple : ¬ ↑p ∣ f.derivative.eval r) : ∃ z : ℚ_[p], aeval z f = 0 := by
  have lt_iff (g : ℤ[X]) : ‖aeval (r : ℤ_[p]) g‖ < 1 ↔ ↑p ∣ g.eval r := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← eval_map_algebraMap, eval_intCast_map, eq_intCast,
      Int.cast_id]
  obtain ⟨z, root, -⟩ := hensels_lemma (F := f) (a := (r : ℤ_[p])) <| by
    rwa [(PadicInt.norm_le_one _).eq_of_not_lt ((lt_iff _).not.2 simple), one_pow, lt_iff]
  exact ⟨algebraMap ℤ_[p] _ z, by rw [aeval_algebraMap_apply, root, map_zero]⟩

end Polynomial
