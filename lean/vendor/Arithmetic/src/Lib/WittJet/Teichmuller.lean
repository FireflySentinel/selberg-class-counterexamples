module

public import Mathlib

@[expose] public section

open Finset MvPolynomial

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

variable [CharP A p]

theorem natCast_dvd_iff_coeff_zero_eq_zero [PerfectRing A p] {x : WittVector p A} :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]

end WittVector
