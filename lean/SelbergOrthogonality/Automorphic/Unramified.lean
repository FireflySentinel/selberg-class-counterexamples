module

public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section

open Filter IsDedekindDomain

namespace Selberg.Automorphic

open Selberg

abbrev Place := HeightOneSpectrum ℤ

theorem eventually_prime_of_cofinite {P : Place → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p in atTop, ∀ v : Place, v.asIdeal = Ideal.span {((p : ℕ) : ℤ)} → P v := by
  have hB : {v | ¬ P v}.Finite := h
  set g : Place → ℕ := fun v => (Submodule.IsPrincipal.generator v.asIdeal).natAbs
  filter_upwards [eventually_gt_atTop (hB.toFinset.sup g)] with p hp v hv
  by_contra hPv
  have hle : g v ≤ hB.toFinset.sup g := Finset.le_sup (hB.mem_toFinset.mpr hPv)
  have hgv : g v = p := by
    have e : Ideal.span {Submodule.IsPrincipal.generator v.asIdeal} = Ideal.span {((p : ℕ) : ℤ)} := by
      rw [Ideal.span_singleton_generator, hv]
    rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at e
    simpa [g] using e
  omega

end Selberg.Automorphic
