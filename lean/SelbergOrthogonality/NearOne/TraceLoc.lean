module

public import SelbergOrthogonality.NearOne.Trace
public import SelbergOrthogonality.Positive.Loc

@[expose] public section

noncomputable section

open PowerSeries

namespace Selberg.NearOne

theorem locFam_of_traceFam {d : ℕ} {CW : ℝ} (hCW : 0 ≤ CW) {rad T : ℕ → ℝ}
    (hrad : ∀ p, 0 ≤ rad p) {v : ℕ → ℝ → Fin d → ℂ} (hv : ∀ p, TraceFam d (T p) (rad p) CW (v p)) :
    Positive.LocFam (fun p b => Wv (v p) b) rad CW where
  cw := hCW
  c0 p b := cc_Wv _ _
  c1 p b hb := (hv p).c1 b hb
  lip p b b' k hb hb' hk := (hv p).lip b b' hb hb' k (by omega)
  zero p k hk := by
    rw [Wv_zero, coeff_one]
    exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
  rad0 := hrad
  real p b k := ((hv p).realW b).im k

end Selberg.NearOne
