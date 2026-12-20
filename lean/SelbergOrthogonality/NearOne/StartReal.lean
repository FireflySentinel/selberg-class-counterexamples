module

public import SelbergDefinitions.NearOne.StartReal
public import SelbergOrthogonality.NearOne.StartSigned

@[expose] public section

noncomputable section

open Finset Complex LSeries PowerSeries
open scoped ComplexConjugate

namespace Selberg.NearOne

theorem conjClosed_of_real {d : ℕ} {a : Fin d → ℂ}
    (h : ∃ g : PowerSeries ℝ, ∏ i, (1 - C (a i) * X) = PowerSeries.map Complex.ofRealHom g) :
    ConjClosed a := by
  obtain ⟨g, hg⟩ := h
  unfold ConjClosed
  rw [hg]
  ext n
  simp [PowerSeries.coeff_map, Complex.conj_ofReal]

theorem map_geom (c : ℂ) : PowerSeries.map (starRingEnd ℂ) (geom c) = geom (conj c) := by
  ext j
  simp [geom, coeff_map]

theorem map_inv_linear (c : ℂ) :
    PowerSeries.map (starRingEnd ℂ) (1 - C c * X)⁻¹ = (1 - C (conj c) * X)⁻¹ := by
  rw [inv_linear, inv_linear, map_geom]

theorem map_inv_of {f : PowerSeries ℂ} (hf : constantCoeff f = 1)
    (h : PowerSeries.map (starRingEnd ℂ) f = f) : PowerSeries.map (starRingEnd ℂ) f⁻¹ = f⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by rw [hf]; exact one_ne_zero)).2 ?_
  calc PowerSeries.map (starRingEnd ℂ) f⁻¹ * f =
        PowerSeries.map (starRingEnd ℂ) f⁻¹ * PowerSeries.map (starRingEnd ℂ) f := by rw [h]
    _ = PowerSeries.map (starRingEnd ℂ) (f⁻¹ * f) := (map_mul _ _ _).symm
    _ = 1 := by rw [PowerSeries.inv_mul_cancel _ (by rw [hf]; exact one_ne_zero), map_one]

theorem cz_conj (z : ℂ) (p : ℕ) : conj (cz z p) = cz (conj z) p := by
  unfold cz
  rw [← map_neg, cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm), map_natCast]

theorem map_Aloc {d ℓ e : ℕ} {α : ℕ → Fin d → ℂ} (hα : ∀ p, ConjClosed (α p)) (p : ℕ) :
    PowerSeries.map (starRingEnd ℂ) (Aloc d ℓ e α p) = Aloc d ℓ e α p := by
  unfold Aloc
  split_ifs
  · rw [map_pow, map_inv_linear, map_one]
  · rw [← inv_prod]
    exact map_inv_of (by rw [map_prod]; simp [constantCoeff_linear]) (hα p)

theorem prod_conj_reindex {Z : Finset ℂ} (hZ : ∀ z ∈ Z, conj z ∈ Z) {M : Type*} [CommMonoid M]
    (f : ℂ → M) : ∏ z ∈ Z, f (conj z) = ∏ z ∈ Z, f z :=
  Finset.prod_nbij' (fun z => conj z) (fun z => conj z) (fun z hz => hZ z hz)
    (fun z hz => hZ z hz) (fun z _ => Complex.conj_conj z) (fun z _ => Complex.conj_conj z)
    (fun _ _ => rfl)

theorem map_Zloc {Z : Finset ℂ} (hZ : ∀ z ∈ Z, conj z ∈ Z) (p : ℕ) :
    PowerSeries.map (starRingEnd ℂ) (Zloc Z p) = Zloc Z p := by
  unfold Zloc
  rw [map_prod]
  simp_rw [map_inv_linear, cz_conj]
  exact prod_conj_reindex hZ (fun z => (1 - C (cz z p) * X)⁻¹)

theorem map_Dloc {d ℓ e k : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ} (hα : ∀ p, ConjClosed (α p))
    (hZ : ∀ z ∈ Z, conj z ∈ Z) (p : ℕ) :
    PowerSeries.map (starRingEnd ℂ) (Dloc d ℓ e k Z α p) = Dloc d ℓ e k Z α p := by
  rw [Dloc, map_mul, map_mul, map_Aloc hα, map_Zloc hZ, map_pow, map_sub, map_one, map_mul,
    map_C, map_X, map_one]

theorem conj_eulerCoeff {P : ℕ → PowerSeries ℂ}
    (hP : ∀ p, PowerSeries.map (starRingEnd ℂ) (P p) = P p) (n : ℕ) :
    conj (eulerCoeff P n) = eulerCoeff P n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero P hn, Finsupp.prod, map_prod]
  refine prod_congr rfl fun p _ => ?_
  conv_rhs => rw [← hP p]
  rw [coeff_map]

theorem real_coeffs {d ℓ e k : ℕ} {Z : Finset ℂ} {α : ℕ → Fin d → ℂ}
    (hα : ∀ p, ConjClosed (α p)) (hZ : ∀ z ∈ Z, conj z ∈ Z) (n : ℕ) :
    conj (Acoef d ℓ e α n) = Acoef d ℓ e α n ∧ conj (Bcoef d ℓ e α n) = Bcoef d ℓ e α n ∧
      conj (Dcoef d ℓ e k Z α n) = Dcoef d ℓ e k Z α n ∧
      conj (Dinv d ℓ e k Z α n) = Dinv d ℓ e k Z α n :=
  ⟨conj_eulerCoeff (map_Aloc hα) n,
    conj_eulerCoeff (fun p => map_inv_of (cc_Aloc d ℓ e α p) (map_Aloc hα p)) n,
    conj_eulerCoeff (map_Dloc hα hZ) n,
    conj_eulerCoeff (fun p => map_inv_of (cc_Dloc d ℓ e k Z α p) (map_Dloc hα hZ p)) n⟩

theorem natCast_cpow_conj (n : ℕ) (s : ℂ) : (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
  rw [cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm), map_natCast]

theorem LSeries_conj {f : ℕ → ℂ} (hf : ∀ n, conj (f n) = f n) (s : ℂ) :
    LSeries f (conj s) = conj (LSeries f s) := by
  rw [LSeries, LSeries, conj_tsum]
  refine tsum_congr fun n => ?_
  rw [term_def, term_def]
  split_ifs
  · simp
  · rw [natCast_cpow_conj, map_div₀, hf]

theorem FA_conj {k : ℕ} {Z : Finset ℂ} (hZ : ∀ z ∈ Z, conj z ∈ Z) {D : ℕ → ℂ}
    (hD : ∀ n, conj (D n) = D n) (s : ℂ) : FA k Z D (conj s) = conj (FA k Z D s) := by
  have hp : ∏ z ∈ Z, riemannZeta (conj s + z) = conj (∏ z ∈ Z, riemannZeta (s + z)) := by
    rw [← prod_conj_reindex hZ (fun z => riemannZeta (conj s + z)), map_prod]
    refine prod_congr rfl fun z _ => ?_
    rw [← map_add, riemannZeta_conj]
  unfold FA
  rw [riemannZeta_conj, hp, LSeries_conj hD, map_mul, map_mul, map_pow, map_inv₀]

theorem FB_conj {k : ℕ} {Z : Finset ℂ} (hZ : ∀ z ∈ Z, conj z ∈ Z) {D : ℕ → ℂ}
    (hD : ∀ n, conj (D n) = D n) (s : ℂ) : FB k Z D (conj s) = conj (FB k Z D s) := by
  have hp : ∏ z ∈ Z, riemannZeta (conj s + z) = conj (∏ z ∈ Z, riemannZeta (s + z)) := by
    rw [← prod_conj_reindex hZ (fun z => riemannZeta (conj s + z)), map_prod]
    refine prod_congr rfl fun z _ => ?_
    rw [← map_add, riemannZeta_conj]
  unfold FB
  rw [riemannZeta_conj, hp, LSeries_conj hD, map_mul, map_mul, map_inv₀, map_pow]

theorem interval_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem rect_re_zero {g : ℂ → ℂ} (hg : ∀ s, g (conj s) = conj (g s)) (a b H : ℝ) :
    (RectangleIntegral g ⟨a, -H⟩ ⟨b, H⟩).re = 0 := by
  have hH : HIntegral g a b (-H) = conj (HIntegral g a b H) := by
    unfold HIntegral
    rw [← interval_conj]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← hg]
    congr 1
    apply Complex.ext <;> simp
  have hV : ∀ c : ℝ, (∫ y in (-H)..H, g (c + y * I)).im = 0 := by
    intro c
    have e1 : conj (∫ y in (-H)..H, g (c + y * I)) = ∫ y in (-H)..H, g (c + y * I) := by
      rw [← interval_conj]
      have : ∀ y : ℝ, conj (g (c + y * I)) = g (c + (-y : ℝ) * I) := fun y => by
        rw [← hg]
        congr 1
        apply Complex.ext <;> simp
      simp_rw [this]
      rw [intervalIntegral.integral_comp_neg (fun y : ℝ => g (c + y * I)), neg_neg]
    have := congrArg Complex.im e1
    rw [conj_im] at this
    linarith
  unfold RectangleIntegral VIntegral
  simp only
  rw [hH]
  simp only [sub_re, add_re, conj_re, smul_eq_mul, mul_re, I_re, I_im, hV, zero_mul,
    mul_zero, sub_self, sub_zero]
  ring

theorem rho_im_zero {F : ℂ → ℂ} (hF : ∀ s, F (conj s) = conj (F s)) (a b H : ℝ) {x : ℝ}
    (hx : 0 < x) : (rho F ⟨a, -H⟩ ⟨b, H⟩ x).im = 0 := by
  have hg : ∀ s, F (conj s) * (x : ℂ) ^ (conj s - 1) = conj (F s * (x : ℂ) ^ (s - 1)) := by
    intro s
    have hc : (x : ℂ) ^ (conj s - 1) = conj ((x : ℂ) ^ (s - 1)) := by
      have e : conj s - 1 = conj (s - 1) := by simp
      rw [e, cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
        conj_ofReal]
    rw [map_mul, hF, hc]
  have hre := rect_re_zero (g := fun s => F s * (x : ℂ) ^ (s - 1)) hg a b H
  set R := RectangleIntegral (fun s => F s * (x : ℂ) ^ (s - 1)) ⟨a, -H⟩ ⟨b, H⟩
  have hR : R = (R.im : ℂ) * I := by
    apply Complex.ext <;> simp [hre]
  unfold rho
  change ((2 * Real.pi * I)⁻¹ * R).im = 0
  rw [hR]
  have : (2 * (Real.pi : ℂ) * I)⁻¹ * ((R.im : ℂ) * I) = ((R.im / (2 * Real.pi) : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [this, ofReal_im]

end Selberg.NearOne
