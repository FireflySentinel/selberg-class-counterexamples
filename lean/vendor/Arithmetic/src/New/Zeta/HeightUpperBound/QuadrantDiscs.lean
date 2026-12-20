module

public import Lib.Polynomial.ProjectiveLine.StandardNodes
public import New.Zeta.LocalGain

@[expose] public section

open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal House
open MvPolynomial (isHomogeneous_X isHomogeneous_X_pow)

noncomputable section

variable {K : Type} [Field K] [NumberField K]

namespace PoleDiscs

theorem sizeLE_C_one {r} {ε : 𝓞 K} (root : ε ^ 4 = 1) : SizeLE r (C ε) 1 :=
  have power : house (ε : K) ^ 4 = 1 := by
    rw [← house_pow, show (ε : K) ^ 4 = 1 from mod_cast root]
    simp [house]
  (sizeLE_C ε).mono ((pow_le_one_iff_of_nonneg (house_nonneg _) four_ne_zero).1 power.le)

theorem exists_sizeLE_one_add_div_one_sub {r a b : ℝ≥0} (ab : (a * b : ℝ) = 2) {u : (𝓞 K)⟦X⟧}
    (le : SizeLE r u (1 + a)⁻¹) (zero : constantCoeff u = 0) :
    ∃ χ, SizeLE r χ (1 + b) ∧ (1 - u) * χ = 1 + u := by
  have pos : (0 : ℝ) < a := pos_of_mul_pos_left (by linarith) b.coe_nonneg
  have bound : (1 + (1 + a : ℝ)⁻¹) / (1 - (1 + a : ℝ)⁻¹) = 1 + b := by grind
  exact bound ▸ (sizeLE_one.add le).exists_div_one_sub le zero (inv_lt_one_of_one_lt₀ (by linarith))

theorem exists_eq_X_mul_one_add_sq {a : ℝ≥0} (le_one : a ≤ 1) :
    ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) ∧ SizeLE (a / 2) t a := by
  let f : ℕ⟦X⟧ →+* (𝓞 K)⟦X⟧ := (expand 2 two_ne_zero).toRingHom.comp (map (Nat.castRingHom _))
  have catalan : f catalanSeries ^ 2 * X ^ 2 + 1 = f catalanSeries := by
    simpa [f] using congrArg f catalanSeries_sq_mul_X_add_one
  obtain ⟨t, eq⟩ : ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) :=
    ⟨X * f catalanSeries, by linear_combination (norm := (simp; ring)) -X * catalan⟩
  refine ⟨t, eq, fun n => ?_⟩
  induction n with
  | zero => exact a.coe_nonneg
  | succ n ih =>
    calc majorant (a / 2) (n + 1) t = (a / 2 : ℝ≥0) * majorant (a / 2) n (1 + t * t) := by
          rw [← majorant_succ_X_mul, ← eq]
      _ ≤ (a / 2 : ℝ≥0) * (1 + 1 * 1) := by
        have t_le : majorant (a / 2) n t ≤ 1 := ih.trans le_one
        grw [map_add_le_add, map_mul_le_mul, t_le, t_le, sizeLE_one n]
      _ = a := by norm_num

variable {I : 𝓞 K} (sq_eq : I ^ 2 = -1) {a b : ℝ≥0} (ab : (a * b : ℝ) = 2)

include ab in

theorem exists_sq_sub_one_eq : ∃ σ : (𝓞 K)⟦X⟧, σ ^ 2 - 1 = 2 * X * (σ ^ 2 + 1) ∧
    constantCoeff σ = 1 ∧ SizeLE (2 * (1 + b))⁻¹ σ (1 + a) := by
  obtain ⟨t, t_eq, t_le⟩ :
      ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) ∧ SizeLE (2 * (1 + b))⁻¹ t (1 + b)⁻¹ := by
    simpa [div_eq_mul_inv] using exists_eq_X_mul_one_add_sq (K := K) (a := (1 + b)⁻¹) (by simp)
  have zero : constantCoeff t = 0 := by simpa using congrArg constantCoeff t_eq
  obtain ⟨σ, σ_le, eq⟩ : ∃ σ, SizeLE (2 * (1 + b))⁻¹ σ (1 + a) ∧ (1 - t) * σ = 1 + t :=
    exists_sizeLE_one_add_div_one_sub ((mul_comm ..).trans ab) t_le zero
  have ne : (1 - t) ^ 2 ≠ 0 := ne_of_apply_ne constantCoeff (by simp [zero])
  refine ⟨σ, mul_left_cancel₀ ne ?_, by simpa [zero] using congrArg constantCoeff eq, σ_le⟩
  linear_combination (1 - 2 * X) * ((1 - t) * σ + 1 + t) * eq + 4 * t_eq

local notation "ε" => fourthRoots sq_eq
local notation "π" => fun v => Option.elim v (OnePoint.some 0) fun w => OnePoint.some (ε w)
local notation "r" v:max => Option.elim v (1 + a)⁻¹ fun _ : Option (Fin 3) => (2 * (1 + b))⁻¹
local notation "x" => (MvPolynomial.X 0 : (𝓞 K)[X,Y])
local notation "y" => (MvPolynomial.X 1 : (𝓞 K)[X,Y])
local notation "α" v:max => Option.elim v (y * (x ^ 4 - y ^ 4)) fun u =>
  MvPolynomial.C (-2) * x * (y ^ 2 + MvPolynomial.C (ε u ^ 2) * x ^ 2) ^ 2
local notation "β" => x * (x ^ 4 - y ^ 4)

def quadrantDisc (σ : (𝓞 K)⟦X⟧) (w : Option (Option (Fin 3))) : (𝓞 K)[X,Y] →ₐ[𝓞 K] (𝓞 K)⟦X⟧ :=
  MvPolynomial.aeval (w.elim ![X, 1] fun w => ![C (ε w), σ])

include sq_eq ab

theorem exists_sizeLE_quadrantDisc {σ : (𝓞 K)⟦X⟧} (σ_eq : σ ^ 2 - 1 = 2 * X * (σ ^ 2 + 1))
    (σ_le : SizeLE (2 * (1 + b))⁻¹ σ (1 + a)) : ∀ v w, ∃ χ, SizeLE (r w) χ ((r w :) / (r v :)) ∧
      quadrantDisc sq_eq σ w (α v) * X = quadrantDisc sq_eq σ w β * χ := by
  have root := fourthRoots_pow_four sq_eq
  have power (v) : C (ε v) ^ 4 = (1 : (𝓞 K)⟦X⟧) := by simpa using congrArg C (root v)
  have double (ρ) : SizeLE ρ (X + X : (𝓞 K)⟦X⟧) (ρ + ρ) := (sizeLE_X ρ).add (sizeLE_X ρ)
  have of_zero (ξ η χ : (𝓞 K)⟦X⟧) (eq : η * X = ξ * χ) :
      MvPolynomial.aeval ![ξ, η] (α none) * X = MvPolynomial.aeval ![ξ, η] β * χ := by
    simp
    linear_combination (ξ ^ 4 - η ^ 4) * eq
  have of_root (v) (ξ η χ : (𝓞 K)⟦X⟧)
      (eq : 2 * (η ^ 2 + (C (ε v) * ξ) ^ 2) * X = (η ^ 2 - (C (ε v) * ξ) ^ 2) * χ) :
      MvPolynomial.aeval ![ξ, η] (α (some v)) * X = MvPolynomial.aeval ![ξ, η] β * χ := by
    simp [map_ofNat]
    linear_combination -ξ * (η ^ 2 + (C (ε v) * ξ) ^ 2) * eq + ξ ^ 5 * χ * power v
  rintro (_ | v) (_ | w)
  ·
    exact ⟨1, sizeLE_one.mono (by simp [field]), of_zero X 1 1 (mul_comm 1 X)⟩
  ·
    set ρ := (2 * (1 + b))⁻¹
    have bound : SizeLE ρ (C (ε w) ^ 3 * σ * X) (1 ^ 3 * (1 + a) * ρ) :=
      (((sizeLE_C_one (root w)).pow 3).mul σ_le).mul (sizeLE_X ρ)
    have eq : σ * X = C (ε w) * (C (ε w) ^ 3 * σ * X) := by linear_combination -σ * X * power w
    exact ⟨_, bound.mono (by simp [field]), of_zero (C (ε w)) σ _ eq⟩
  ·
    set ρ := (1 + a)⁻¹
    let u : (𝓞 K)⟦X⟧ := (C (ε v) * X) ^ 2
    have u_le : SizeLE ρ u ((1 * ρ) ^ 2) := ((sizeLE_C_one (root v)).mul (sizeLE_X ρ)).pow 2
    obtain ⟨χ, χ_le, eq⟩ : ∃ χ, SizeLE ρ χ (1 + b) ∧ (1 - u) * χ = 1 + u :=
      exists_sizeLE_one_add_div_one_sub ab (u_le.mono (by simp [ρ, field])) (by simp [u])
    refine ⟨χ * (X + X), (χ_le.mul (double ρ)).mono (by simp [← two_mul, field]),
      of_root v X 1 _ ?_⟩
    change 2 * (1 ^ 2 + u) * X = (1 ^ 2 - u) * (χ * (X + X))
    linear_combination -2 * X * eq
  ·
    let δ : (𝓞 K)⟦X⟧ := (C (ε v) * C (ε w)) ^ 2
    suffices ∃ χ, SizeLE (2 * (1 + b))⁻¹ χ 1 ∧ 2 * (σ ^ 2 + δ) * X = (σ ^ 2 - δ) * χ by
      obtain ⟨χ, χ_le, eq⟩ := this
      exact ⟨χ, χ_le.mono (by simp [field]), of_root v (C (ε w)) σ χ eq⟩
    have sign : δ ^ 2 = 1 := by linear_combination C (ε w) ^ 4 * power v + power w
    obtain plus | minus := sq_eq_one_iff.1 sign
    ·
      refine ⟨1, sizeLE_one, ?_⟩
      rw [plus]
      linear_combination -σ_eq
    ·
      refine ⟨(X + X) ^ 2, ((double _).pow 2).mono (by simp [← two_mul, field, le_abs]), ?_⟩
      rw [minus]
      linear_combination 2 * X * σ_eq

theorem nonempty_fourthRoots : Nonempty (PoleDiscs π (r ·)) := by
  obtain ⟨σ, σ_eq, one, σ_le⟩ := exists_sq_sub_one_eq (K := K) ab
  have bounded {ρ} {ξ η : (𝓞 K)⟦X⟧} {A B} (ξ_le : SizeLE ρ ξ A) (η_le : SizeLE ρ η B) (F) :
      MvPolynomial.aeval ![ξ, η] F ∈ convergentAt ρ :=
    MvPolynomial.eval₂_mem (fun _ _ => algebraMap_mem ..)
      (Fin.forall_fin_two.2 ⟨⟨A, ξ_le⟩, B, η_le⟩)
  have denominator : ∏ w, localParameter (π w) = β := by
    have sq : .C I ^ 2 = (-1 : (𝓞 K)[X,Y]) := by simpa using congrArg MvPolynomial.C sq_eq
    calc _ = x * ((x - y) * (x + y) * ((x + .C I * y) * (x - .C I * y))) := by
          simp [Fin.prod_univ_three, fourthRoots_apply, localParameter, mul_assoc]
      _ = β := by grind only [sq]
  have homogeneous : ∀ v, (α v).IsHomogeneous 5
    | none => (isHomogeneous_X _ 1).mul ((isHomogeneous_X_pow ..).sub (isHomogeneous_X_pow ..))
    | some v => ((isHomogeneous_X _ 0).C_mul _).mul
      (((isHomogeneous_X_pow ..).add ((isHomogeneous_X_pow ..).C_mul _)).pow 2)
  exact ⟨{
    numerator v := α v
    disc := quadrantDisc sq_eq σ
    injective := Option.injective_iff.2 ⟨OnePoint.coe_injective.comp (ε).injective, fun ⟨v, eq⟩ =>
      by simpa [OnePoint.coe_injective eq] using fourthRoots_pow_four sq_eq v⟩
    pos := by simp [Option.forall]
    isHomogeneous_numerator := homogeneous
    valueAt_numerator_ne_zero
      | none => by simp
      | some v => by
        simp
        grind [fourthRoots_pow_four sq_eq v]
    constantCoeff_disc_X := by simp [quadrantDisc, Option.forall, one]
    exists_sizeLE_disc
      | none => bounded (sizeLE_X _) sizeLE_one
      | some _ => bounded (sizeLE_C _) σ_le
    exists_sizeLE := denominator ▸ exists_sizeLE_quadrantDisc sq_eq ab σ_eq σ_le }⟩

end PoleDiscs

theorem FiltrationCone.height_fibre_hnFiltration_fourMarkedPoints_le {A : FiltrationCone K}
    {I : 𝓞 K} (sq_eq : I ^ 2 = -1) {z : Option (Fin 3) → A} {D : Option (Fin 3) → ℝ}
    (hz : ∀ v, HeightLE (z v) (D v)) {N : ℝ} (two_le : 2 ≤ N) :
    letI h := (hnFiltration (fourMarkedPoints K) z).fibre (I : K)
    HeightLE h (∑ v, D v + (Real.log 2 / 2 + 1 / N) * ∑ v, ‖z v‖ ^ 2 + Real.log N * ‖h‖ ^ 2) := by
  classical
  have sq_eq' : (I : K) ^ 2 = -1 := mod_cast sq_eq
  let ν : Option (Fin 3) ↪ OnePoint K := (fourthRoots sq_eq').trans .some
  obtain ⟨γ, nodes : ∀ v, γ • ν v = fourMarkedPoints K v, centre⟩ := exists_smul_fourthRoots sq_eq'
  rw [← centre, ← fibre_hnFiltration_mobius _ _ _ γ nodes]
  lift N to ℝ≥0 using by linarith
  set h := (hnFiltration ν z).fibre (0 : K)
  obtain ⟨discs⟩ := PoleDiscs.nonempty_fourthRoots sq_eq (a := N) (b := 2 / N) (by simp [field])
  have integral (v) : ν v = (OnePoint.some (fourthRoots sq_eq v)).map (algebraMap _ K) := by
    fin_cases v <;> rfl
  have of_discs : HeightLE h (∑ v, (D v + Real.log (2 * (1 + 2 / N)) / 2 * ‖z v‖ ^ 2) +
      Real.log (1 + N) / 2 * ‖h‖ ^ 2) := fun M => by
    simpa only [Option.elim, NNReal.coe_inv, Real.log_inv, neg_div, neg_mul, sub_neg_eq_add,
      mul_zero, add_zero] using!
      lipschitzHeight_fibre_hnFiltration_le_of_forall_le (Λ := M) (s := 0) integral
        discs fun v M => by simpa using hz v M
  have node := calc Real.log (2 * (1 + 2 / N)) / 2
    _ ≤ (Real.log 2 + (1 + 2 / N - 1)) / 2 := by
        grw [Real.log_mul two_ne_zero (by positivity),
          Real.log_le_sub_one_of_pos (x := 1 + 2 / N) (by positivity)]
    _ = Real.log 2 / 2 + 1 / N := by ring
  have point := calc Real.log (1 + N) / 2
    _ ≤ Real.log (N ^ 2) / 2 := by grw [show (1 + N : ℝ) ≤ N ^ 2 by nlinarith]
    _ = Real.log N := by simp
  refine of_discs.mono le_rfl ?_
  grw [node, point, sum_add_distrib, mul_sum]
