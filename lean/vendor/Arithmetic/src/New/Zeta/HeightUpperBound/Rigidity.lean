module

public import New.Zeta.HeightUpperBound.MainTerm
public import New.Zeta.HeightUpperBound.Tree.StepHeight
public import New.Zeta.HeightUpperBound.Tree.FillsLevel

@[expose] public section

open Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
  ModP.DigitProfile
open Fintype (card)
open scoped NNReal RealInnerProductSpace

namespace HeightUpperBound.HeightBoundParameters

variable {L κ : Type} [Field L] [NumberField L] {X : FiltrationCone L} [Fintype κ]
  {S : HeightBoundParameters L} {r : ℕ → ℝ≥0} (mono : Monotone r) (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹)
  {f : ℝ → ℕ} (hf : Measurable f)
  (near : ∀ μ, |level r S.n (S.ϖ / μ) - f μ| ≤ 2)
include near

local notation "p" => slope S • ofCount f hf

theorem slope_smul_ofCount_le_roof : p ≤ S.roof := le_def.2 fun j μ => by
  by_cases lt : j < f μ <;> simp [ofCount_apply, lt, (le_n_of_near_level near μ).trans_lt']

include mono hr

theorem dist_tree_le [DecidableEq κ] {y} (tree : S.IsTree r S.n y) :
    dist y (digitFamily X (fun _ => p) (S.cubePoint κ 8)) ≤ 3 * S.errorUnit κ := by
  set φ := S.cubePoint κ 8
  set x := digitFamily X _ φ
  let σ := S.errorUnit κ (3 * S.w)
  have carry : 2 * carryBound κ ≤ σ := S.carryBound_le κ
  have nonneg : 0 ≤ σ := carry.trans' (by positivity)
  have cap : LeAlong id y ((1 : ℝ≥0) • 1) (3 * σ) := by
    simpa using (tree_le_one tree id).mono (by linarith)
  have p_le := slope_smul_ofCount_le_roof hf near
  have inside := S.isSupportedIn_roof.of_le p_le
  have low (j μ) (ne : p j μ ≠ 0) : j < level r S.n (S.ϖ / μ) + 2 := by
    have lt : (j : ℝ) < f μ := by simp_all [ofCount_apply]
    linarith [neg_le_of_abs_le (near μ)]
  have chart := S.hasIsometricDigits_cubePoint κ 8 X
  have fills : 2 * missedMass p (fun _ => p) φ φ y ≤ (2 * σ) ^ 2 := by
    have missed : missedMass S.roof (fun _ => p) φ φ y ≤ σ ^ 2 := missed_tree_le tree hr p_le low
    grw [chart.missedMass_mono (fun _ => inside) S.isSupportedIn_roof le_rfl p_le, missed]
    linarith [sq_nonneg σ]
  have adds : HasSmallCarry (carryBound κ) φ id φ := (hasSmallCarry_leastResidue id).comp _
  have budget : 2 * carryBound κ + √(2 * missedMass p (fun _ => p) φ φ y) ≤ 3 * σ := by
    linarith [Real.sqrt_le_iff.2 ⟨by positivity, fills⟩]
  have below : LeAlong id x y (3 * σ) :=
    (chart.leAlong_digitFamily inside (p_le.trans S.roof_le_one) adds y).mono budget
  set e := S.errorUnit κ
  let A : ℝ := (∑ s ∈ .range S.n, r s) / 2 * Real.log 2
  have y_mass : ⟪y, 1⟫ ≤ card κ * A + e ^ 2 := inner_tree_one_le tree mono hr (by omega)
  have x_mass : card κ * A ≤ ⟪x, 1⟫ + 2 * e ^ 2 := by
    have leaf : A ≤ logMass p + 2 * (S.n / S.Q ^ S.w) := by
      simpa only [zero_add, pow_one] using!
        le_logInner_slope_smul_ofCount hf near (b := 1) (by simp) hr zero_le_one
    have mass : ⟪x, 1⟫ = card κ * logMass p := by
      simpa [profileMass] using chart.inner_digitFamily_one fun _ => inside
    calc card κ * A ≤ card κ * (logMass p + 2 * (S.n / S.Q ^ S.w)) := by grw [leaf]
      _ = ⟪x, 1⟫ + 2 * e ^ 2 := by
          rw [mass, errorUnit_sq]
          ring
  let N := ‖(1 : CenteredFamily X (S.Cube κ 8))‖
  have small : 100 * (σ * (N + 3 * σ)) ≤ e ^ 2 :=
    S.mul_le_errorUnit_sq κ X (m := S.R + 8 * S.n) (by omega) nonneg le_rfl
  refine le_of_sq_le_sq ?_ (by positivity [S.errorUnit_nonneg κ])
  calc dist y x ^ 2
    _ ≤ 2 * (⟪y, 1⟫ - ⟪x, 1⟫) + 11 * (3 * σ * (N + 3 * σ)) := by
        simpa [dist_comm] using cap.dist_sq_le below
    _ ≤ 2 * (3 * e ^ 2) + e ^ 2 := by linarith [y_mass, x_mass, small, sq_nonneg e]
    _ ≤ (3 * e) ^ 2 := by linarith [sq_nonneg e]

variable (X) in

theorem heightLEMainTerm_slope_smul_ofCount (dvd : 2 ^ S.n ∣ card κ) :
    S.HeightLEMainTerm X (10 ^ 4) (fun _ : κ => p) (houseBall (S.cubeSide 8) ⊥) := by
  obtain ⟨K, card_eq⟩ := dvd
  obtain ⟨Λ, _, _, y, leaves, tree⟩ := S.exists_isTree X S.n r (S.R + 8 * S.n) K
  refine .of_comp ?_ (Fintype.equivOfCardEq (leaves.trans card_eq.symm)).toEmbedding
    (fun _ => rfl) (by simp)
  let A : ℝ := (∑ s ∈ .range S.n, r s ^ 2) / 2 * Real.log 2
  let ℓ := S.heightErrorTerm Λ
  let D := S.heightMainTerm fun _ : Λ => p
  have leaf : A ≤ logInner p S.roof + 2 * (S.n / S.Q ^ S.w) :=
    le_logInner_slope_smul_ofCount hf near (by simp +contextual) hr le_rfl
  have height ⦃E⦄ (hE : Uniform E) : S.HeightLEUpToError Λ 2002 (y E) D := by
    refine (heightLE_tree tree mono hr le_rfl (by omega) hE).mono
      (by positivity [S.errorUnit_nonneg Λ]) ?_
    calc _ = Real.log S.Q * (S.R * S.ϖ * (card Λ * A)) + 2000 * ℓ := by ring
      _ ≤ D + 2 * (Real.log S.Q * (S.R * S.ϖ * S.errorUnit Λ ^ 2)) + 2000 * ℓ := by
          grw [leaf]
          simp [D, errorUnit_sq, heightMainTerm_apply, profileInner, mul_add, mul_div_assoc,
            mul_left_comm]
      _ ≤ D + (2002 : ℝ≥0) * ℓ := by
          grw [S.log_mul_le_heightErrorTerm Λ (by linarith [S.three_le_w])]
          push_cast
          linarith
  let x := digitFamily X (fun _ : Λ => p) (S.cubePoint Λ 8)
  have close : dist y x ≤ 3 * S.errorUnit Λ := dist_tree_le mono hr hf near tree
  have moved ⦃E⦄ (hE : Uniform E) : S.HeightLEUpToError Λ (2002 + 3) (x E) D :=
    (height hE).of_dist_le ((y.dist_apply ..).trans_le close)
  have p_le : p ≤ (1 : ℝ≥0) • S.roof := by simpa using slope_smul_ofCount_le_roof hf near
  exact (heightLEMainTerm_of_cube (T := .refl ..) (fun _ => p_le) moved).mono
    (by norm_num) (image_id _).ge

end HeightUpperBound.HeightBoundParameters
