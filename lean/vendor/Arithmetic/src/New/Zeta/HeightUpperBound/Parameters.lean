module

public import New.Zeta.HeightUpperBound.Charts

@[expose] public section

open Function Set Discrete NumberField ModP FiltrationCone ModP.DigitProfile LatticeBox
  MeasureTheory
open Fintype (card)
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

structure HeightBoundParameters (L : Type) [Field L] [NumberField L] where
  Q : ℕ+
  w : ℕ
  n : ℕ
  ϖ : ℝ≥0
  I : 𝓞 L
  I_sq : I ^ 2 = -1
  prime : Nat.Prime Q
  not_dvd : ¬(Q : ℤ) ∣ discr L
  ϖ_pos : 0 < ϖ
  le_Q : (1000 : ℝ) ≤ Q
  three_le_w : 3 ≤ w
  mul_log_le : (w + 9) * Real.log Q ≤ Q
  pow_le_n : Q ^ (2 * (3 * w + 1)) ≤ n

namespace HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] (S : HeightBoundParameters L)

theorem one_le_log_Q : 1 ≤ Real.log S.Q :=
  (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_three, S.le_Q])

theorem n_pos : 0 < S.n := S.pow_le_n.trans_lt' (by positivity)

theorem one_le_sqrt : 1 ≤ √S.n := Real.one_le_sqrt.2 (mod_cast S.n_pos)

abbrev R : ℕ := S.w * S.n

abbrev cubeSide (b : ℕ) : ℕ := S.Q ^ (S.R + b * S.n)

theorem mul_cubeSide_le {K : ℝ} (le : K ≤ S.Q ^ S.n) (b : ℕ) :
    K * S.cubeSide b ≤ S.cubeSide (b + 1) := by
  grw [le]
  exact le_of_eq (by push_cast; ring)

theorem mul_log_le_mul {m : ℕ} (le : m ≤ S.R + 9 * S.n) : m * Real.log S.Q ≤ S.n * S.Q := by
  grw [le]
  push_cast
  linear_combination (S.n : ℝ) * S.mul_log_le

abbrev lowerEnd (j : ℕ) : ℝ := S.ϖ / S.Q ^ j

abbrev roofBox (j : ℕ := S.w) : DigitProfile := window S.n (S.lowerEnd j) S.ϖ

def slope : Profile := (S.ϖ⁻¹ • Profile.ramp S.ϖ).indicator (.Ioc (S.lowerEnd S.w) S.ϖ)

abbrev roof : DigitProfile := onLowDigits S.n S.slope

theorem lowerEnd_mem (j) : S.lowerEnd j ∈ Ioc 0 (S.ϖ : ℝ) :=
  ⟨by positivity [S.ϖ_pos], div_le_self (by positivity) (one_le_pow₀ (mod_cast S.Q.pos))⟩

theorem pow_mul_lowerEnd (j) : S.Q ^ j * S.lowerEnd j = S.ϖ :=
  mul_div_cancel₀ _ (by positivity)

theorem isPeriodSum_roofBox (j) : IsPeriodSum S.Q (j * S.n) (S.roofBox j) := by
  simpa only [mul_comm S.n, pow_mul_lowerEnd] using
    isPeriodSum_window S.prime (S.lowerEnd_mem j).1 S.n j

theorem slope_apply (μ) :
    (S.slope μ : ℝ) = if μ ∈ Ioc (S.lowerEnd S.w) S.ϖ then μ / S.ϖ else 0 := by
  split_ifs with mem
  · simp [slope, Profile.ramp, mem, mem.2, ((S.lowerEnd_mem _).1.trans mem.1).le, inv_mul_eq_div]
  · simp [slope, mem]

theorem roof_le_roofBox : S.roof ≤ S.roofBox := le_def.2 fun j μ => by
  by_cases j < S.n <;> by_cases μ ∈ Ioc (S.lowerEnd S.w) S.ϖ <;>
    simp [window_apply, slope, Profile.ramp, inv_mul_le_one₀ S.ϖ_pos, *, -mem_Ioc]

theorem roof_le_one : S.roof ≤ 1 := S.roof_le_roofBox.trans (window_le_one _ _ _)

theorem isSupportedIn_roof : S.roof.IsSupportedIn S.roofBox :=
  (isSupportedIn_window ..).of_le S.roof_le_roofBox

theorem isSupportedIn_of_le_roof {a : DigitProfile} {C : ℝ≥0} (le : a ≤ C • S.roof) :
    a.IsSupportedIn S.roofBox :=
  (S.isSupportedIn_roof.smul C).of_le le

theorem mul_roof_eq {j μ} (mem : j < S.n ∧ μ ∈ Ioc (S.lowerEnd S.w) S.ϖ) :
    (S.ϖ * S.roof j μ : ℝ) = μ := by
  simp [slope_apply, mem, mul_div_cancel₀, S.ϖ_pos.ne', -mem_Ioc]

theorem mul_roof_le (j) {μ} (pos : 0 < μ) : (S.ϖ * S.roof j μ : ℝ) ≤ μ := by
  obtain zero | ne := eq_or_ne (S.roof j μ) 0
  · simpa [zero, -onLowDigits_apply] using pos.le
  · exact (S.mul_roof_eq (S.isSupportedIn_roof.mem_box ne)).le

theorem logInner_roof {a : DigitProfile}
    (inside : a.IsSupportedIn S.roofBox) :
    logInner a S.roof = lebesgueWeight a / S.ϖ := by
  rw [eq_div_iff (mod_cast S.ϖ_pos.ne'), mul_comm, ← logInner_smul_right]
  exact logInner_eq_lebesgueWeight fun j μ ne => S.mul_roof_eq (inside.mem_box ne)

theorem logInner_window_roof {m} {u v : ℝ} (le : m ≤ S.n) (hu : S.lowerEnd S.w ≤ u)
    (hv : v ≤ S.ϖ) : logInner (window m u v) S.roof = m * (max (v - u) 0 / S.ϖ) := by
  rw [S.logInner_roof ((isSupportedIn_window ..).mono le hu hv), ← mul_div_assoc]
  congr
  calc _ = ∫ μ in Ioi 0, (Ioc u v).indicator (fun _ => (m : ℝ)) μ := by
        simp [lebesgueWeight, window_eq_ofCount, tsum_ofCount, indicator_apply]
    _ = _ := by simp [Ioc_inter_Ioi, mul_comm, (S.lowerEnd_mem _).1.le.trans hu]

variable (κ : Type) [Fintype κ]

def errorUnit (j : ℕ := S.w) : ℝ := √(card κ * S.n / S.Q ^ j)

theorem errorUnit_nonneg (j : ℕ := S.w) : 0 ≤ S.errorUnit κ j := Real.sqrt_nonneg _

theorem errorUnit_sq {j} : S.errorUnit κ j ^ 2 = card κ * S.n / S.Q ^ j :=
  Real.sq_sqrt (by positivity)

theorem errorUnit_anti {i j} (le : i ≤ j) : S.errorUnit κ j ≤ S.errorUnit κ i := by
  grw [errorUnit, errorUnit, ← le]
  exact mod_cast S.Q.pos

variable {κ} in

theorem profileInner_window_le {a : κ → DigitProfile} {C : ℝ≥0} (le : ∀ k, a k ≤ C • S.roof) (j) :
    profileInner a (fun _ => window S.n (S.lowerEnd S.w) (S.lowerEnd j)) ≤
      C * S.errorUnit κ j ^ 2 := by
  obtain ⟨pos, le_ϖ⟩ := S.lowerEnd_mem j
  have roof : IsCompactlySupported fun _ : κ => S.roof :=
    ⟨(S.lowerEnd_mem _).1, fun _ => S.isSupportedIn_roof⟩
  set χ := window S.n (S.lowerEnd S.w) (S.lowerEnd j)
  calc _ ≤ profileInner (C • fun _ : κ => S.roof) fun _ => χ :=
        profileInner_mono (roof.smul C) le le_rfl
    _ = C * ∑ _ : κ, logInner χ S.roof := by
        rw [profileInner_comm, profileInner_smul_right, profileInner]
    _ ≤ C * ∑ _ : κ, S.n * (S.lowerEnd j / S.ϖ) := by
        grw [S.logInner_window_roof le_rfl le_rfl le_ϖ,
          max_le (sub_le_self _ (S.lowerEnd_mem _).1.le) pos.le]
    _ = _ := by
        rw [errorUnit_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field [S.ϖ_pos.ne']

variable {κ} in

theorem profileInner_le {a : κ → DigitProfile} {C : ℝ≥0}
    (le : ∀ k, a k ≤ C • S.roof) {v v' : DigitProfile} (le_one : v ≤ 1)
    (above : ∀ i < S.n, ∀ μ ∈ Ioc (S.lowerEnd 1) S.ϖ, v i μ ≤ v' i μ) :
    profileInner a (fun _ => v) ≤ profileInner a (fun _ => v') + C * S.errorUnit κ 1 ^ 2 := by
  set l := S.lowerEnd S.w
  let χ (_ : κ) := window S.n l (S.lowerEnd 1)
  have inside (k) := S.isSupportedIn_of_le_roof (le k)
  have split (k i μ) (ne : a k i μ ≠ 0) : v i μ ≤ (χ k + v') i μ := by
    obtain ⟨digit, lower, upper⟩ := (inside k).mem_box ne
    obtain below | beyond := le_or_gt μ (S.lowerEnd 1)
    · exact (le_one i μ).trans (by simp [χ, l, window_apply, *])
    · exact (above i digit μ ⟨beyond, upper⟩).trans le_add_self
  have compact : IsCompactlySupported a := ⟨(S.lowerEnd_mem _).1, inside⟩
  calc _ ≤ profileInner a (χ + fun _ => v') :=
        profileInner_le_profileInner_of_le_on_support compact split
    _ ≤ _ := by grw [profileInner_add_right compact, S.profileInner_window_le le, add_comm]

abbrev heightErrorTerm : ℝ := S.ϖ * (card κ * (S.n ^ 2 * Real.log S.Q))

theorem log_mul_le_heightErrorTerm {j : ℕ} (pos : 0 < j) :
    Real.log S.Q * (S.R * S.ϖ * S.errorUnit κ j ^ 2) ≤ S.heightErrorTerm κ :=
  calc _ = S.R * Real.log S.Q * (S.ϖ * S.errorUnit κ j ^ 2) := by ring
    _ ≤ S.n * S.Q ^ j * (S.ϖ * S.errorUnit κ j ^ 2) := by
        grw [S.mul_log_le_mul le_self_add, ← le_self_pow₀ (mod_cast S.Q.pos) pos.ne']
    _ = S.ϖ * (card κ * (S.n ^ 2 * 1)) := by
        rw [errorUnit_sq]
        field
    _ ≤ _ := by grw [heightErrorTerm, ← S.one_le_log_Q]

theorem mul_sqrt_le_errorUnit_sq : 1000 * (card κ * √S.n) ≤ S.errorUnit κ (3 * S.w) ^ 2 := by
  have large : S.Q ^ (3 * S.w + 1) ≤ √S.n :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul']; exact mod_cast S.pow_le_n)
  calc 1000 * (card κ * √S.n)
    _ ≤ S.Q * (card κ * √S.n) := by grw [← S.le_Q]
    _ = card κ * (√S.n * S.Q ^ (3 * S.w + 1)) / S.Q ^ (3 * S.w) := by field
    _ ≤ _ := by grw [large, Real.mul_self_sqrt S.n.cast_nonneg, errorUnit_sq]

theorem carryBound_le : 2 * carryBound κ ≤ S.errorUnit κ (3 * S.w) := by
  refine le_of_sq_le_sq ?_ (S.errorUnit_nonneg κ _)
  grw [← mul_sqrt_le_errorUnit_sq, ← S.one_le_sqrt]
  linarith [Real.sq_sqrt (card κ).cast_nonneg, (card κ).cast_nonneg (α := ℝ)]

variable {b : ℕ}

variable (b) in

abbrev Cube : Type := κ → ZMod (S.cubeSide b)

variable (b) in

abbrev cubePoint : S.Cube κ b → κ → 𝓞 L := intCoordinates L κ ∘ leastResidue

variable (X : FiltrationCone L)

section Norm

variable {m : ℕ} (le : m ≤ S.R + 9 * S.n)
include le

theorem norm_info_mul_errorUnit_le {i j} (room : 2 * j + 1 ≤ i)
    {Z : SampleSpace → κ → ZMod (S.Q ^ m)} (hZ : Uniform Z) :
    ‖info X Z‖ * S.errorUnit κ i ≤ S.errorUnit κ j ^ 2 := by
  have entropy_le : ‖info X Z‖ ^ 2 ≤ card κ * (S.n * S.Q) := by
    grw [hZ.norm_info_sq, ← S.mul_log_le_mul le]
    simp [Nat.card_fun]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖info X Z‖ * S.errorUnit κ i) ^ 2
    _ ≤ card κ * (S.n * S.Q) * (card κ * S.n / S.Q ^ (2 * j + 1)) := by
        grw [mul_pow, entropy_le, S.errorUnit_anti κ room, errorUnit_sq]
        exact S.errorUnit_nonneg κ _
    _ = _ := by
        rw [errorUnit_sq]
        field

local notation "𝓘" => (1 : CenteredFamily X (κ → ZMod (Q S ^ m)))

theorem mul_le_errorUnit_sq {δ : ℝ} (nonneg : 0 ≤ δ) (small : δ ≤ S.errorUnit κ (3 * S.w)) :
    100 * (δ * (‖𝓘‖ + 3 * δ)) ≤ S.errorUnit κ ^ 2 := by
  have room : 2 * (S.w + 1) + 1 ≤ 3 * S.w := by linarith [S.three_le_w]
  let ε := S.errorUnit κ (S.w + 1)
  have product : ‖𝓘‖ * δ ≤ ε ^ 2 := by
    have hZ := uniform_uniformVariable (κ → ZMod (S.Q ^ m))
    grw [small, ← S.norm_info_mul_errorUnit_le κ X le room hZ, ← CenteredFamily.one_apply hZ,
      CenteredFamily.norm_apply]
    exact CatZeroCone.norm_nonneg _
  have square : δ ^ 2 ≤ ε ^ 2 := by grw [small.trans (S.errorUnit_anti κ (by omega : S.w + 1 ≤ _))]
  have ratio := calc 1000 * ε ^ 2
    _ ≤ S.Q * ε ^ 2 := by grw [← S.le_Q]
    _ = S.errorUnit κ ^ 2 := by
        rw [errorUnit_sq, errorUnit_sq]
        field
  linarith [sq_nonneg ε]

end Norm

variable (b) in

theorem hasIsometricDigits_cubePoint :
    HasIsometricDigits X S.roofBox (S.cubePoint κ b) :=
  ⟨fun _ hE => (S.isPeriodSum_roofBox S.w).hasFullNorm_hom
    (uniformMod_leastResidue (pow_dvd_pow _ le_self_add) hE)⟩

end HeightBoundParameters

end HeightUpperBound
