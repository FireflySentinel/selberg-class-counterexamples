module

public import New.ModP.SpectralMeasure.Defs
public import New.ModP.Saturation.PencilFibre

@[expose] public section

open Function Discrete CatZeroCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace ModP.Indicator

noncomputable section

namespace ModP

namespace SpectralMeasure

open DigitProfile CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  (S : SpectralMeasure W 𝔥) {k n : ℕ} {a c : DigitProfile} {E : SampleSpace → ZMod (p ^ n)}
  {ϱ θ : ℝ≥0}

local notation "ζ" => S.filtration n
local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

theorem filtration_leAlong_pow_mul (h : ∀ i, i + k < n → a (i + k) ≤ c i) :
    (ζ a).LeAlong ((p : ZMod (p ^ n)) ^ k * ·) (ζ c) := by
  refine (leAlong_of_step (g := P k) fun θ _ => ?_).congr (by simp)
  simp only [step_filtration, le_digitPart_iff]
  intro i
  rw [Indicator.restrict_nsmul_restrict_nsmul, ← pow_add, add_comm]
  obtain lt | ge := lt_or_ge (i + k) n
  · exact S.restrict_digitPart_le (by grw [h i lt])
  · exact (Indicator.restrict_pow_eq_bot ge).trans_le bot_le

theorem filtration_mono (h : ∀ i < n, a i ≤ c i) : ζ a ≤ ζ c :=
  (S.filtration_leAlong_pow_mul (k := 0) h).congr (by simp)

theorem step_filtration_onAllDigits (γ : Profile) :
    (ζ (onAllDigits γ)).step θ = S.part n (γ.superlevel θ) := by
  rw [step_filtration]
  exact (S.digitPart_le_part le_rfl).antisymm
    (S.le_digitPart_iff.2 fun _ => Indicator.restrict_nsmul_le _)

theorem filtration_one : ζ 1 = 1 := by
  refine eq_of_step fun θ _ => (S.step_filtration_onAllDigits 1).trans ?_
  show S.part n (Profile.superlevel 1 θ) = step 1 θ
  obtain le | lt := le_or_gt θ 1
  · calc _ = ⊤ := by rw [Profile.superlevel_eq_top fun _ => le, map_top]
      _ = _ := (le_step_iff.2 (by grw [le, one_smul, Indicator.le_one])).antisymm le_top
  · calc _ = ⊥ := by rw [Profile.superlevel_eq_bot fun _ => lt, map_bot]
      _ = _ := (step_eq_bot (by rw [one_smul]) lt).symm

theorem filtration_onLowDigits_le (γ : Profile) : ζ (onLowDigits k γ) ≤ ζ (onAllDigits γ) :=
  S.filtration_mono fun i _ => onLowDigits_le_onAllDigits _ k i

theorem filtration_onLowDigits_self (γ : Profile) : ζ (onLowDigits n γ) = ζ (onAllDigits γ) :=
  eq_of_le_of_ge (S.filtration_onLowDigits_le γ) (S.filtration_mono (by simp +contextual))

theorem kernel_pow {γ : Profile} (eq : ∀ i < k, a i = γ) :
    (ζ a).kernel (P k) = ζ (onLowDigits k γ) := by
  refine eq_of_step fun θ pos => eq_of_forall_le_iff fun e => ?_
  have agree (zero : p ^ k ⋆ e = ⊥) : e ≤ (ζ a).step θ ↔ e ≤ (ζ (onLowDigits k γ)).step θ := by
    simp only [step_filtration, S.le_digitPart_iff_of_killed zero]
    exact forall₂_congr fun i lt => by simp [eq, lt]
  have killed (le : e ≤ (ζ (onLowDigits k γ)).step θ) : p ^ k ⋆ e = ⊥ := by
    have none : Profile.superlevel 0 θ = ⊥ := Profile.superlevel_eq_bot fun _ => pos
    rw [step_filtration, le_digitPart_iff] at le
    simpa [none] using le k
  rw [step_kernel pos, Indicator.le_kernel_iff]
  exact (and_congr_left agree).trans (and_iff_left_of_imp killed)

theorem step_filtration_onLowDigits (γ : Profile) (pos : 0 < θ) :
    (ζ (onLowDigits k γ)).step θ = (S.part n (γ.superlevel θ)).kernel (P k) := by
  rw [← step_filtration_onAllDigits, ← step_kernel pos, S.kernel_pow fun _ _ => rfl]

theorem restrict_filtration_onLowDigits {j : ℕ} (le : j + k ≤ n) (γ : Profile) :
    (ζ (onLowDigits (j + k) γ)).restrict (P j) = ζ (onLowDigits k γ) :=
  eq_of_step fun θ pos => by
    simp only [step_restrict pos, S.step_filtration_onLowDigits γ pos, S.restrict_part_pow le]

local notation "π" => (p : ZMod (p ^ n)) ^ (n - 1)

theorem leastSaturating_filtration_leAlong {γ : Profile}
    (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = 𝔥 * μ) :
    (ζ (onAllDigits γ)).leastSaturating.LeAlong (AddMonoidHom.mulLeft π) (ζ (onAllDigits γ)) := by
  let U : {U // MeasurableSet U} := ⟨_, measurableSet_support γ.measurable⟩
  let Y := (S.part n U).kernel (P 1)
  let c := ζ (onLowDigits 1 γ)
  have killed : p ⋆ Y = ⊥ := by simp [Y]
  have least : Y.family.leastSaturating = c := eq_of_step fun θ pos => by
    have sets : ⟨{μ | θ ≤ 𝔥 * μ}, by measurability⟩ ⊓ U = γ.superlevel θ := by
      ext μ
      suffices θ ≤ 𝔥 * μ ∧ γ μ ≠ 0 ↔ θ ≤ γ μ by simpa [U, Profile.superlevel]
      obtain zero | value := full μ
      · simp [zero, pos.ne']
      · simpa [← value] using fun le => (pos.trans_le le).ne'
    rw [S.step_leastSaturating pos killed, S.step_filtration_onLowDigits γ pos, ← inf_assoc,
      ← map_inf, sets]
  have idem : c.leastSaturating = c :=
    least ▸ leastSaturating_idem (congrArg Indicator.family killed)
  have below : (ζ (onAllDigits γ)).LeAlong (AddMonoidHom.mulLeft π) c :=
    S.filtration_leAlong_pow_mul fun i lt => by simp [show i < 1 by omega]
  have rounded : (ζ (onAllDigits γ)).leastSaturating.LeAlong (AddMonoidHom.mulLeft π) c :=
    idem ▸ below.leastSaturating
  exact rounded.trans (S.filtration_onLowDigits_le γ)

variable (n) in

theorem inner_filtration (a b : DigitProfile) :
    ⟪ζ a, ζ b⟫ = ∑ i ∈ .range n, ∫ μ, (a i μ * b i μ : ℝ) ∂periodMeasure p 𝔥 := by
  rw [inner_eq_integral, ← Profile.integral_integral_sum_superlevel]
  congr! 4 with t t'
  rw [step_filtration, step_filtration, ← digitPart_inf]
  exact S.val_digitPart n (.inf (a.antitone_superlevel _) (b.antitone_superlevel _))

theorem inner_filtration_add (a b c : DigitProfile) :
    ⟪ζ a, ζ (b + c)⟫ = ⟪ζ a, ζ b⟫ + ⟪ζ a, ζ c⟫ := by
  simp [inner_filtration, mul_add, integral_add, Profile.integrable_mul, Finset.sum_add_distrib]

theorem filtration_smul : ζ (ϱ • a) = ϱ • ζ a := by
  have inner_eq (c) : ⟪ζ (ϱ • a), ζ c⟫ = ϱ * ⟪ζ a, ζ c⟫ := by
    simp [inner_filtration, mul_assoc, integral_const_mul, Finset.mul_sum]
  apply eq_of_inner_self_le <;> simp only [CatZeroCone.inner_smul_left,
    CatZeroCone.inner_smul_right, inner_comm (ζ a), inner_eq, le_refl]

theorem filtration_zero : ζ 0 = 0 := by
  simpa using S.filtration_smul (ϱ := 0) (a := 0)

end SpectralMeasure

end ModP
