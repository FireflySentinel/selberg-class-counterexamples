module

public import New.ModP.DigitProfile.Window

@[expose] public section

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace ModP

def logInner (a b : DigitProfile) : ℝ := ∫ μ, ∑' i, (a i μ * b i μ : ℝ) ∂Real.mulHaar

def logMass (a : DigitProfile) : ℝ := logInner a 1

def lebesgueWeight (a : DigitProfile) : ℝ := ∫ μ in Ioi 0, ∑' i, (a i μ : ℝ)

namespace DigitProfile

variable {a b : DigitProfile} {n j : ℕ} {lo hi : ℝ}

theorem logInner_comm (a b : DigitProfile) : logInner a b = logInner b a := by
  simp only [logInner, mul_comm]

theorem logInner_smul_right (a b : DigitProfile) (c : ℝ≥0) :
    logInner a (c • b) = c * logInner a b := by
  simp [logInner, ← integral_const_mul, ← tsum_mul_left, mul_left_comm]

theorem logInner_eq_lebesgueWeight (h : ∀ j μ, a j μ ≠ 0 → (b j μ : ℝ) = μ) :
    logInner a b = lebesgueWeight a := by
  have mul_eq (j μ) : (a j μ * b j μ : ℝ) = a j μ * μ := by
    by_cases zero : a j μ = 0 <;> simp [zero, h j μ]
  simp only [logInner, mul_eq, tsum_mul_right, Real.integral_mulHaar]
  exact setIntegral_congr_fun measurableSet_Ioi fun μ pos => mul_div_cancel_right₀ _ (ne_of_gt pos)

theorem IsSupportedIn.ramp_eq (h : a.IsSupportedIn (window n lo hi)) (pos : 0 < lo) (j μ)
    (ne : a j μ ≠ 0) :
    (Profile.ramp hi.toNNReal μ : ℝ) = μ := by
  obtain ⟨-, lt, le⟩ := h.mem_box ne
  simp [Profile.ramp, le, (pos.trans lt).le]

theorem logInner_onLowDigits (j : ℕ) (γ : Profile) (b : DigitProfile) :
    logInner (onLowDigits j γ) b = ∫ μ, γ μ * ∑ i ∈ .range j, (b i μ : ℝ) ∂Real.mulHaar := by
  refine integral_congr_ae (.of_forall fun μ => (tsum_eq_sum (s := .range j) ?_).trans ?_)
  · simp +contextual [not_lt.2]
  · simp +contextual [Finset.mul_sum, Finset.sum_congr rfl]

theorem logMass_window (hlo : 0 < lo) (hhi : lo ≤ hi) :
    logMass (window j lo hi) = j * Real.log (hi / lo) := by
  simp [logMass, window, logInner_onLowDigits, integral_mul_const, integral_indicator, Measure.real,
    Real.mulHaar_Ioc hlo (hlo.trans_le hhi), Real.log_nonneg ((one_le_div hlo).2 hhi),
    mul_comm (j : ℝ)]

section Stack

variable {p r : ℕ} {f : ℝ → ℕ}

theorem tsum_ofCount (hf : Measurable f) (μ : ℝ) : ∑' i, (ofCount f hf i μ : ℝ) = f μ := by
  rw [tsum_eq_sum (s := .range (f μ)) (by simp [ofCount_apply])]
  simp +contextual [ofCount_apply, apply_ite NNReal.toReal, Finset.filter_true_of_mem]

theorem _root_.FiltrationCone.IsPeriodSum.logMass_eq (h : FiltrationCone.IsPeriodSum p r a) :
    logMass a = r * Real.log p := by
  obtain @⟨_, s, t, prime, pos⟩ := h
  have measure (i) : Real.mulHaar (Ioc (t i) (p * t i)) = .ofReal (Real.log p) := by
    rw [Real.mulHaar_Ioc (pos i) (by positivity [pos i, prime.pos]),
      mul_div_cancel_right₀ _ (pos i).ne']
  calc _ = ∫ μ, ∑ i ∈ s, (Ioc (t i) (p * t i)).indicator (fun _ => (1 : ℝ)) μ ∂Real.mulHaar := by
        simp [logMass, logInner, tsum_ofCount, indicator_apply]
    _ = _ := by
        rw [integral_finsetSum _ fun i _ =>
          (integrableOn_const (by simp [measure])).integrable_indicator measurableSet_Ioc]
        simp [Measure.real, measure, Real.log_natCast_nonneg]

end Stack

theorem IsSupportedIn.logInner_eq_setIntegral (h : a.IsSupportedIn (window n lo hi))
    (b : DigitProfile) :
    logInner a b = ∫ μ in Ioc lo hi, ∑ i ∈ .range n, (a i μ * b i μ : ℝ) ∂Real.mulHaar := by
  have zero (μ) (off : μ ∉ Ioc lo hi) (i) : a i μ = 0 := by_contra fun ne => off (h.mem_box ne).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by simp +contextual [zero, -mem_Ioc])]
  exact integral_congr_ae (.of_forall fun μ =>
    tsum_eq_sum (by simp +contextual [h.apply_eq_zero_of_le]))

theorem IsSupportedIn.logInner_eq_sum (h : a.IsSupportedIn (window n lo hi))
    [IsFiniteMeasure (Real.mulHaar.restrict (Ioc lo hi))] (b : DigitProfile) :
    logInner a b = ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (a i μ * b i μ : ℝ) ∂Real.mulHaar := by
  rw [h.logInner_eq_setIntegral, integral_finsetSum _ fun i _ => (a i).integrable_mul _ _]

end DigitProfile

end ModP

namespace FiltrationCone

open ModP DigitProfile

variable {κ : Type} [Fintype κ] {a b v : κ → DigitProfile}

def profileInner (a b : κ → DigitProfile) : ℝ := ∑ k, logInner (a k) (b k)

abbrev profileNorm (a : κ → DigitProfile) : ℝ := √(profileInner a a)

def profileMass (a : κ → DigitProfile) : ℝ := ∑ k, logMass (a k)

theorem profileInner_comm (a b : κ → DigitProfile) : profileInner a b = profileInner b a :=
  Finset.sum_congr rfl fun k _ => logInner_comm (a k) (b k)

theorem profileInner_nonneg (a b : κ → DigitProfile) : 0 ≤ profileInner a b := by
  unfold profileInner logInner
  positivity

@[simp] theorem profileInner_zero_left : profileInner 0 a = 0 := by simp [profileInner, logInner]

@[simp] theorem profileInner_zero_right : profileInner a 0 = 0 := by simp [profileInner, logInner]

theorem profileNorm_sq : profileNorm a ^ 2 = profileInner a a :=
  Real.sq_sqrt (profileInner_nonneg a a)

theorem exists_profileInner_eq (ha : IsCompactlySupported a) : ∃ L : (κ → ℕ → Profile) →+o ℝ,
    ∀ c ≤ a, ∀ b, profileInner c b = L fun k i => c k i * b k i :=
  let @IsCompactlySupported.mk _ _ n lo hi pos inside := ha
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc pos hi
  ⟨{ toFun γ := ∑ k, ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (γ k i μ : ℝ) ∂Real.mulHaar
     map_zero' := by simp
     map_add' := by simp [integral_add, Profile.integrable, Finset.sum_add_distrib]
     monotone' _ _ le := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      integral_mono (Profile.integrable ..) (Profile.integrable ..) (le k i) },
    fun _ le b => Finset.sum_congr rfl fun k _ => ((inside k).of_le (le k)).logInner_eq_sum (b k)⟩

theorem profileInner_add_right (ha : IsCompactlySupported a) :
    profileInner a (b + v) = profileInner a b + profileInner a v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  simp [eq _ le_rfl, mul_add, ← map_add, Pi.add_def]

theorem profileInner_add_left (h : IsCompactlySupported (a + b)) :
    profileInner (a + b) v = profileInner a v + profileInner b v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq h
  rw [eq _ le_rfl, eq a (by simp), eq b (by simp), ← map_add]
  simp [add_mul, Pi.add_def]

theorem profileInner_sum_left {ι : Type*} {S : Finset ι} {a : ι → κ → DigitProfile}
    (h : IsCompactlySupported (∑ i ∈ S, a i)) :
    profileInner (∑ i ∈ S, a i) b = ∑ i ∈ S, profileInner (a i) b := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _ ih =>
    simp only [Finset.sum_cons] at h ⊢
    rw [profileInner_add_left h, ih (h.of_le (by simp))]

theorem profileInner_smul_right {c : ℝ≥0} : profileInner a (c • b) = c * profileInner a b := by
  simp [profileInner, logInner_smul_right, Finset.mul_sum]

theorem profileInner_smul_left {c : ℝ≥0} : profileInner (c • a) b = c * profileInner a b := by
  rw [profileInner_comm, profileInner_smul_right, profileInner_comm]

theorem profileInner_smul_smul {c : ℝ≥0} :
    profileInner (c • a) (c • b) = c ^ 2 * profileInner a b := by
  rw [profileInner_smul_left, profileInner_smul_right, sq, mul_assoc]

theorem profileNorm_smul {c : ℝ≥0} : profileNorm (c • a) = c * profileNorm a := by
  simp [profileNorm, profileInner_smul_smul]

theorem profileInner_one_right : profileInner a 1 = profileMass a := rfl

@[simp] theorem profileInner_sumElim {κ' : Type} [Fintype κ'] (a' b' : κ' → DigitProfile) :
    profileInner (Sum.elim a a') (Sum.elim b b') = profileInner a b + profileInner a' b' :=
  Fintype.sum_sum_type _

theorem profileInner_mono {a' : κ → DigitProfile} (ha : IsCompactlySupported a)
    (le : a' ≤ a) (le' : b ≤ v) : profileInner a' b ≤ profileInner a v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  rw [eq a' le, eq a le_rfl]
  exact L.monotone' fun k j μ => mul_le_mul' (le k j μ) (le' k j μ)

theorem profileInner_self_le_of_le_smul {s : ℝ≥0} (hv : IsCompactlySupported v)
    (le : a ≤ s • v) : profileInner a a ≤ s ^ 2 * profileInner v v :=
  (profileInner_mono (hv.smul s) le le).trans_eq profileInner_smul_smul

theorem profileInner_sub_le_sub {c : κ → DigitProfile} (ha : IsCompactlySupported a)
    (hc : c ≤ a) (le : ∀ k j μ, a k j μ ≠ c k j μ → b k j μ ≤ v k j μ) :
    profileInner a b - profileInner c b ≤ profileInner a v - profileInner c v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  simp only [eq _ le_rfl, eq _ hc, sub_le_sub_iff, ← map_add]
  refine L.monotone' fun k j μ => ?_
  obtain same | ne := eq_or_ne (a k j μ) (c k j μ)
  · simp [same, add_comm]
  · simpa [add_comm] using mul_add_mul_le_mul_add_mul (hc k j μ) (le k j μ ne)

theorem profileInner_le_profileInner_of_le_on_support (ha : IsCompactlySupported a)
    (le : ∀ k j μ, a k j μ ≠ 0 → b k j μ ≤ v k j μ) :
    profileInner a b ≤ profileInner a v := by
  simpa using profileInner_sub_le_sub ha zero_le le

open Filter Topology in

theorem tendsto_profileInner {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {a' b' : ι → κ → DigitProfile} (hv : IsCompactlySupported v)
    (a_le : a ≤ v) (le : ∀ n, a' n ≤ v) (le' : ∀ n, b' n ≤ v)
    (lim : ∀ᵐ μ, ∀ k i, Tendsto (a' · k i μ) l (𝓝 (a k i μ)))
    (lim' : ∀ᵐ μ, ∀ k i, Tendsto (b' · k i μ) l (𝓝 (b k i μ))) :
    Tendsto (fun n => profileInner (a' n) (b' n)) l (𝓝 (profileInner a b)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  obtain @⟨n, lo, hi, pos, inside⟩ := hv
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc pos hi
  have dominated (i n μ) : ‖(a' n k i μ * b' n k i μ : ℝ)‖ ≤ v k i μ * v k i μ := by
    simpa using mod_cast mul_le_mul' (le n k i μ) (le' n k i μ)
  have limit (i) : ∀ᵐ μ ∂Real.mulHaar,
      Tendsto (fun n => (a' n k i μ * b' n k i μ : ℝ)) l (𝓝 (a k i μ * b k i μ)) := by
    filter_upwards [Real.mulHaar_absolutelyContinuous.ae_le (lim.and lim')] with μ ⟨left, right⟩
    exact_mod_cast (left k i).mul (right k i)
  simp only [((inside k).of_le (le _ k)).logInner_eq_sum,
    ((inside k).of_le (a_le k)).logInner_eq_sum]
  exact tendsto_finsetSum _ fun i _ => tendsto_integral_filter_of_dominated_convergence _
    (.of_forall (by fun_prop)) (.of_forall fun n => .of_forall (dominated i n))
    (Profile.integrable_mul ..) (ae_restrict_of_ae (limit i))

theorem profileInner_congr (h : ∀ k j μ, a k j μ ≠ 0 → b k j μ = v k j μ) :
    profileInner a b = profileInner a v := by
  have mul_eq (k j μ) : (a k j μ * b k j μ : ℝ) = a k j μ * v k j μ := by
    by_cases zero : a k j μ = 0 <;> simp [zero, h k j μ]
  simp only [profileInner, logInner, mul_eq]

theorem profileInner_eq_profileMass (h : ∀ k, (a k).IsSupportedIn (b k)) :
    profileInner a b = profileMass a :=
  profileInner_congr h

theorem IsPeriodSum.profileInner_self_le {p r θ} {s : ℝ≥0} (h : IsPeriodSum p r θ)
    (le : a ≤ s • fun _ => θ) :
    profileInner a a ≤ s ^ 2 * (Fintype.card κ * (r * Real.log p)) := by
  simpa [profileInner_eq_profileMass fun _ => h.eq_one, profileMass, h.logMass_eq] using
    profileInner_self_le_of_le_smul (isCompactlySupported_of_isPeriodSum fun _ => h) le

end FiltrationCone
