module

public import New.Zeta.PrimeSide.Defs
public import New.Lift.FullNorm.Rules

@[expose] public section

open Function Set MeasureTheory Topology ModP DigitProfile Profile Mellin
open scoped NNReal

noncomputable section

namespace FiltrationCone

variable {κ : Type} [Fintype κ] {f : κ → ℝ → ℕ}

def localPrimeSide (φ : Equiv.Perm κ) (p t : ℕ) (f : κ → ℝ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p.log t),
    ∑ k, correlation (f k ·) (f ((φ ^ (i + 1)) k) ·) (p ^ (i + 1))

theorem localPrimeSide_prodCongr {γ : Type} [Fintype γ] (φ : Equiv.Perm κ) (p t : ℕ) :
    localPrimeSide (.prodCongr (.refl γ) φ) p t (f ·.2) =
      Fintype.card γ * localPrimeSide φ p t f := by
  simp [localPrimeSide, Equiv.Perm.coe_pow, Prod.map_iterate, Fintype.sum_prod_type, Finset.mul_sum]

variable {hf : ∀ k, Measurable (f k)} {t n N : ℕ}
  (inside : ∀ k, (ofCount (f k) (hf k)).IsSupportedIn (window n 1 t))

local notation "𝟙f" => fun k => ofCount (f k) (hf k)

variable (φ : Equiv.Perm κ) (p : ℕ) {k : κ} {j l : ℕ} {μ s : ℝ}

variable (f t k μ) in

def digitsAbove : ℕ :=
  ∑ i ∈ .range (p.log t), f ((φ ^ (i + 1)).symm k) (p ^ (i + 1) * μ)

local notation "A" => digitsAbove f t φ p

section Defs

omit [Fintype κ]
variable (hf t)

include hf in
theorem measurable_digitsAbove (k) : Measurable (A k) :=
  Finset.measurable_sum _ fun _ _ => (hf _).comp (measurable_const_mul _)

variable (N)

def slope (l : ℕ) (k : κ) : Profile :=
  have := measurable_digitsAbove hf t φ p
  .ofLE
    (fun μ => ⨆ m : ℕ, if 1 < μ / p ^ m ∧ l < A ((φ ^ m) k) (μ / p ^ m) + f ((φ ^ m) k) (μ / p ^ m)
      then ramp t (μ / p ^ m) else 0)
    (.iSup fun m => .ite (by measurability) (by fun_prop) measurable_const)
    ((t : ℝ≥0) • 1) fun _ => ciSup_le fun m => (ite_le_sup ..).trans (by simp [ramp])

def polygonTail (k : κ) : Profile :=
  ∑ j ∈ .range N, (∑ l ∈ .Ico j N, slope hf t φ p l k).indicator {μ | A k μ ≤ j}
    (measurableSet_le (measurable_digitsAbove hf t φ p k) measurable_const)

end Defs

local notation "σ" => slope hf t φ p
local notation "Ψ" k:max j:max μ:max => ∑ l ∈ Finset.Ico j N, slope hf t φ p l k μ
local notation "G" => polygonTail hf t N φ p

section Pointwise

omit [Fintype κ]

include inside in
theorem digitsAbove_add_le : A k μ + f k μ ≤ n * (p.log t + 1) := by
  grw [digitsAbove, (inside _).count_le, (inside _).count_le]
  simp [mul_add, mul_comm]

theorem polygonTail_apply : G k μ = ∑ j ∈ .Ico (A k μ) N, Ψ k j μ := by
  simp only [polygonTail, sum_apply, coe_indicator, indicator_apply, ← Finset.sum_filter]
  exact Finset.sum_congr (by grind) fun _ _ => rfl

theorem slope_eq_max : σ l k μ =
    max (if 1 < μ ∧ l < A k μ + f k μ then ramp t μ else 0) (σ l (φ k) (μ / p)) := by
  have split {u : ℕ → ℝ≥0} (bounded : ∀ m, u m ≤ t) :
      ⨆ m, u m = max (u 0) (⨆ m, u (m + 1)) := by
    rw [iSup, ← Nat.range_of_succ, singleton_union]
    exact csSup_insert ⟨t, forall_mem_range.2 fun _ => bounded _⟩ (range_nonempty _)
  let term (k μ) : ℝ≥0 := if 1 < μ ∧ l < A k μ + f k μ then ramp t μ else 0
  calc ⨆ m : ℕ, term ((φ ^ m) k) (μ / p ^ m)
    _ = _ := split fun m => (ite_le_sup ..).trans (by simp [ramp])
    _ = max (term k μ) _ := by simp [term, slope, pow_succ, div_div, mul_comm]

theorem slope_div_le : σ l (φ k) (μ / p) ≤ σ l k μ := (le_max_right ..).trans (slope_eq_max ..).ge

theorem polygon_le_div (le : A k μ + f k μ ≤ j) : Ψ k j μ ≤ Ψ (φ k) j (μ / p) := by
  refine Finset.sum_le_sum fun l mem => ?_
  simp [slope_eq_max φ p (k := k), (le.trans (Finset.mem_Ico.1 mem).1).not_gt]

include inside in

theorem polygon_add_le (le : A k μ + f k μ ≤ N) (lt : j < f k μ) :
    Ψ k (A k μ + j) μ + A k μ * ramp t μ ≤ Ψ k j μ := by
  have steep (l) (mem : l ∈ Finset.Ico j (A k μ + j)) : ramp t μ ≤ σ l k μ := by
    have below : l < A k μ + f k μ := by grind
    have one_lt : 1 < μ := ((inside k).support_subset lt.ne_zero).1
    rw [slope_eq_max, ite_eq_left ⟨one_lt, below⟩]
    exact le_max_left ..
  calc _ ≤ Ψ k (A k μ + j) μ + ∑ l ∈ .Ico j (A k μ + j), σ l k μ := by
        simpa using Finset.card_nsmul_le_sum _ _ _ steep
    _ = Ψ k j μ := by rw [add_comm, Finset.sum_Ico_consecutive _ le_add_self (by omega)]

include inside in

theorem sum_ofCount_mul_polygon :
    ∑ j ∈ .range n, 𝟙f k j μ * polygon σ N 1 t k j μ = ∑ j ∈ .range (f k μ), Ψ k j μ := by
  have low : {j ∈ Finset.range n | j < f k μ} = .range (f k μ) := by grind [(inside k).count_le μ]
  simp only [ofCount_apply, boole_mul, ← Finset.sum_filter, low]
  exact Finset.sum_congr rfl fun j mem => polygon_apply.trans
    (ite_eq_left ((inside k).support_subset (Finset.mem_range.1 mem).ne_zero))

variable [Fact p.Prime]

theorem slope_le : σ l k μ ≤ (Ioi 1).indicator (ramp t) μ := ciSup_le fun m : ℕ => by
  split_ifs with term
  · have one_le : (1 : ℝ) ≤ p ^ m := one_le_pow₀ (one_lt_cast_prime p).le
    have le : μ / p ^ m ≤ μ :=
      div_le_self ((div_pos_iff_of_pos_right (by positivity)).1 (one_pos.trans term.1)).le one_le
    rw [indicator_of_mem (Set.mem_Ioi.2 (term.1.trans_le le))]
    exact min_le_min_right _ (Real.toNNReal_mono le)
  · exact zero_le

theorem polygon_le {s'} : polygon σ N s s' ≤ (N * t : ℝ≥0) • 1 := fun k => le_def.2 fun j μ => by
  have small (l) : σ l k μ ≤ t :=
    (slope_le ..).trans ((indicator_le_self ..).trans (min_le_right ..))
  calc _ ≤ ∑ _ ∈ .Ico j N, (t : ℝ≥0) := by grw [polygon_apply, ite_le_sup, small, max_zero]
    _ ≤ _ := by simp [mul_le_mul_left]

theorem slope_le_self (pos : 0 < μ) : σ l k μ ≤ μ :=
  (Real.le_toNNReal_iff_coe_le pos.le).1
    ((slope_le ..).trans ((indicator_le_self ..).trans (min_le_left ..)))

theorem digitsAbove_div_le : A (φ k) (μ / p) ≤ A k μ + f k μ := by
  have cancel (i) : (p : ℝ) ^ (i + 1) * (μ / p) = p ^ i * μ := by
    rw [pow_succ, mul_assoc, mul_div_cancel₀ _ (one_pos.trans (one_lt_cast_prime p)).ne']
  calc _ = ∑ i ∈ .range (p.log t), f ((φ ^ i).symm k) (p ^ i * μ) := by
        simp [digitsAbove, cancel, pow_succ' φ, Equiv.Perm.mul_def]
    _ ≤ ∑ i ∈ .range (p.log t + 1), f ((φ ^ i).symm k) (p ^ i * μ) := by
        simp [Finset.sum_range_succ]
    _ = _ := by simp [digitsAbove, Finset.sum_range_succ', Equiv.Perm.one_def]

theorem polygonTail_eq_zero (le : μ ≤ 1) : G k μ = 0 := by
  have zero (l) : σ l k μ = 0 := by simpa [le] using slope_le φ p (k := k) (l := l) (μ := μ)
  simp [polygonTail_apply, zero]

include inside in

theorem mul_add_polygonTail_le (hN : n * (p.log t + 1) = N) :
    f k μ * (A k μ * ramp t μ) + G k μ ≤ ∑ j ∈ .range (f k μ), Ψ k j μ + G (φ k) (μ / p) := by
  have le : A k μ + f k μ ≤ N := hN ▸ digitsAbove_add_le inside φ p
  rw [polygonTail_apply, ← Finset.sum_Ico_consecutive _ le_self_add le, ← add_assoc]
  gcongr
  · calc _ = ∑ j ∈ .range (f k μ), (Ψ k (A k μ + j) μ + A k μ * ramp t μ) := by
          simp [Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib, add_comm]
      _ ≤ _ := Finset.sum_le_sum fun j mem => polygon_add_le inside φ p le (by simpa using mem)
  · calc _ ≤ ∑ j ∈ .Ico (A k μ + f k μ) N, Ψ (φ k) j (μ / p) :=
          Finset.sum_le_sum fun j mem => polygon_le_div φ p (Finset.mem_Ico.1 mem).1
      _ ≤ _ := by grw [polygonTail_apply, digitsAbove_div_le]

end Pointwise

include inside in

theorem localPrimeSide_eq_sum_integral (le : t ≤ s) : localPrimeSide φ p t f =
    ∑ k, ∫ μ in Ioc 1 s, (f k μ * (A k μ * ramp t μ) : ℝ) ∂Real.mulHaar := by
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc one_pos s
  let m := Real.mulHaar.restrict (Ioc 1 s)
  let up (i : ℕ) (k μ) : ℝ := f ((φ ^ (i + 1)).symm k) μ
  let g (i k μ) : ℝ := f k μ * (up i k (p ^ (i + 1) * μ) * ramp t μ)
  have density (i k μ) (pos : 0 < μ) :
      up i k (p ^ (i + 1) * μ) * f k μ = (Ioc 1 s).indicator (g i k) μ / μ := by
    by_cases zero : f k μ = 0
    · simp [g, zero, indicator_apply]
    · obtain ⟨lt, le'⟩ : μ ∈ Ioc 1 (t : ℝ) := (inside _).support_subset zero
      simp [g, ramp, lt, le', le'.trans le, pos.le, field]
  have term (i k) : correlation (up i k) (f k ·) (p ^ (i + 1)) = ∫ μ, g i k μ ∂m := by
    rw [← integral_indicator measurableSet_Ioc, Real.integral_mulHaar]
    exact setIntegral_congr_fun measurableSet_Ioi (density i k)
  have integrable (i k) : Integrable (g i k) m := by
    refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (n * (n * t))
      (.of_forall fun μ => ?_)
    unfold g up
    grw [Real.norm_of_nonneg (by positivity), (inside _).count_le, (inside _).count_le,
      show ramp t μ ≤ t from min_le_right .., NNReal.coe_natCast]
  calc _ = ∑ i ∈ .range (p.log t), ∑ k, ∫ μ, g i k μ ∂m :=
        Finset.sum_congr rfl fun (i : ℕ) _ =>
          Fintype.sum_equiv (φ ^ (i + 1)) _ _ (by simp [← term, up])
    _ = ∑ k, ∫ μ, ∑ i ∈ .range (p.log t), g i k μ ∂m := by
        simp only [integral_finsetSum _ fun _ _ => integrable ..]
        exact Finset.sum_comm
    _ = _ := by simp only [g, up, m, digitsAbove, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]

variable [Fact p.Prime]

include inside in
omit [Fintype κ] in

theorem logMass_polygon (one_le : 1 ≤ t) (k) : logMass (polygon σ N t (p * t) k) =
    ∫ μ in Ioc 1 (p * t : ℝ), (G k μ : ℝ) ∂Real.mulHaar -
      ∫ μ in Ioc 1 (p * t : ℝ), (G k (μ / p) : ℝ) ∂Real.mulHaar := by
  let I (a b : ℝ) := ∫ μ in Ioc a b, (G k μ : ℝ) ∂Real.mulHaar
  have one_lt := one_lt_cast_prime p
  have pos : (0 : ℝ) < p := one_pos.trans one_lt
  have above (μ : ℝ) (lt : t < μ) : A k μ = 0 := Finset.sum_eq_zero fun (i : ℕ) _ => by
    have higher : t < p ^ (i + 1) * μ :=
      lt.trans_le (le_mul_of_one_le_left (t.cast_nonneg.trans lt.le) (one_le_pow₀ one_lt.le))
    exact notMem_support.1 fun mem => ((inside _).support_subset mem).2.not_gt higher
  have top : logMass (polygon σ N t (p * t) k) = I t (p * t) := by
    rw [logMass, (isSupportedIn_polygon k).logInner_eq_setIntegral]
    refine setIntegral_congr_fun measurableSet_Ioc fun μ mem => ?_
    simp [polygon_apply, mem, polygonTail_apply, above μ mem.1, -mem_Ioc]
  have dilate (μ : ℝ) : (Ioc 1 (p * t : ℝ)).indicator (fun μ => (G k (μ / p) : ℝ)) μ =
      (Ioc 1 (t : ℝ)).indicator (G k · : ℝ → ℝ) (μ / p) := by
    obtain le | lt := le_or_gt (μ / p) 1
    ·
      simp [indicator_apply, polygonTail_eq_zero φ p le]
    ·
      simp [indicator_apply, lt, one_lt.trans ((one_lt_div pos).1 lt), div_le_iff₀' pos]
  have moved : ∫ μ in Ioc 1 (p * t : ℝ), (G k (μ / p) : ℝ) ∂Real.mulHaar = I 1 t := by
    simp only [I, ← integral_indicator measurableSet_Ioc, dilate]
    exact Real.integral_mulHaar_comp_div pos _
  have split : I t (p * t) = I 1 (p * t) - I 1 t := by
    have := Real.isFiniteMeasure_mulHaar_restrict_Ioc one_pos (p * t)
    have period : Ioc 1 (p * t : ℝ) \ Ioc 1 t = Ioc (t : ℝ) (p * t) := by
      grind [Nat.one_le_cast]
    unfold I
    rw [← period]
    exact setIntegral_sdiff measurableSet_Ioc ((G k).integrable _)
      (Ioc_subset_Ioc_right (le_mul_of_one_le_left t.cast_nonneg one_lt.le))
  rw [top, split, moved]

include inside in

theorem localPrimeSide_add_profileMass_le (one_le : 1 ≤ t) (hN : n * (p.log t + 1) = N) :
    localPrimeSide φ p t f + profileMass (polygon σ N t (p * t)) ≤
      profileInner 𝟙f (polygon σ N 1 t) := by
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc one_pos (p * t)
  let m := Real.mulHaar.restrict (Ioc 1 (p * t : ℝ))
  have t_le : (t : ℝ) ≤ p * t := le_mul_of_one_le_left t.cast_nonneg (one_lt_cast_prime p).le
  set P := polygon σ N 1 t
  let term (k) := ∫ μ, (f k μ * (A k μ * ramp t μ) : ℝ) ∂m
  let tail (k) := ∫ μ, (G k μ : ℝ) ∂m
  let tailBelow (k) := ∫ μ, (G k (μ / p) : ℝ) ∂m
  have sheet (k) : term k ≤ logInner (𝟙f k) (P k) + tailBelow (φ k) - tail k := by
    let read (μ) : ℝ := ∑ j ∈ .range n, 𝟙f k j μ * P k j μ
    have digits : Integrable read m := integrable_finsetSum _ fun _ _ => integrable_mul ..
    have inner : logInner (𝟙f k) (P k) = ∫ μ, read μ ∂m :=
      ((inside k).mono le_rfl le_rfl t_le).logInner_eq_setIntegral _
    have read_eq (μ) : read μ = ∑ j ∈ .range (f k μ), (Ψ k j μ : ℝ≥0) := by
      rw [← sum_ofCount_mul_polygon inside, NNReal.coe_sum]
      rfl
    have step (μ) : f k μ * (A k μ * ramp t μ) ≤ read μ + G (φ k) (μ / p) - G k μ := by
      rw [read_eq, le_sub_iff_add_le]
      exact mod_cast mul_add_polygonTail_le inside φ p hN
    have moved : Integrable (fun μ => (G (φ k) (μ / p) : ℝ)) m :=
      ((G (φ k)).integrable (m.map (· / p))).comp_measurable (by fun_prop)
    calc term k ≤ ∫ μ, read μ + G (φ k) (μ / p) - G k μ ∂m :=
          integral_mono_of_nonneg (.of_forall fun μ => by positivity)
            ((digits.add moved).sub (integrable ..)) (.of_forall step)
      _ = _ := by
          rw [integral_sub (digits.fun_add moved) (integrable ..), integral_add digits moved, inner]
  calc _ = ∑ k, term k + ∑ k, (tail k - tailBelow k) := by
        simp only [localPrimeSide_eq_sum_integral inside φ p t_le, profileMass,
          logMass_polygon inside φ p one_le]
        rfl
    _ ≤ ∑ k, (logInner (𝟙f k) (P k) + tailBelow (φ k) - tail k) + ∑ k, (tail k - tailBelow k) := by
        grw [sheet]
    _ = _ := by simp [profileInner, Finset.sum_add_distrib, Equiv.sum_comp φ tailBelow]

end FiltrationCone
