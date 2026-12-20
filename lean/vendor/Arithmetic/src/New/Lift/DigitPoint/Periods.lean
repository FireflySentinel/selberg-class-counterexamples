module

public import New.Lift.DigitPoint.Sheets

@[expose] public section

open Set ModP ModP.DigitProfile MeasureTheory
open scoped NNReal

noncomputable section

namespace FiltrationCone

variable {σ : Type} {a c : σ → DigitProfile} {k : σ} {i j n p : ℕ} {q t μ : ℝ}

theorem eq_zero_of_isSupportedIn (inside : ∀ k, (a k).IsSupportedIn (window 0 t q)) : a = 0 := by
  ext k
  simp [(inside k).apply_eq_zero_of_le]

theorem exists_eq_add_smul_window (inside : ∀ k, (a k).IsSupportedIn (window (n + 1) t q)) :
    ∃ (c : _) (γ : σ → Profile),
      (∀ k, (c k).IsSupportedIn (window n t q)) ∧ a = c + γ • fun _ => window (n + 1) t q := by
  refine ⟨fun k => (a k).excessOver (a k n), (a · n), fun k => ?_, ?_⟩
  ·
    refine isSupportedIn_window_iff.2 fun j μ ne => ?_
    have lt : a k n μ < a k j μ := by simpa [tsub_eq_zero_iff_le] using ne
    have low : j < n := lt_of_not_ge fun le => lt.not_ge ((a k).antitone le μ)
    exact ⟨low, ((inside k).mem_box lt.ne_zero).2⟩
  · ext k j μ : 3
    show a k j μ = (a k j μ - a k n μ) + a k n μ * window (n + 1) t q j μ
    rw [window_apply]
    split_ifs with mem
    ·
      rw [mul_one, tsub_add_cancel_of_le ((a k).antitone (j.le_of_lt_succ mem.1) μ)]
    ·
      have zero : a k j μ = 0 := by_contra fun ne => mem ((inside k).mem_box ne)
      simp [zero]

def polygon (γ : ℕ → σ → Profile) (n : ℕ) (t q : ℝ) : σ → DigitProfile :=
  ∑ l ∈ .range n, γ l • fun _ => window (l + 1) t q

theorem smul_window_mono {γ δ : σ → Profile} (le : ∀ k, ∀ μ ∈ Ioc t q, γ k μ ≤ δ k μ) :
    γ • (fun _ : σ => window n t q) ≤ δ • fun _ => window n t q := fun k => le_def.2 fun j μ => by
  simp +contextual [window_apply, apply_ite, le, -mem_Ioc]

section Polygon

variable {γ δ : ℕ → σ → Profile}

theorem polygon_mono (le : ∀ l k, ∀ μ ∈ Ioc t q, γ l k μ ≤ δ l k μ) :
    polygon γ n t q ≤ polygon δ n t q :=
  Finset.sum_le_sum fun l _ => smul_window_mono (le l)

theorem polygon_apply :
    polygon γ n t q k j μ = if μ ∈ Ioc t q then ∑ l ∈ .Ico j n, γ l k μ else 0 := by
  have from_j : {l ∈ Finset.range n | j ≤ l} = .Ico j n := by grind
  by_cases mem : μ ∈ Ioc t q <;>
    simp [polygon, window_apply, mem, ← Finset.sum_filter, from_j, -mem_Ioc]

theorem isSupportedIn_polygon (k) : (polygon γ n t q k).IsSupportedIn (window n t q) :=
  isSupportedIn_sum (fun _ mem _ => isSupportedIn_smul_window (Finset.mem_range.1 mem) _) k

end Polygon

def stairs (p n : ℕ) (t : ℝ) : σ → DigitProfile :=
  polygon (fun _ _ => .ramp (p * t).toNNReal) n t (p * t)

theorem stairs_apply :
    stairs p n t k j μ = if μ ∈ Ioc t (p * t) then (n - j : ℕ) * μ.toNNReal else 0 := by
  simp +contextual [stairs, polygon_apply, Profile.ramp, Real.toNNReal_mono]

theorem isSupportedIn_of_le_stairs (le : a ≤ stairs p n t) (k) :
    (a k).IsSupportedIn (window n t (p * t)) :=
  (isSupportedIn_polygon k).of_le (le k)

theorem add_smul_window_le_stairs {γ : σ → Profile} (below : c ≤ stairs p n t)
    (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
    c + γ • (fun _ => window (n + 1) t (p * t)) ≤ stairs p (n + 1) t := by
  let q := p * t
  let e := Profile.ramp q.toNNReal
  have slope (k μ) (mem : μ ∈ Ioc t q) : γ k μ ≤ e μ :=
    (NNReal.le_toNNReal_of_coe_le (le k μ mem.1)).trans (le_min le_rfl (Real.toNNReal_mono mem.2))
  rw [stairs, polygon, Finset.sum_range_succ]
  exact add_le_add below (smul_window_mono slope)

theorem polygon_le_stairs {γ : ℕ → σ → Profile} (le : ∀ l k, ∀ μ > t, γ l k μ ≤ μ) :
    polygon γ n t (p * t) ≤ stairs p n t := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Finset.sum_range_succ ..).trans_le (add_smul_window_le_stairs ih (le n))

theorem exists_interlaced_le_stairs (le : a ≤ stairs p (n + 1) t) : ∃ c ≤ stairs p n t,
    (∀ k, Interlaced (a k) (c k)) ∧ ∀ k j μ, a k j μ ≤ c k j μ + μ.toNNReal := by
  let e : σ → DigitProfile := stairs p n t
  have shift (k j μ) : a k (j + 1) μ ≤ e k j μ := by simpa [e, stairs_apply] using le k (j + 1) μ
  have step (k j μ) : a k j μ ≤ e k j μ + μ.toNNReal := by
    grw [le_def.1 (le k), stairs_apply, stairs_apply]
    split_ifs
    · grw [show n + 1 - j ≤ n - j + 1 by omega, Nat.cast_succ, add_one_mul]
    · simp
  have interlaced (k) : Interlaced (a k) (a k ⊓ e k) :=
    { le j μ := min_le_left ..
      succ_le j μ := le_min ((a k).antitone j.le_succ μ) (shift k j μ) }
  have gap (k j μ) : a k j μ ≤ min (a k j μ) (e k j μ) + μ.toNNReal := by
    simp [← min_add_add_right, step]
  exact ⟨a ⊓ e, fun k j μ => min_le_right .., interlaced, gap⟩

abbrev period (q t : ℝ) (i : ℕ) : Set ℝ := Ioc (q ^ i * t) (q * (q ^ i * t))

section Prime

variable (p) [Fact p.Prime]

theorem one_lt_cast_prime : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt

theorem cast_prime_pow_pos (j : ℕ) : (0 : ℝ) < p ^ j := by positivity [one_lt_cast_prime p]

end Prime

def orbitExtension (φ : Equiv.Perm σ) (p : ℕ) (t : ℝ) : (σ → Profile) →ₗ[ℝ≥0] σ → Profile where
  toFun γ k := ⟨fun μ => if μ ≤ p * t then γ k μ else γ (φ k) (μ / p),
    .ite measurableSet_Iic (by fun_prop) (by fun_prop),
    ((γ k).2.2.union ((γ (φ k)).2.2.mono (range_comp_subset_range (· / (p : ℝ)) _))).mono
      range_ite_subset⟩
  map_add' _ _ := funext fun _ => Profile.ext fun _ => (ite_add_ite ..).symm
  map_smul' _ _ := funext fun _ => Profile.ext fun _ => (mul_ite ..).symm

theorem orbitExtension_apply (φ : Equiv.Perm σ) (γ : σ → Profile) :
    orbitExtension φ p t γ k μ = if μ ≤ p * t then γ k μ else γ (φ k) (μ / p) := rfl

@[simp] theorem orbitExtension_one (φ : Equiv.Perm σ) : orbitExtension φ p t 1 = 1 := by
  ext
  simp [orbitExtension_apply]

theorem orbitExtension_le_self [Fact p.Prime] {φ : Equiv.Perm σ} {γ : σ → Profile} (ht : 0 < t)
    (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) (lt : t < μ) : orbitExtension φ p t γ k μ ≤ μ := by
  have one_lt := one_lt_cast_prime p
  rw [orbitExtension_apply]
  split_ifs with low
  · exact le k μ lt
  · calc γ (φ k) (μ / p) ≤ μ / p := le _ _ ((lt_div_iff₀' (by positivity)).2 (not_le.1 low))
      _ ≤ μ := div_le_self (ht.trans lt).le one_lt.le

def periodStack (p : ℕ) (t : ℝ) (n r : ℕ) : DigitProfile :=
  ofCount (∑ j ∈ .range r, (period p t (if j < n then 0 else 1)).indicator 1) (by measurability)

variable {γ : σ → Profile} {r : ℕ}

local notation "θ" => periodStack p t n
local notation "𝛉" r:max => fun _ : σ => periodStack p t n r

theorem interlaced_periodStack : Interlaced (θ (r + 1)) (θ r) :=
  interlaced_ofCount fun μ => by simpa [Finset.sum_range_succ] using! indicator_le_self _ 1 μ

theorem periodStack_self : θ n = window n t (p * t) := by
  simp +contextual [periodStack, window_eq_ofCount, period, Finset.sum_congr rfl]

theorem monotone_smul_periodStack : Monotone fun r => γ • 𝛉 r :=
  monotone_nat_of_le_succ fun _ _ j μ => mul_le_mul_right (interlaced_periodStack.le j μ) _

theorem interlaced_smul_periodStack {w} (k) :
    Interlaced ((γ • 𝛉 (r + 1) + w) k) ((γ • 𝛉 r + w) k) :=
  ⟨add_le_add_left (monotone_smul_periodStack r.le_succ k) _, fun j μ => add_le_add
    (mul_le_mul_right (interlaced_periodStack.succ_le j μ) _) ((w k).antitone j.le_succ μ)⟩

variable (n p t γ) in

theorem exists_period_of_smul_periodStack_ne (φ : Equiv.Perm σ) (r w) : ∃ i : ℕ, ∀ k j μ,
    (orbitExtension φ p t γ • 𝛉 (r + 1) + w) k j μ ≠ (orbitExtension φ p t γ • 𝛉 r + w) k j μ →
      μ ∈ period p t i ∧ γ ((φ ^ i) k) (μ / p ^ i) ≠ 0 := by
  let i := if r < n then 0 else 1
  refine ⟨i, fun k j μ ne => ?_⟩
  obtain ⟨differ, weight⟩ : θ (r + 1) j μ ≠ θ r j μ ∧ orbitExtension φ p t γ k μ ≠ 0 := by
    simpa using ne
  have mem : μ ∈ period p t i := by
    contrapose differ with off
    simp [periodStack, ofCount_apply, Finset.sum_range_succ, i, off, -mem_Ioc]
  refine ⟨mem, ?_⟩
  by_cases low : r < n
  ·
    have first : μ ≤ p * t := by simpa [i, low] using mem.2
    simpa [orbitExtension_apply, i, low, first] using weight
  ·
    have second : ¬μ ≤ p * t := by simpa [i, low] using mem.1
    simpa [orbitExtension_apply, i, low, second] using weight

variable [Fact p.Prime]

theorem isPeriodSum_periodStack (ht : 0 < t) (r) : IsPeriodSum p r (θ r) := by
  simpa [periodStack] using
    IsPeriodSum.mk (.range r) Fact.out fun _ => mul_pos (cast_prime_pow_pos p _) ht

theorem periodStack_add_self (ht : 0 < t) : θ (n + n) = window n t (p * (p * t)) := by
  have le {x : ℝ} (pos : 0 < x) : x ≤ p * x := le_mul_of_one_le_left pos.le (one_lt_cast_prime p).le
  simp +contextual [window_eq_ofCount, ← Ioc_union_Ioc_eq_Ioc (le ht) (le (ht.trans_le (le ht))),
    indicator_union_of_disjoint, periodStack, Finset.sum_range_add, Finset.sum_congr rfl,
    period, ← Pi.add_def]

end FiltrationCone
