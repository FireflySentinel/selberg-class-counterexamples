module

public import New.Zeta.HeightUpperBound.Tree.Step
public import New.Zeta.HeightUpperBound.Tree.OddPullback

@[expose] public section

open CatZeroCone Finset NumberField ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightUpperBound

section Lines

variable {X : Type*} [CatZeroCone X] {m u u' : X} {ρ : ℝ}

local notation "σ" => ‖m‖ ^ 2 / 2

variable (m ρ u u') in

structure IsLinePair : Prop where
  left : ‖u‖ = ρ
  right : ‖u'‖ = ρ
  sum : u ∔ u' = m

namespace IsLinePair

variable (h : IsLinePair m u u' ρ) (a b : ℝ≥0)
include h

theorem symm : IsLinePair m u' u ρ := ⟨h.right, h.left, (coneAdd_comm ..).trans h.sum⟩

theorem inner_eq : ⟪u', a • u ∔ b • u'⟫ = a * (σ - ρ ^ 2) + b * ρ ^ 2 := by
  have splits : Splits u u' u' := by
    simp only [Splits, coneAdd_comm u, inner_self_coneAdd, inner_self, add_comm]
  rw [splits.smul_pair a b, CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
    inner_self, ← h.symm.sum, norm_coneAdd_sq, h.left, h.right]
  ring

theorem add_smul_coneAdd : (a + b) • u ∔ b • u' = a • u ∔ b • m := by
  rw [← h.symm.sum, smul_coneAdd, coneAdd_comm (a • u), coneAdd_smul_coneAdd_smul, coneAdd_comm,
    add_comm]

theorem inner_sum : ⟪u, m⟫ = σ := by simpa [h.symm.sum] using h.symm.inner_eq 1 1

theorem coneAdd {n : X} (left : ⟪m, n⟫ = 2 * ⟪u, n⟫) (right : ⟪m, n⟫ = 2 * ⟪u', n⟫) :
    u ∔ n ∔ (u' ∔ n) = m ∔ (2 : ℝ≥0) • n ∧
      2 * ‖u ∔ n‖ ^ 2 - ‖m ∔ (2 : ℝ≥0) • n‖ ^ 2 / 2 = 2 * ρ ^ 2 - σ := by
  have splits : Splits u u' n := by
    simp only [Splits, h.sum, inner_comm n]
    linarith
  constructor
  · simpa [h.sum, one_add_one_eq_two] using coneAdd_smul_coneAdd_coneAdd_smul splits 1 1
  · simp [norm_coneAdd_sq, CatZeroCone.inner_smul_right, CatZeroCone.norm_smul, left, h.left]
    ring

end IsLinePair

end Lines

section Weights

variable {K ι : Type} [Field K] [Infinite K] [Fintype ι] {M : RankModule K} {X : Type*}
  [CatZeroCone X] [WeightCone K M X] {m : X} {ρ : ℝ} {ν : ι ↪ OnePoint K} {x : ι → X}
  {w α β : ι → ℝ≥0} {t : ℝ≥0} {ξ ξ' : LimitBundleFiltration X}

local notation "σ" => ‖m‖ ^ 2 / 2
local notation "H" w:max => hnFiltration ν (w • x)

variable (m ν x w ξ) in

def IsPeak : Prop :=
  ξ.HasFiniteDegree ∧ ((∑ v, w v) / 2 - 1) * σ + 2 * ‖ξ‖ ^ 2 ≤ parabolicDegree ν (w • x) ξ

theorem IsPeak.le_parabolicDegree (peak : IsPeak m ν x w ξ) {c : ℝ≥0}
    (total : ∑ v, w v = c + 2 + c) : c * σ + 2 * ‖ξ‖ ^ 2 ≤ parabolicDegree ν (w • x) ξ := by
  grw [← peak.2, total]
  exact le_of_eq (by push_cast; ring)

section Climb

variable (norm : ∀ v, ‖x v‖ = ρ) (hα : ∑ v, α v = 2)
include hα

theorem sum_add_smul : ∑ v, (w + t • α) v = ∑ v, w v + 2 * t := by
  simp [sum_add_distrib, ← mul_sum, hα, mul_comm]

include norm

theorem sum_dist_add_smul : ∑ v, dist (((w + t • α) • x) v) ((w • x) v) = (2 * t :) * ρ := by
  simp [← smul_coneAdd_smul, dist_comm (_ ∔ _), dist_self_coneAdd, CatZeroCone.norm_smul, norm,
    ← hα, sum_mul, mul_comm (t : ℝ)]

variable (hξ : IsLinePair (const m) ξ' ξ ρ)
include hξ

theorem IsPeak.hnFiltration_add {T p q : ℝ≥0} (peak : IsPeak m ν x (w + T • α) ξ)
    (start : H w = p • ξ' ∔ q • ξ) (total : ∑ v, w v = p + q) (rise : q + 2 * T = p + 2)
    (le : t ≤ T) : H (w + t • α) = p • ξ' ∔ (q + 2 * t) • ξ := by
  obtain rfl : ‖ξ‖ = ρ := hξ.right
  have top : ∑ v, (w + T • α) v = p + 2 + p := by
    rw [sum_add_smul hα, total, add_assoc, rise, add_comm]
  have gain := calc ⟪ξ, H w⟫ + 2 * T * ‖ξ‖ ^ 2
    _ = p * (σ - ‖ξ‖ ^ 2) + q * ‖ξ‖ ^ 2 + 2 * T * ‖ξ‖ ^ 2 := by
        rw [start, hξ.inner_eq, norm_const]
    _ = p * σ + 2 * ‖ξ‖ ^ 2 := by
        rify at rise
        linear_combination ‖ξ‖ ^ 2 * rise
    _ ≤ ⟪ξ, H (w + T • α)⟫ :=
        (peak.le_parabolicDegree top).trans (parabolicDegree_le_inner_hnFiltration _ _ peak.1)
  obtain ⟨r, rfl⟩ := exists_add_of_le le
  have rest : ⟪ξ, H (w + (t + r) • α)⟫ - ⟪ξ, H (w + t • α)⟫ ≤ ‖ξ‖ * ((2 * r :) * ‖ξ‖) := by
    grw [inner_sub_inner_le, dist_hnFiltration_le, add_smul, ← add_assoc, sum_dist_add_smul norm hα]
    exact dist_nonneg
  have first : ⟪ξ, H w⟫ + (2 * t :) * ‖ξ‖ ^ 2 ≤ ⟪ξ, H (w + t • α)⟫ := by
    push_cast at gain rest ⊢
    linarith
  have near : dist (H (w + t • α)) (H w) ≤ (2 * t :) * ‖ξ‖ := by
    grw [dist_hnFiltration_le, sum_dist_add_smul norm hα]
  rw [eq_coneAdd_smul_of_dist_le near first, start, coneAdd_smul_coneAdd_smul]

theorem IsSemistable.add_of_isPeak (half : ∀ v, ⟪x v, m⟫ = σ) (hβ : ∑ v, β v = 2)
    (apart : ∀ v, α v = 0 ∨ β v = 0) (start : IsSemistable m ν x w)
    (peak : IsPeak m ν x (w + α) ξ) (peak' : IsPeak m ν x (w + α + (2 : ℝ≥0) • β) ξ')
    (le : t ≤ 1) : IsSemistable m ν x (w + t • α + t • β) := by
  obtain rfl : ‖ξ‖ = ρ := hξ.right
  obtain ⟨r, eq⟩ := exists_add_of_le le
  set c := (∑ v, w v) / 2
  have total : ∑ v, w v = c + c := (add_halves _).symm
  have total' : ∑ v, (w + α) v = c + 2 + c := by simp [sum_add_distrib, total, hα, add_right_comm]
  have bottom : H w = c • ξ' ∔ c • ξ := by rw [← smul_coneAdd, hξ.sum, ← const_smul, ← start]
  have up {s : ℝ≥0} (le : s ≤ 1) : H (w + s • α) = c • ξ' ∔ (c + 2 * s) • ξ :=
    IsPeak.hnFiltration_add norm hα hξ (by rwa [one_smul]) bottom total (by ring) le
  have top : H (w + α) = (c + 2) • ξ ∔ c • ξ' := by simpa [coneAdd_comm] using up le_rfl
  set n := (c + 2 * t) • m
  have across := calc H (w + α + t • β)
    _ = (c + 2) • ξ ∔ (c + 2 * t) • ξ' :=
        peak'.hnFiltration_add norm hβ hξ.symm top total' (by ring) (le.trans one_le_two)
    _ = (2 * r + (c + 2 * t)) • ξ ∔ (c + 2 * t) • ξ' := by
        congr 2
        linear_combination 2 * eq
    _ = (2 * r) • ξ ∔ const n := by rw [hξ.symm.add_smul_coneAdd, const_smul]
  set w' := w + t • α + t • β
  have down : w + α + t • β = w' + r • α := by
    rw [add_right_comm _ (t • β), add_assoc w (t • α), ← add_smul, ← eq, one_smul]
  have near : ∑ v, dist (((w + α + t • β) • x) v) ((w' • x) v) ≤ (2 * r :) * ‖ξ‖ := by
    rw [down, sum_dist_add_smul norm hα]
  let P (w : ι → ℝ≥0) := parabolicDegree ν (w • x) ξ
  have before := calc P (w + t • α)
    _ ≤ ⟪ξ, H (w + t • α)⟫ := parabolicDegree_le_inner_hnFiltration _ _ peak.1
    _ = c * (σ - ‖ξ‖ ^ 2) + (c + 2 * t :) * ‖ξ‖ ^ 2 := by rw [up le, hξ.inner_eq, norm_const]
    _ = c * σ + 2 * t * ‖ξ‖ ^ 2 := by push_cast; ring
  have falls := calc ((2 * r :) * ‖ξ‖ ^ 2 : ℝ)
    _ = (c * σ + 2 * ‖ξ‖ ^ 2) - (c * σ + 2 * t * ‖ξ‖ ^ 2) := by
        rify at eq ⊢
        linear_combination -2 * ‖ξ‖ ^ 2 * eq
    _ ≤ P (w + α) - P (w + t • α) := sub_le_sub (peak.le_parabolicDegree total') before
    _ = P (w + α + t • β) - P w' := by
        simp only [P, parabolicDegree, sub_sub_sub_cancel_right, ← sum_sub_distrib]
        congr! 1 with v
        obtain zero | zero := apart v <;> simp [w', zero]
  have expected : ((∑ v, w' v) / 2) • m = n := by
    rw [sum_add_smul hβ, sum_add_smul hα, total, add_assoc, add_add_add_comm, add_self_div_two]
  have sees : ∑ v, ⟪(w' • x) v, n⟫ = ‖n‖ ^ 2 := by
    rw [← inner_self]
    exact expected ▸ sum_inner_eq half _
  rw [IsSemistable, expected]
  exact hnFiltration_eq_const_of_le_sub across near falls sees.ge

end Climb

variable {ν : Option (Fin 3) ↪ OnePoint K} {x : Option (Fin 3) → X}
  (hx : Pairwise fun v w => IsLinePair m (x v) (x w) ρ)
include hx

theorem isSemistable_partner (a b : ℝ≥0) : IsSemistable m ν (x <| partner ·) (onAxes a b) := by
  have data (v) : onAxes a b v • x (partner v) =
      v.elim 0 ![a, 0, b] • x (some 0) ∔ v.elim a ![0, b, 0] • x none := by
    fin_cases v <;> simp [partner]
  rw [← (hx (Option.some_ne_none 0)).sum]
  refine isSemistable_of_eq_smul_coneAdd_smul data ?_ ?_ <;>
    simp [Fin.sum_univ_succ, ← add_assoc, add_div, ← two_mul]

theorem hnFiltration_eq_const_of_wall (wall : ∀ q, IsSemistable m ν x (onAxes (q + 1) q))
    (t : ℝ≥0) (c : Option (Fin 3) → ℝ≥0) :
    hnFiltration ν (fun v => t • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m) =
      const ((2 * t + 1 + ∑ v, c v) • m) := by
  have half (v) := (hx (exists_ne v).choose_spec.symm).inner_sum
  have join {v w} (ne : v ≠ w) := (hx ne).add_smul_coneAdd
  obtain large | small := le_total 2⁻¹ t
  ·
    obtain ⟨q, rfl⟩ := le_iff_exists_add'.1 large
    have data (v) : (q + 2⁻¹) • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m =
        onAxes (q + 1) q v • x v ∔ (onAxes 0 2⁻¹ v + c v) • m := by
      fin_cases v <;>
        simp [partner, join, coneAdd_smul_coneAdd_smul, smul_coneAdd_smul, add_assoc, ← two_mul]
    rw [funext data, (wall q).coneAdd half]
    simp [Fin.sum_univ_succ]
    ring_nf
  ·
    obtain ⟨d, eq⟩ := le_iff_exists_add'.1 small
    have data (v) : t • x v ∔ (2⁻¹ : ℝ≥0) • x (partner v) ∔ c v • m =
        onAxes (2⁻¹ + t) d v • x (partner v) ∔ (onAxes 0 t v + c v) • m := by
      fin_cases v <;>
        simp [partner, eq, coneAdd_comm (t • x _), join, coneAdd_smul_coneAdd_smul,
          smul_coneAdd_smul]
    rw [funext data, (isSemistable_partner hx _ d).coneAdd fun _ => half _]
    congr 2
    simp [Fin.sum_univ_succ]
    linear_combination eq.symm

theorem isSemistable_wall_of_isPeak {ξ : ℕ → ℕ → LimitBundleFiltration X}
    (hξ : ∀ i j, IsLinePair (const m) (ξ i 0) (ξ j 1) ρ)
    (peak : ∀ i a : ℕ, IsPeak m ν x (onAxes (2 * (i + a) + 1) (2 * i + 1)) (ξ i a)) (q : ℝ≥0) :
    IsSemistable m ν x (onAxes (q + 1) q) := by
  let A : _ → ℝ≥0 := onAxes 1 0
  let B : _ → ℝ≥0 := onAxes 0 1
  have split (a b : ℝ≥0) : onAxes a b = a • A + b • B :=
    funext fun v => by fin_cases v <;> simp [A, B]
  have apart (v) : A v = 0 ∨ B v = 0 := by fin_cases v <;> simp [A, B]
  have sum_A : ∑ v, A v = 2 := by norm_num [A, Fin.sum_univ_succ]
  have sum_B : ∑ v, B v = 2 := by norm_num [B, Fin.sum_univ_succ]
  replace peak (i a : ℕ) {w} (odd : w = (2 * (i + a) + 1 : ℝ≥0) • A + (2 * i + 1 : ℝ≥0) • B) :
      IsPeak m ν x w (ξ i a) := by
    rw [odd, ← split]
    exact peak i a
  have norm (v) : ‖x v‖ = ρ := (hx (exists_ne v).choose_spec.symm).left
  have half (v) : ⟪x v, m⟫ = σ := (hx (exists_ne v).choose_spec.symm).inner_sum
  let W (q : ℝ≥0) := (q + 1) • A + q • B
  have climb (k : ℕ) (start : IsSemistable m ν x (W k)) {q : ℝ≥0} (low : k ≤ q) (high : q ≤ k + 1) :
      IsSemistable m ν x (W q) := by
    obtain ⟨t, rfl⟩ := exists_add_of_le low
    have le : t ≤ 1 := le_of_add_le_add_left high
    obtain ⟨i, even | odd⟩ := k.even_or_odd'
    ·
      have first : IsPeak m ν x (W k + B) (ξ i 0) := peak i 0 (by subst even; module)
      have second : IsPeak m ν x (W k + B + (2 : ℝ≥0) • A) (ξ i 1) :=
        peak i 1 (by subst even; module)
      rw [show W (k + t) = W k + t • B + t • A by module]
      exact start.add_of_isPeak norm sum_B (hξ i i).symm half sum_A (fun v => (apart v).symm)
        first second le
    ·
      have first : IsPeak m ν x (W k + A) (ξ i 1) := peak i 1 (by subst odd; module)
      have second : IsPeak m ν x (W k + A + (2 : ℝ≥0) • B) (ξ (i + 1) 0) :=
        peak (i + 1) 0 (by subst odd; module)
      rw [show W (k + t) = W k + t • A + t • B by module]
      exact start.add_of_isPeak norm sum_A (hξ (i + 1) i) half sum_B apart first second le
  have integer (k : ℕ) : IsSemistable m ν x (W k) := by
    induction k with
    | zero =>
      have data : A • x = A • (x <| partner ·) :=
        funext fun v => by fin_cases v <;> simp [A, partner]
      simpa [W, IsSemistable, data] using! isSemistable_partner hx 1 0
    | succ k ih => exact_mod_cast climb k ih le_self_add le_rfl
  rw [split]
  exact climb ⌊q⌋₊ (integer _) (Nat.floor_le zero_le) (Nat.lt_floor_add_one q).le

end Weights

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {m : X} {ρ : ℝ}

local notation "σ" => ‖m‖ ^ 2 / 2

theorem isSemistable_wall {η : LimitBundleFiltration X} {Test Δ} (meets : η.MeetsConditions Test Δ)
    {y : OnePoint (𝓞 L) → X} {I : 𝓞 L} (sq_eq : I ^ 2 = -1)
    (passes : ∀ s : 𝓞 L, η.fibre (s : L) = y s) (sees : σ ≤ ⟪η, const m⟫)
    (tests : ∀ s, Test s (y s) (ρ ^ 2)) (hy : Pairwise fun s s' => IsLinePair m (y s) (y s') ρ)
    (degree : Δ ≤ 2 * ρ ^ 2 - σ) (q : ℝ≥0) :
    IsSemistable m (fourMarkedPoints L) (y ∘ fourMarkedPoints _) (onAxes (q + 1) q) := by
  let e (i a : ℕ) : _ → ℝ≥0 := onAxes (2 * (i + a) + 1) (2 * i + 1)
  let d (i a : ℕ) : ℝ := 4 * i + 2 * a + 1
  have pullback (i a : ℕ) : ∃ φ : RationalMap L,
      (η.pullback φ).fibre (I : L) = y ((-1) ^ a * I :) ∧
      ∑ v, e i a v * ρ ^ 2 - d i a * Δ ≤
        parabolicDegree (fourMarkedPoints L) (e i a • y ∘ fourMarkedPoints _) (η.pullback φ) := by
    obtain ⟨φ, fibre, tested⟩ := meets.exists_le_parabolicDegree sq_eq i a
    exact ⟨φ, fibre.trans (passes _), tested _ _ fun _ => tests _⟩
  choose φ fibre bound using pullback
  let ξ (i a) := η.pullback (φ i a)
  have finite (i a) : (ξ i a).HasFiniteDegree := meets.finite.pullback _
  have norm (i a) : ‖ξ i a‖ = ρ := by
    rw [← norm_fibre _ (I : L), fibre, (hy (OnePoint.coe_ne_infty _)).left]
  have half (i a) : σ ≤ ⟪ξ i a, const m⟫ := sees.trans (η.inner_const_le_inner_pullback ..)
  have sum (i j) : const m = ξ i 0 ∔ ξ j 1 := by
    have apart := calc ⟪ξ i 0, ξ j 1⟫
      _ ≤ ⟪(ξ i 0).fibre (I : L), (ξ j 1).fibre (I : L)⟫ :=
          inner_le_inner_fibre _ (fibre_eq_limitFibre ..).symm
      _ = ⟪y I, y (-I :)⟫ := by simp [ξ, fibre]
      _ = σ - ρ ^ 2 := by
          simpa using (hy (OnePoint.coe_injective.ne (by grind : -I ≠ I))).inner_eq 1 0
    refine eq_coneAdd_of_norm_sq_add_le_inner ?_
    simp only [norm_const, norm, inner_comm (const m)]
    linarith [half i 0, half j 1]
  refine isSemistable_wall_of_isPeak (hy.comp_of_injective (fourMarkedPoints _).injective)
    (fun i j => ⟨norm i 0, norm j 1, (sum i j).symm⟩) (fun i a => ⟨finite i a, ?_⟩) q
  have total : ∑ v, (e i a v : ℝ) = 2 * d i a + 2 := by
    simp [e, d, Fin.sum_univ_succ]
    ring
  calc ((∑ v, e i a v) / 2 - 1) * σ + 2 * ‖ξ i a‖ ^ 2
    _ = (2 * d i a + 2) * ρ ^ 2 - d i a * (2 * ρ ^ 2 - σ) := by
        rw [NNReal.coe_sum, total, norm]
        ring
    _ ≤ ∑ v, e i a v * ρ ^ 2 - d i a * Δ := by grw [← sum_mul, total, degree]
    _ ≤ _ := bound i a

end HeightUpperBound
