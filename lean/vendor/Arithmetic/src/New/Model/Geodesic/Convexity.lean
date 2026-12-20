module

public import Lib.Combinatorics.FermionSplit
public import Lib.LinearAlgebra.Rank.Factorization
public import New.Model.Geodesic.RandomPoint

@[expose] public section

open Finset Filter Real
open Fintype (card)

namespace Tensor.Functional

open TensorClass Partitions RandomPoint

variable {K : Type} [ValuedSeminormedRing K] {P : Type} {r : ℝ} {F : Functional K P}
    {p c c' q : P}

section Crossing

variable {A W : Type} [Fintype A] [Fintype W]

variable (K) in

noncomputable abbrev fourLegs (M : Matrix (A × W) (A × W) ℤ) : TensorClass K (Fin 4) :=
  classOf (((single A 0).prod (single W 1)).prod ((single A 2).prod (single W 3)))
    fun z => M z.1 z.2

variable (F)

theorem wire_add_wire_le_fourLegs_one [DecidableEq A] [DecidableEq W] :
    wire K 0 2 A + wire K 1 3 W ≤ fourLegs K (1 : Matrix (A × W) _ ℤ) := by
  have diagonal (a a' : A × W) (ne : ((1 : Matrix _ _ ℤ) a a' : K) ≠ 0) : a = a' := by
    by_contra off
    simp [Matrix.one_apply_ne off] at ne
  simp only [wire, ghz]
  refine IsSimulatedBy.of_injective (h := fun a => (a, a)) (fun _ _ => congrArg Prod.fst)
    ?weights (fun z ne _ => ⟨z.1, Prod.ext rfl (diagonal _ _ ne)⟩) ?legs
  case weights => simp
  case legs => simp +contextual

theorem comap_fourLegs_partialTranspose (M : Matrix (A × W) (A × W) ℤ) (p q m c : P) :
    F.comap ![p, m, q, c] (fourLegs K M) =
      F.comap ![q, m, p, c] (fourLegs K M.partialTranspose) := by
  let swap : Function.End ((A × W) × A × W) := fun ((a, w), a', w') => ((a', w), a, w')
  have involutive : Function.Involutive swap := fun _ => rfl
  refine congrArg F (classOf_congr involutive.toPerm (fun _ => rfl) ?_)
  simp [swap, Fin.forall_fin_succ, and_left_comm]

theorem comap_fourLegs_le (M : Matrix (A × W) (A × W) ℤ) :
    F.comap ![p, p, c, c] (fourLegs K M) ≤ exp (F.dist p c * log M.rank) := by
  obtain ⟨u, w, factor⟩ := M.exists_mul_eq_of_rank_le le_rfl
  have eq : (fun z => (M z.1 z.2 : K)) = ∑ b, (u · b : _ → K) ⊠ (w b ·) :=
    funext fun z => by simpa [Matrix.mul_apply] using congr(($factor.symm z.1 z.2 : K))
  let G := F.comap ![p, c]
  let κ : Partitions (Fin 2) _ := (single (A × W) 0).prod (single (A × W) 1)
  have vector (v) (μ : A × W → ℤ) : G (classOf (single _ v) (μ ·)) ≤ 1 :=
    G.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) v)
  have rank_one (b) : G (classOf κ ((u · b) ⊠ (w b ·))) ≤ 1 := by
    grw [classOf_prod, apply_add, vector, one_mul, vector]
    exact G.nonneg _
  calc _ = G (classOf κ fun z => M z.1 z.2) := by
        refine congrArg F (classOf_congr (.refl _) (by simp) ?_)
        simp [κ, Prod.ext_iff, imp_and, and_assoc, Fin.forall_fin_succ]
    _ ≤ 1 * exp (F.dist p c * log (card (Fin M.rank))) := by
        rw [eq]
        exact F.apply_sum_le ![p, c] univ zero_le_one fun b _ => rank_one b
    _ = _ := by simp

end Crossing

theorem IsMeanExtension.dist_along_mul_log_two_le {G} (hG : F.IsMeanExtension G)
    (hr : r ∈ Set.Icc 0 1) {d β : ℝ} (left : F.dist p c ≤ r * d) (right : F.dist c q ≤ (1 - r) * d)
    (hβ : β ∈ Set.Ioc 0 1) :
    G.dist (of c) (along p q r) * log 2 ≤ 24 / β * (d - F.dist p q) + β * d := by
  set δ := G.dist (of c) (along p q r)
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have nonneg : 0 ≤ d := by linarith [F.dist_nonneg p q]
  obtain ⟨hr₀, hr₁, hβ₀⟩ : 0 ≤ r ∧ 0 ≤ 1 - r ∧ 0 < β := by simp [hr.1, hr.2, hβ.1]
  let y (v) := along (![p, p, c, c] v) (![c, q, q, c] v) r
  let ℓ := G.dist (y 0) (y 2)
  have long := calc F.dist p q
    _ ≤ G.dist (of p) (y 0) + ℓ + G.dist (y 2) (of q) := by
        grw [← G.dist_triangle, ← G.dist_triangle, hG.dist_of]
    _ = r * F.dist p c + ℓ + (1 - r) * F.dist c q := by
        simp [y, (hG.isBetween_along hr ..).left, (hG.isBetween_along hr ..).right, hG.dist_of]
    _ ≤ r * (r * d) + ℓ + (1 - r) * ((1 - r) * d) := by gcongr
  have deficit : 2 * (r * (1 - r)) * d - ℓ ≤ d - F.dist p q := by linear_combination long
  refine le_of_frequently_nat_mul_le_add_log (c := 0) (d := G.ghzRate y * 4)
    ((Fermion.eventually_exists_crossingDecomposition hβ).frequently.mono ?_)
  intro n ⟨A, _, _, _, T, heavy, sum_eq, thin⟩
  set α := log (card A)
  replace heavy : α ≤ n * (24 / β) := heavy
  replace thin (i) : log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * α + β * n := thin i
  have term (i) : G.comap y (fourLegs K (T i)) ≤ exp (r * (1 - r) * d * (2 * α + β * n)) := by
    have first : F.comap ![p, p, c, c] (fourLegs K (T i)) ≤ exp (r * d * log (T i).rank) := by
      grw [← left, comap_fourLegs_le]
    have last : F.comap ![c, q, q, c] (fourLegs K (T i)) ≤
        exp ((1 - r) * d * log (T i).partialTranspose.rank) := by
      grw [← right, comap_fourLegs_partialTranspose, comap_fourLegs_le, F.dist_comm]
    refine (hG.comap_along_le hr first last).trans (exp_le_exp.2 ?_)
    linear_combination r * (1 - r) * d * thin i
  have total : ℓ * α + δ * (n * log 2) ≤
      r * (1 - r) * d * (2 * α + β * n) + G.ghzRate y * 4 * log (n + 1) := exp_le_exp.1 <| calc
    _ = G.comap y (wire K 0 2 A + wire K 1 3 (Fin n → Fin 2)) := by
        simp [y, ℓ, δ, α, G.dist_comm (of c), exp_add]
    _ ≤ G.comap y (fourLegs K (∑ i, T i)) := by
        rw [sum_eq]
        exact (G.comap y).isAsympMonotone.monotone wire_add_wire_le_fourLegs_one
    _ ≤ exp _ * exp (G.ghzRate y * log (card (Fin _))) := by
        simpa only [fourLegs, sum_fn, Matrix.sum_apply, Int.cast_sum] using!
          G.apply_sum_le y univ (exp_nonneg _) fun i _ => term i
    _ = _ := by simp [← exp_add, mul_assoc]
  set error := G.ghzRate y * 4 * log (n + 1)
  calc n * (δ * log 2)
    _ ≤ (2 * (r * (1 - r)) * d - ℓ) * α + r * (1 - r) * (β * d * n) + error := by
        linear_combination total
    _ ≤ (d - F.dist p q) * (n * (24 / β)) + 1 * (β * d * n) + error := by
        gcongr
        bound
    _ = _ := by ring

theorem uniform_convexity (hr : r ∈ Set.Icc 0 1) {d : ℝ}
    (hc : F.dist p c ≤ r * d ∧ F.dist c q ≤ (1 - r) * d)
    (hc' : F.dist p c' ≤ r * d ∧ F.dist c' q ≤ (1 - r) * d) :
    F.dist c c' ^ 2 ≤ 32 ^ 2 * d * (d - F.dist p q) := by
  set δ := F.dist c c'
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have near : δ ≤ d := by
    linarith [F.dist_triangle c p c', F.dist_triangle c q c', F.dist_comm c p, F.dist_comm q c']
  obtain zero | pos : δ = 0 ∨ 0 < δ := (F.dist_nonneg ..).eq_or_lt'
  · simpa [zero] using mul_nonneg (by linarith : 0 ≤ 32 ^ 2 * d) detour
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m := along p q r
  have hd : 0 < d := by linarith
  let β := δ / (4 * d)
  have hβ : β ∈ Set.Ioc 0 1 := ⟨by positivity, by bound⟩
  have bound := calc δ * log 2
    _ ≤ (G.dist (of c) m + G.dist (of c') m) * log 2 := by
        grw [G.dist_comm (of c'), ← G.dist_triangle, hG.dist_of]
    _ ≤ 2 * (24 / β * (d - F.dist p q) + β * d) := by
        linarith [hG.dist_along_mul_log_two_le hr hc.1 hc.2 hβ,
          hG.dist_along_mul_log_two_le hr hc'.1 hc'.2 hβ]
    _ = 192 * d * (d - F.dist p q) / δ + δ / 2 := by
        simp only [β]
        field
  rw [← sub_le_iff_le_add, le_div_iff₀ pos] at bound
  nlinarith [log_two_gt_d9, sq_nonneg δ]

variable (F)

theorem comap_le_of_isBetween {V : Type} (x : TensorClass K V) {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.comap e x ≤ F.comap a x ^ (1 - r) * F.comap c x ^ r := by
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m (v) := along (a v) (c v) r
  have same (v) : G.dist (m v) (of (e v)) = 0 := by
    obtain ⟨left, right⟩ := hG.isBetween_along hr (a v) (c v)
    simpa using uniform_convexity hr ⟨left.le, right.le⟩
      (by simp [hG.dist_of, (h v).left, (h v).right])
  obtain ⟨Q, b, moved⟩ : ∃ Q : Finset V, ∃ b, ∀ y y',
      G.comap y' x ≤ G.comap y x * exp (∑ v : Q, b * G.dist (y v) (y' v)) :=
    (exists_le_mul_exp_sum_dist _ x).imp fun _ => .imp fun _ h => h.2 G
  have constant (y) : F.comap y x = G.comap (of ∘ y) x := by rw [← hG.comap_eq, comap_comap]
  obtain zero | value : F.comap e x = 0 ∨ 0 < F.comap e x := (nonneg ..).eq_or_lt'
  · exact zero.trans_le (by bound)
  have pos (y) : 0 < F.comap y x := by
    rw [constant] at value ⊢
    exact pos_of_mul_pos_left (value.trans_le (moved ..)) (exp_nonneg _)
  calc F.comap e x ≤ G.comap m x := by simpa [constant, same] using moved m (of ∘ e)
    _ ≤ exp ((1 - r) * log (F.comap a x) + r * log (F.comap c x)) :=
        hG.comap_along_le hr (le_exp_log _) (le_exp_log _)
    _ = _ := by simp [rpow_def_of_pos, pos, exp_add, mul_comm]

theorem ghzRate_le_of_isBetween {V : Type} [Fintype V] [Nonempty V] {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.ghzRate e ≤ (1 - r) * F.ghzRate a + r * F.ghzRate c := by
  simpa [comap_ghz, ← exp_mul, ← exp_add, mul_right_comm _ (log 2), ← add_mul, log_pos, mul_comm r,
    mul_comm (1 - r)] using F.comap_le_of_isBetween (ghz Bool) hr h

theorem dist_le_of_isBetween {p c q p' c' q' : P} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : F.IsBetween r p c q) (h' : F.IsBetween r p' c' q') :
    F.dist c c' ≤ (1 - r) * F.dist p p' + r * F.dist q q' :=
  F.ghzRate_le_of_isBetween hr (Fin.forall_fin_two.2 ⟨h, h'⟩)

end Tensor.Functional
