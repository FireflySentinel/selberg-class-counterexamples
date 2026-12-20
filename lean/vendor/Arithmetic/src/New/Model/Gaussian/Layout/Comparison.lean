module

public import Lib.Analysis.TensorPowerTrick
public import Lib.Entropy.MethodOfTypes
public import Lib.Growth.Logarithm
public import New.Model.Gaussian.Layout.Basic

@[expose] public section

open Finset Tensor Real Filter Topology Discrete
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω ι : Type} [ValuedSeminormedRing K] [Fintype Ω]
    (F : GeodesicFunctional K)
  {L L' : Layout Ω} {μ : Ω → K} {b : ℝ}

theorem rpow_le_size_of_smul_add [F.IsHomogeneous] {t : ℝ} (ht : 0 < t) (c : Plane)
    (h : ∀ p, L'.partitionAt (t • p + c) ≤ L.partitionAt p) : L.size F μ ^ t ≤ L'.size F μ := by
  refine le_of_tendsto' ((tendsto_size F L μ).rpow_const (.inr ht.le)) fun P => ?_
  calc F (L.tensorOn μ P) ^ t = F.comap (t • · + c) (L.tensorOn μ P) := by
        simpa [F.comap_add_const] using!
          (GeodesicFunctional.IsHomogeneous.comap_smul (F := F) id _ ht).symm
    _ ≤ _ := comap_le_size F fun p => (h p).trans (Partitions.le_restrict p)

theorem size_le_of_add [F.IsHomogeneous] (c : Plane)
    (h : ∀ p, L'.partitionAt (p + c) ≤ L.partitionAt p) : L.size F μ ≤ L'.size F μ := by
  simpa using rpow_le_size_of_smul_add F one_pos c (by simpa using h)

theorem convexOn_size {E : Type} [AddCommMonoid E] [SMul ℝ E] {L : E → Layout Ω}
    (h : ∀ x y θ θ', θ + θ' = 1 → (L x).mean (L y) θ θ' ≤ (L (θ • x + θ' • y)).partitionAt) :
    ConvexOn ℝ .univ fun x => (L x).size F μ :=
  ⟨convex_univ, fun x _ y _ θ θ' hθ hθ' sum =>
    (size_le_rpow_mul_rpow F hθ hθ' sum (h x y θ θ' sum)).trans
      (geom_mean_le_arith_mean2_weighted hθ hθ' (size_nonneg ..) (size_nonneg ..) sum)⟩

theorem size_ite_le_of_compl {E : Ω → Prop} [DecidablePred E] (all : L.size F μ ≤ b)
    (rest : L.size F (fun s => if E s then 0 else μ s) ≤ b) :
    L.size F (fun s => if E s then μ s else 0) ≤ b * exp (F.ghzRateOn L.support * log 2) := by
  set ν := fun s => if E s then 0 else μ s
  have negative : L.size F ((-1 : K) • ν) ≤ b :=
    (size_smul_le F L (-1) ν).trans (by simpa using rest)
  calc _ = L.size F (∑ i, ![μ, (-1 : K) • ν] i) :=
        congrArg _ (funext fun s => by by_cases h : E s <;> simp [ν, h])
    _ ≤ _ := size_sum_le_mul_exp_rate_of_size_le F _ _ ((size_nonneg ..).trans all)
        fun i _ => by fin_cases i <;> assumption

variable [Fintype ι]

theorem size_le_of_types {T : ℕ → Type} [∀ n, DecidableEq (T n)]
    (τ : ∀ {n : ℕ}, (Fin n → Ω) → T n)
    (hτ : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Ω), τ (σ • s) = τ s) (hb : 0 ≤ b)
    (h : ∀ n (w : Fin n → Ω),
      (L.pow n).size F (fun s => if τ s = τ w then ∏ l, μ (s l) else 0) ≤ b ^ n) :
    L.size F μ ≤ b := by
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRateOn L.support * card Ω) hb fun n _ => ?_
  let types := univ.image (τ (n := n))
  have few : log #types ≤ card Ω * log (n + 1) := by
    simpa using log_natCast_le_log_natCast (card_image_le_of_smul hτ)
  calc L.size F μ ^ n
    _ = (L.pow n).size F (∑ i ∈ types, fun s => if τ s = i then ∏ l, μ (s l) else 0) := by
        simp [types, sum_fn, size_pow]
    _ ≤ b ^ n * exp (F.ghzRateOn L.support * log #types) :=
        size_sum_le_mul_exp_rate_of_size_le F _ _ (by positivity) (by simpa [types] using h n)
    _ ≤ _ := by
        grw [few, zero_add, mul_assoc]
        bound

theorem size_ite_le_of_sum_nonneg {p : ι → Plane} {f : ι → Ω → ℤ}
    (knows : ∀ i, L.partitionAt (p i) ≤ .ker (f i)) (nonneg : ∀ s, μ s ≠ 0 → 0 ≤ ∑ i, f i s) :
    L.size F (fun s => if ∑ i, f i s = 0 then μ s else 0) ≤ L.size F μ := by
  classical
  let total {n} (s : Fin n → Ω) (i) := ∑ l, f i (s l)
  refine size_le_of_types F total (fun σ s => funext fun i => Equiv.sum_comp σ⁻¹ (f i ∘ s))
    (size_nonneg ..) fun n w => ?_
  have power (s : Fin n → Ω) : ∏ l, (if ∑ i, f i (s l) = 0 then μ (s l) else 0) =
      if ∑ i, total s i = 0 then ∏ l, μ (s l) else 0 := by
    by_cases zero : ∏ l, μ (s l) = 0
    · simp [Fintype.prod_ite_zero, zero]
    rw [sum_comm, Fintype.prod_ite_zero]
    simp [sum_eq_zero_iff_of_nonneg fun l hl => nonneg (s l) (zero <| prod_eq_zero hl ·)]
  simp only [power, ← size_pow]
  refine size_le_of_isSimulatedBy F (.of_eq fun t near => ?_)
  choose s support same using near
  have kept (q) : total (s q) = total w ∧ ∑ i, total w i = 0 := by
    grind [Function.mem_support.1 (support q)]
  have passes : total t = total w := funext fun i =>
    (sum_congr rfl fun l _ => knows i (same (p i) l)).trans (congrFun (kept _).1 i)
  simp [passes, (kept 0).2]

end Gaussian.Layout
