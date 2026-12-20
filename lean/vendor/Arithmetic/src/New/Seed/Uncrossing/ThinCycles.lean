module

public import Lib.GeometryOfNumbers.Transference
public import New.Seed.Tensor.Duality
public import New.Seed.Uncrossing.Network

@[expose] public section

open Finset Filter Real Tensor TensorClass NumberField
open Fintype (card)

namespace PlaneNet

variable {K : Type} [Field K] [NumberField K]

abbrev diagonals : Multiset (Sym2 (Fin 4)) := {s(0, 2)} + {s(1, 3)}

abbrev sides : Fin 2 → Multiset (Sym2 (Fin 4)) := ![{s(0, 1)} + {s(2, 3)}, {s(0, 3)} + {s(1, 2)}]

def thinCycles (n : ℕ) : Set (Multiset (Sym2 (Fin 4))) :=
  (∑ p, · p • sides p) '' {k : Fin 2 → ℕ | ∑ p, k p ≤ n}

variable (h : ¬HasNonTreeFunctional K)
include h

theorem diagonals_isAsympRestriction_sides {ε : ℝ} (hε : 0 < ε) : (wires (𝓞 K) diagonals, 1 + ε) ≼
    AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ))) := by
  set U := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have given (p) : (wires (𝓞 K) (sides p), 1) ∈ U := AddSubmonoid.subset_closure ⟨p, rfl⟩
  have wire_le (p) : wire (𝓞 K) 0 p ≤ wires (𝓞 K) (sides 0) + wires (𝓞 K) (sides 1) :=
    calc _ ≤ push id (ghz Bool) := by grw [wire, push_ghz_le, push_id]
      _ ≤ wires (𝓞 K) (∑ i, {s(i, i + 1)}) := push_ghz_le_wires id
      _ = _ := (congrArg _ (by decide)).trans (map_add ..)
  have finite (a : TensorClass (𝓞 K) (Fin 4)) : ∃ x, (a, x) ≼ U :=
    exists_rel_of_wire_le 0 (fun p => ⟨_, add_mem (given 0) (given 1), wire_le p⟩) a
  have diagonals_le (F : Functional (𝓞 K) (Fin 4)) (obeys : U ≤ F.logBounds) :
      F (wires (𝓞 K) diagonals) ≤ exp 1 := by
    have pair (u v u' v') :
        F (wires (𝓞 K) ({s(u, v)} + {s(u', v')})) = exp ((F.dist u v + F.dist u' v') * log 2) := by
      simp [add_mul, exp_add, -Multiset.singleton_add]
    have sides_le (p) : F (wires (𝓞 K) (sides p)) ≤ exp 1 := by
      simpa only [Functional.mem_logBounds] using obeys (given p)
    have tree : F.dist 0 2 + F.dist 1 3 ≤ max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) :=
      le_of_not_gt fun lt => h ⟨F, lt⟩
    calc F (wires (𝓞 K) diagonals)
      _ ≤ max (F (wires (𝓞 K) ({s(0, 1)} + {s(2, 3)})))
          (F (wires (𝓞 K) ({s(0, 3)} + {s(1, 2)}))) := by
        simp only [pair]
        grw [tree, max_mul_of_nonneg _ _ (by positivity), exp_monotone.map_max]
      _ ≤ exp 1 := max_le (sides_le 0) (sides_le 1)
  exact rel_of_forall_lt finite fun F obeys => (diagonals_le F obeys).trans_lt (by simpa)

omit h in

theorem IsNetwork.exists_orthogonal_of_imagesInHull {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] {m : Multiset (Sym2 V)} {U : (V → A) → ℤ} (network : IsNetwork m U)
    {δ e t : ℝ} {B : Set (TensorClass (𝓞 K) V × ℝ)} (hull : ImagesInHull δ e (wires (𝓞 K) m, t) B)
    {c : ℕ} {M : Set (Multiset (Sym2 V))}
    (cheap : ∀ q ∈ B, q.2 ≤ t + e + δ * c → ∃ m' ∈ M, q.1 = wires (𝓞 K) m') :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι ≤ exp e ∧
      (∀ i, ∃ m' ∈ M, IsNetwork m' (Y i)) ∧
        ∀ y : (V → A) → ℤ, mass y ≤ 2 ^ c → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  have U_mem : (↑) ∘ U ∈ (wires (𝓞 K) m).images (knowing Function.eval) :=
    mem_images_wires_iff.2 ⟨U, network, rfl⟩
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := hull id _ _ (by simpa using U_mem)
  let ι := {j // (q j).2 ≤ t + e + δ * c}
  have span (φ) (light : mass φ ≤ exp c) (kills : ∀ j : ι, φ ⬝ᵥ R j = 0) :
      φ ⬝ᵥ (↑) ∘ U = 0 :=
    forall_abv_lt_exp_iff.1 (bound φ c light) fun j small => kills ⟨j, small⟩
  choose m' m'_mem wires_eq using fun j : ι => cheap (q j) (mem j) j.2
  have counts (j : ι) : ∃ Y, IsNetwork (m' j) Y ∧ (↑) ∘ Y = R j :=
    mem_images_wires_iff.1 (by simpa only [push_id, wires_eq] using image j)
  choose Y networks value_eq using counts
  refine ⟨ι, inferInstance, Y, by grw [Fintype.card_subtype_le, few],
    fun j => ⟨m' j, m'_mem j, networks j⟩, fun y short orthogonal => ?_⟩
  let φ : _ → 𝓞 K := (↑) ∘ y
  have vanishes_iff (T : _ → ℤ) : φ ⬝ᵥ (↑) ∘ T = 0 ↔ y ⬝ᵥ T = 0 := by
    simp [← Int.cast_eq_zero (α := 𝓞 K), φ, dotProduct]
  have entry (x) : ‖φ x‖ ≤ ‖y x‖ := by simp [φ, Int.norm_eq_abs]
  have light := calc mass φ
    _ ≤ mass y := sum_le_sum fun x _ => entry x
    _ ≤ 2 ^ c := short
    _ ≤ exp c := by grw [← exp_one_pow, ← add_one_le_exp, one_add_one_eq_two]
  have kills (j : ι) : φ ⬝ᵥ R j = 0 := by rw [← value_eq, vanishes_iff, orthogonal]
  exact (vanishes_iff U).1 (span φ light kills)

open scoped Pointwise in

theorem eventually_exists_thinCycles (C : ℕ) : ∀ᶠ r in atTop, ∀ n ≤ C * r,
    ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ}, IsNetwork (n • diagonals) U →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
          ∀ y : (Fin 4 → A) → ℤ, mass y ≤ 2 ^ (C * r) → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  obtain ⟨ε, ε_pos, small⟩ : ∃ ε > 0, C * ε < (1 / 4 : ℝ) := exists_pos_mul_lt (by norm_num) _
  obtain ⟨D, hull⟩ := (diagonals_isAsympRestriction_sides h ε_pos).exists_forall_imagesInHull ε_pos
  filter_upwards [(eventually_gt_atTop (4 * D)).natCast_atTop] with r large n hn A _ U network
  have quarter : ε * (C * r : ℕ) ≤ r / 4 := by
    grw [Nat.cast_mul, ← mul_assoc, mul_comm ε, small, mul_comm, mul_one_div]
  have share : ε * n ≤ r / 4 := by grw [hn, quarter]
  set S := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have power : ImagesInHull ε (ε * n + D) (wires (𝓞 K) (n • diagonals), n + ε * n) (n • S) := by
    simpa [mul_add, mul_comm] using hull n _ (Set.nsmul_mem_nsmul rfl)
  have thin (q) (mem : q ∈ n • (S : Set (TensorClass (𝓞 K) _ × ℝ)))
      (cheap : q.2 ≤ n + ε * n + (ε * n + D) + ε * (C * r : ℕ)) :
      ∃ m ∈ thinCycles (n + r), q.1 = wires (𝓞 K) m := by
    obtain ⟨k, factors⟩ : ∃ k : Fin 2 → ℕ, q = ∑ p, k p • (wires (𝓞 K) (sides p), 1) :=
      AddSubmonoid.mem_closure_range_iff_of_fintype.1 (AddSubmonoid.nsmul_subset le_rfl mem)
    have number := calc ((∑ p, k p : ℕ) : ℝ)
      _ = q.2 := by simp [factors]
      _ ≤ n + r := by linarith only [cheap, quarter, share, large]
    refine ⟨∑ p, k p • sides p, ⟨k, mod_cast number, rfl⟩, ?_⟩
    simp [factors, -Multiset.singleton_add]
  obtain ⟨ι, _, Y, few, networks, span⟩ := network.exists_orthogonal_of_imagesInHull power thin
  refine ⟨ι, inferInstance, Y, ?_, networks, span⟩
  exact_mod_cast calc (card ι : ℝ)
    _ ≤ exp (ε * n + D) := few
    _ < exp (r * log 2) := exp_lt_exp.2 (by nlinarith [log_two_gt_d9, r.cast_nonneg (α := ℝ)])
    _ = 2 ^ r := by rw [exp_nat_mul, exp_log two_pos]

def HasThinApproximation (n r k b : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ},
    IsNetwork (n • diagonals) U → card (Fin 4 → A) ≤ 2 ^ k → ∀ μ : ℤ,
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (Fin 4 → A) → ℤ) (μ' : ι → ℤ)
        (X Z : (Fin 4 → A) → ℤ),
        card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
        (∀ x, |X x| ≤ 2 ^ (3 * k + 1)) ∧
        μ • U = X + ∑ i, μ' i • Y i + 2 ^ b • Z

theorem eventually_hasThinApproximation (C : ℕ) : ∀ᶠ r in atTop, ∀ n k b : ℕ,
    n + r ≤ k → k + b ≤ C * r → HasThinApproximation n r k b := by
  filter_upwards [eventually_exists_thinCycles h C]
    with r cycles n k b hk bits A _ U network inputs μ
  let I := Fin 4 → A
  obtain ⟨ι, _, Y, few, thin, orthogonal⟩ := cycles n (by omega) network
  have relations (y : I → ℤ) (hy : ∀ x, |y x| ≤ (2 ^ b : ℕ)) (zero : ∀ i, y ⬝ᵥ Y i = 0) :
      y ⬝ᵥ μ • U = 0 := by
    have short := calc mass y
      _ = (∑ x, |y x| : ℤ) := by simp [mass, Int.norm_eq_abs]
      _ ≤ (card I * 2 ^ b : ℕ) := by grw [hy]; simp
      _ ≤ (2 ^ (C * r) : ℕ) := by grw [inputs, ← pow_add, bits]
    rw [dotProduct_smul, orthogonal y (mod_cast short) zero, smul_zero]
  obtain ⟨μ', Z, small⟩ := exists_abs_sub_le_of_orthogonal b.two_pow_pos relations
  have value (i x) : |Y i x| ≤ 2 ^ (2 * k) := by
    obtain ⟨_, ⟨κ, le, rfl⟩, network⟩ := thin i
    exact (network.abs_le x).trans (pow_le_pow_right₀ one_le_two (by simp at le ⊢; omega))
  let X (x) := μ * U x - (∑ i, μ' i * Y i x + Z x * (2 ^ b : ℕ))
  have error (x) := calc |X x|
    _ ≤ card I ^ 3 + ∑ i, |Y i x| := small x
    _ ≤ (2 ^ k) ^ 3 + 2 ^ k * 2 ^ (2 * k) := by
      grw [value, sum_const, card_univ, nsmul_eq_mul, inputs, few, show r ≤ k by omega]
      simp
    _ = 2 ^ (3 * k + 1) := by ring
  exact ⟨ι, inferInstance, Y, μ', X, Z, few, thin, error, funext fun x => by simp [X]; ring⟩

end PlaneNet
