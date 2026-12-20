module

public import Lib.Entropy.Uniform
public import Lib.Probability.LatticeBox

@[expose] public section

open Function Discrete LatticeBox

noncomputable section

namespace HeightUpperBound

variable {Γ Γ' Δ G G' κ : Type} [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup G]
  [AddCommGroup G'] {e e' : ℝ} {φ : Γ → G} {ψ : Δ → Γ} {t : Δ → G}

theorem _root_.Real.sqrt_add_le (x y : ℝ) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity), add_sq', Real.sq_sqrt', Real.sq_sqrt']
  grw [← le_max_left x, ← le_max_left y]
  exact le_add_of_nonneg_right (by positivity)

variable (φ ψ t) in

def carry (p : Γ × Δ) : G := φ p.1 + t p.2 - φ (p.1 + ψ p.2)

def HasSmallCarry (e : ℝ) (φ : Γ → G) (ψ : Δ → Γ) (t : Δ → G) : Prop :=
  ∀ ⦃P⦄, Uniform P → √(entropy (carry φ ψ t ∘ P)) ≤ e

namespace HasSmallCarry

theorem of_map_add (h : ∀ x d, φ (x + ψ d) = φ x + t d) : HasSmallCarry 0 φ ψ t := fun _ _ => by
  simp [comp_def, carry, h, entropy_const]

theorem comp (h : HasSmallCarry e φ ψ t) {F : Type} [FunLike F G G'] [AddMonoidHomClass F G G']
    (T : F) : HasSmallCarry e (T ∘ φ) ψ (T ∘ t) := fun P hP => by
  grw [← h hP, ← entropy_le_of_factorsThrough (hP.dependsOnFinite.comp _)]
  exact fun _ _ eq => by simpa [carry] using congrArg T eq

theorem prod {φ' : Γ' → G'} {ψ' : Δ → Γ'} {t' : Δ → G'} (h : HasSmallCarry e φ ψ t)
    (h' : HasSmallCarry e' φ' ψ' t') :
    HasSmallCarry (e + e') (Prod.map φ φ') (pair ψ ψ') (pair t t') := fun P hP => by
  have fst : Uniform (Prod.map Prod.fst id ∘ P) := hP.comp (isBalanced_fst.prodMap isBalanced_id)
  have snd : Uniform (Prod.map Prod.snd id ∘ P) := hP.comp (isBalanced_snd.prodMap isBalanced_id)
  grw [← h fst, ← h' snd, ← Real.sqrt_add_le,
    ← entropy_pair_le (fst.dependsOnFinite.comp _) (snd.dependsOnFinite.comp _)]
  rfl

end HasSmallCarry

variable {q m : ℕ} {τ : Δ → κ → ℤ}

variable [Fintype κ]

abbrev leastResidue : (κ → ZMod q) → κ → ℤ := boxRep (Pi.basisFun ℤ κ)

abbrev cubeMod (q : ℕ) : (κ → ℤ) →+ κ → ZMod q := coordMod (Pi.basisFun ℤ κ) q

theorem abs_leastResidue_le [NeZero q] (x : κ → ZMod q) (k : κ) : |(leastResidue x k : ℝ)| ≤ q :=
  mod_cast coordLE_boxRep (Pi.basisFun ℤ κ) x k

theorem uniformMod_leastResidue (dvd : m ∣ q) ⦃E : SampleSpace → κ → ZMod q⦄
    (hE : Uniform E) : UniformMod m (leastResidue ∘ E) :=
  (uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit).mono dvd

variable (κ) in

noncomputable abbrev carryBound : ℝ := 2 * √(Fintype.card κ)

theorem carryBound_le_carryBound_sum : carryBound κ ≤ carryBound (κ ⊕ κ) := by
  grw [carryBound, carryBound, Fintype.card_sum, ← Nat.le_add_right]

theorem hasSmallCarry_leastResidue_of_abs_le [NeZero q] {K : ℝ} (hK : 1 ≤ K)
    (small : ∀ d k, K ^ 4 * |(τ d k : ℝ)| ≤ q) :
    HasSmallCarry (carryBound κ / K) leastResidue (cubeMod q ∘ τ) τ := fun P hE => by
  obtain ⟨E, D, rfl⟩ : ∃ E D, P = pair E D := ⟨_, _, rfl⟩
  let ω := Pi.basisFun ℤ κ
  let B := ⌊q / K ^ 4⌋₊
  have pos : 0 < K ^ 4 := by positivity
  have budget : K ^ 4 * B ≤ q := (le_div_iff₀' pos).1 (Nat.floor_le (by positivity))
  have short : CoordLE ω (τ ∘ D) B := fun o k => by
    simpa [ω, B, Int.natCast_floor_eq_floor (div_nonneg q.cast_nonneg pos.le), Int.le_floor,
      le_div_iff₀' pos] using small (D o) k
  have fills : FillsBox ω q B (boxRep ω ∘ E + τ ∘ D) :=
    (fillsBox_boxRep ω hE.fst).add (hE.independent.comp _ τ) short
  simpa [comp_def, carry] using! fills.sqrt_entropy_sub_boxRep_le hK budget

theorem hasSmallCarry_leastResidue [NeZero q] (ψ : Δ → κ → ZMod q) :
    HasSmallCarry (carryBound κ) leastResidue ψ (leastResidue ∘ ψ) := by
  simpa [comp_def, coordMod_boxRep _ _ _] using hasSmallCarry_leastResidue_of_abs_le (q := q)
    (τ := leastResidue ∘ ψ) le_rfl fun d => by simpa using abs_leastResidue_le (ψ d)

theorem exists_factorsThrough_cubeMod [Finite Δ] (τ : Δ → κ → ℤ) :
    ∃ B : ℕ, τ.FactorsThrough (cubeMod (2 ^ B) ∘ τ) := by
  obtain ⟨B, le⟩ :=
    exists_coordLE (Pi.basisFun ℤ κ) (Set.finite_range fun p : Δ × Δ => τ p.1 - τ p.2)
  refine ⟨B, fun d d' eq => funext fun k => sub_eq_zero.1 ?_⟩
  have dvd : ↑(2 ^ B : ℕ) ∣ τ d k - τ d' k :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun eq k).symm
  exact Int.eq_zero_of_abs_lt_dvd dvd ((le (d, d') k).trans_lt (mod_cast B.lt_two_pow_self))

end HeightUpperBound
