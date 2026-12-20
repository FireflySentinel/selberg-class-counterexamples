module

public import New.Lift.DigitPoint.Frobenius
public import New.Lift.DigitPoint.SmallIntegers

@[expose] public section

open NumberField Function Discrete ModP DigitProfile Filter Module LatticeBox
open scoped NNReal Topology

noncomputable section

namespace FiltrationCone

variable {R δ : Type} [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q M r : ℕ}
  {S X Y : SampleSpace → R}

theorem _root_.LatticeBox.FillsBox.dist_info_le {F} [Field F] [NumberField F] {A : FiltrationCone F}
    [NeZero M] (fills : FillsBox ω M r S) {k : ℝ} (one_le : 1 ≤ k) (le : k ^ 4 * r ≤ M) :
    dist (info A S) (info A (coordMod ω M ∘ S)) ≤ 2 * √(Fintype.card δ) / k := by
  set U := coordMod ω M ∘ S
  let excess (x : R) := x - boxRep ω (coordMod ω M x)
  let Q := excess ∘ S
  have parts : Function.Injective fun x => (excess x, coordMod ω M x) := fun _ _ eq => by
    simpa [excess] using congr(($eq).1 + boxRep ω ($eq).2)
  calc _ = dist (info A (pair Q U)) (info A U) := by
        rw [← info_comp_of_injective parts]
        rfl
    _ ≤ √(entropy Q) :=
      dist_info_pair_le (fills.dependsOnFinite.comp _) fills.uniform.dependsOnFinite
    _ ≤ _ := fills.sqrt_entropy_sub_boxRep_le one_le le

variable (ω q) in

inductive IsBoxPair : (SampleSpace → R) → (SampleSpace → R) → Prop
  | mk [NeZero q] {U K V} (joint : Uniform (pair U K)) (fresh : Independent (pair U K) V)
    (short : CoordLE ω V (q ^ 5)) :
    IsBoxPair (V + boxRep ω (q := q ^ 6) ∘ U) (boxRep ω (q := q ^ 4) ∘ K)

theorem exists_isBoxPair [NeZero q] {V} (hV : DependsOnFinite V) (short : CoordLE ω V (q ^ 5)) :
    ∃ T Y, IsBoxPair ω q (V + T) Y ∧ Independent (pair T Y) V := by
  obtain ⟨E, joint, fresh⟩ :=
    hV.exists_uniform_independent ((δ → ZMod (q ^ 6)) × (δ → ZMod (q ^ 4)))
  refine ⟨boxRep ω ∘ Prod.fst ∘ E, boxRep ω ∘ Prod.snd ∘ E, .mk joint fresh short, ?_⟩
  exact fresh.comp_left (Prod.map (boxRep ω) (boxRep ω))

namespace IsBoxPair

variable (box : IsBoxPair ω q X Y)
include box

theorem left : FillsBox ω (q ^ 6) (q ^ 5) X := by
  obtain ⟨joint, fresh, short⟩ := box
  simpa [add_comm] using (fillsBox_boxRep ω joint.fst).add (fresh.comp_left (boxRep ω ·.1)) short

theorem right : FillsBox ω (q ^ 4) 0 Y := by
  obtain ⟨joint, -, -⟩ := box
  exact fillsBox_boxRep ω joint.snd

theorem independent : Independent X Y := by
  obtain ⟨joint, fresh, -⟩ := box
  exact (joint.swap.independent_pair (fresh.comp_left Prod.swap)).symm.comp
    (fun x => x.1 + boxRep ω x.2) _

theorem uniformMod_left : UniformMod (q ^ 6) X Y := box.left.of_independent box.independent

theorem uniformMod_right : UniformMod (q ^ 4) Y X := box.right.of_independent box.independent.symm

theorem uniformMod_add_smul (s : R) : UniformMod (q ^ 6) (X + s • Y) Y :=
  box.uniformMod_left.add (.comp_left .rfl (s * ·))

theorem coordLE_natCast_smul {v : ℕ} (le : v ≤ q) : CoordLE ω ((v : R) • Y) (q ^ 5) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact (box.right.coordLE.nsmul v).mono (by grw [le, add_zero, pow_succ' q 4])

theorem fillsBox_add_smul {s : R} (short : CoordLE ω (s • Y) (q ^ 5)) :
    FillsBox ω (q ^ 6) (2 * q ^ 5) (X + s • Y) :=
  two_mul (q ^ 5) ▸ box.left.add (box.independent.comp id (s * ·)) short

theorem fillsBox_add_pow_smul [NeZero q] :
    FillsBox ω (q ^ 7) (2 * q ^ 6) (X + (q ^ 3 : R) • Y) := by
  refine ⟨⟨(box.uniformMod_add_smul _).dependsOnFinite, fun π onto kills => ?_⟩, fun o i => ?_⟩
  ·
    let f := π.comp (.coprod (.id R) (.mulLeft (q ^ 3 : R)))
    have covers : Function.Surjective f := onto.comp fun x => ⟨(x, 0), by simp⟩
    have left (x : R) : (q ^ 6 • x, -(q ^ 3 * x)) ∈ f.ker := by simp [f, ← mul_assoc, ← pow_add]
    have right (y) : (0, q ^ 4 • y) ∈ f.ker := by simpa [f, ← mul_assoc, ← pow_add] using kills y
    have flat : Uniform (f ∘ pair X Y) :=
      box.uniformMod_left.uniform_comp_pair box.uniformMod_right covers (⟨_, left ·⟩) right
    exact ⟨flat, flat.dependsOnFinite.independent_unit⟩
  have inside : ω.repr (q ^ 3 * Y o) i ∈ Set.Ico (0 : ℤ) (q ^ 3 * q ^ 4) := by
    rw [← Nat.cast_pow (α := R), ← nsmul_eq_mul, map_nsmul]
    simpa [NeZero.pos q] using box.right.near o i
  have short : |ω.repr (X o) i| ≤ 2 * q ^ 6 := by
    grw [box.left.coordLE o i, Nat.pow_le_pow_right (NeZero.pos q) (Nat.le_succ 5)]
    exact le_of_eq (by push_cast; ring)
  have near : ω.repr (X o) i + ω.repr (q ^ 3 * Y o) i ∈
      Set.Ico (-(2 * q ^ 6) : ℤ) (q ^ 7 + 2 * q ^ 6) := by grind
  simpa using near

end IsBoxPair

variable {F : Type} [Field F] [NumberField F] [Algebra R (𝓞 F)]

local notation "ι" => algebraMap R (Unit → 𝓞 F)

theorem eventually_hasFullNorm_taylorCoordsAt (A : FiltrationCone F) {p : ℕ} (one_lt : 1 < p)
    {a c : Unit → DigitProfile} (compact : IsCompactlySupported (Sum.elim a c)) (N : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ {X Y}, IsBoxPair ω (p ^ i) X Y → ∀ u : 𝓞 F,
      A.HasFullNorm (Sum.elim a c) (taylorCoordsAt u ∘ concat (ι ∘ X) (ι ∘ Y))
        ((i : ℝ≥0)⁻¹ ^ N) := by
  have boxes {b} hb := A.eventually_hasFullNorm_boxRep ω (a := b) hb one_lt (2 * N + 1)
  filter_upwards [boxes (b := a) (compact.comp .inl), boxes (b := c) (compact.comp .inr),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * profileNorm a + 2 * profileNorm c)]
    with i left right large
  rintro _ _ @⟨_, U, K, V, joint, fresh, -⟩ u
  set T := boxRep ω ∘ U
  set Y := boxRep ω ∘ K
  let V' := ι ∘ V + u • ι ∘ Y
  have split : taylorCoordsAt u ∘ concat (ι ∘ (V + T)) (ι ∘ Y) = concat (ι ∘ T + V') (ι ∘ Y) := by
    simp [V', funext_iff, add_assoc, add_left_comm]
  have apart : Independent (ι ∘ T) (pair V' (ι ∘ Y)) := by
    refine (joint.independent_pair fresh).mono ?_ ?_ <;> simp +contextual [FactorsThrough, T, V', Y]
  rw [split]
  refine (left joint.fst (Nat.le_self_pow (by simp) _)).sumElim
    (right joint.snd (Nat.le_self_pow (by simp) _)) apart ?_
  calc _ = (2 * profileNorm a + 2 * profileNorm c) / i * ((i : ℝ≥0)⁻¹ ^ N : ℝ≥0) ^ 2 := by
        push_cast
        ring
    _ ≤ _ := by grw [div_le_one_of_le₀ large i.cast_nonneg, one_mul]

end FiltrationCone
