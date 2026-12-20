module

public import Lib.NumberField.House.SmallResidue
public import New.Zeta.FixedPrime.Main
public import New.Zeta.LocalGain

@[expose] public section

open Function Discrete CatZeroCone NumberField ModP Module Filter DigitProfile
  LatticeBox
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ ι : Type} [Fintype κ]

theorem exists_forall_uniformMod {Λ : Type} [AddCommGroup Λ] (ω : Basis κ ℤ Λ) (M n : ℕ)
    [NeZero M] : ∃ U : SampleSpace → Λ,
      CoordLE ω U (M + n * n) ∧ UniformMod M U ∧ ∀ m ∈ Finset.Ioc 0 n, UniformMod m U := by
  induction n with
  | zero =>
    obtain ⟨E, hE, fresh⟩ := (DependsOnFinite.const ()).exists_uniform_independent (κ → ZMod M)
    exact ⟨_, (coordLE_boxRep ω <| E ·), uniformMod_boxRep ω hE fresh, by simp⟩
  | succ n ih =>
    obtain ⟨U, short, top, low⟩ := ih
    obtain ⟨E, hE, fresh⟩ := top.dependsOnFinite.exists_uniform_independent (κ → ZMod (n + 1))
    let D := boxRep ω ∘ E
    have old {m} (h : UniformMod m U) : UniformMod m (U + D) :=
      ((h.of_independent fresh.symm).add (.comp_left .rfl _)).unconditional
    have new : UniformMod (n + 1) (U + D) := by
      rw [add_comm U]
      exact ((uniformMod_boxRep ω hE fresh).add .rfl).unconditional
    refine ⟨U + D, fun o i => ?_, old top, fun m mem => ?_⟩
    · calc |ω.repr (U o + D o) i| ≤ |ω.repr (U o) i| + |ω.repr (D o) i| := by
            simpa using abs_add_le ..
        _ ≤ (M + n * n : ℕ) + (n + 1 : ℕ) := add_le_add (short o i) (coordLE_boxRep ω (E o) i)
        _ ≤ _ := mod_cast by lia
    · obtain rfl | ne := eq_or_ne m (n + 1)
      · exact new
      · exact old (low m (by grind))

variable [Fintype ι] {v : PadicIntPoint L} {e : Gal(L/ℚ) → ℕ}

theorem exists_coneSum_digitPoint_eq_zero (ω : Basis Gal(L/ℚ) ℤ (𝓞 L)) {M : ℕ} (hM : M ≠ 0) {B : ℝ}
    {b : κ → ι × Gal(L/ℚ) → DigitProfile} (fills : ∀ k, IsPeriodSum v.p (e k.2) ((∑ j, b j) k))
    (hB : (∑ k, house (ω k : L) + 1) ^ 2 * (M * v.p ^ 𝔼 τ, (e τ : ℝ)) ≤ B) :
    letI C := SplittingHoms.conjugates ω ι
    ∃ (V : SampleSpace → ι → 𝓞 L) (o : X), HeightLE o 0 ∧ (∀ x, C (V x) ∈ houseBall B) ∧
      UniformMod M V ∧ (∀ m ∈ Finset.Ioc 0 M.sqrt, UniformMod m V) ∧
      (∀ j, HasFullNorm X (b j) (C ∘ V)) ∧
      coneSum .univ (fun j => X.digitPoint (b j) (C ∘ V)) ∔ o = 0 ∧
      (∀ θ, IsCompactlySupported θ → -profileMass θ ≤ ⟪X.digitPoint θ (C ∘ V), o⟫) ∧
      0 ≤ ⟪info X (coordMod C.basis M ∘ V), o⟫ := by
  have : NeZero M := ⟨hM⟩
  let C := SplittingHoms.conjugates ω ι
  obtain ⟨U, short, hU, uniform⟩ := exists_forall_uniformMod C.basis M M.sqrt
  obtain ⟨I, reads⟩ := hU.dependsOnFinite
  choose lift residue lift_le using exists_toZModPow_smul_eq ω v e
  let Z := pattern I
  obtain ⟨E, joint : Uniform (pair E Z)⟩ :=
    (uniform_pattern I).exists_uniform_pair (∀ k : ι × Gal(L/ℚ), ZMod (v.p ^ e k.2))
  have hE : Uniform E := joint.fst
  let W (o i) := lift fun τ => E o (i, τ)
  let V := U + M • W
  have factors : W.FactorsThrough E := fun _ _ eq => by simp only [W, eq]
  have residues : Uniform fun o (k : ι × Gal(L/ℚ)) => v.toZModPow (e k.2) (k.2 • W o k.1) := by
    simpa only [W, residue]
  have fresh : Independent W Z := joint.independent.mono factors .rfl
  set t := (v.p : ℝ) ^ 𝔼 τ, (e τ : ℝ)
  set s := ∑ k, house (ω k : L)
  have one_le : 1 ≤ t := Real.one_le_rpow (mod_cast v.prime_p.one_le) (by positivity)
  have nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ => house_nonneg _
  have U_le (i o) : house (U o i : L) ≤ s * (M + M) := house_le_of_abs_repr_le fun k =>
    mod_cast short.mono (Nat.add_le_add_left M.sqrt_le M) o (i, k)
  have W_le (i o) : house (W o i : L) ≤ s ^ 2 * t := lift_le _
  have size (i o) : house (V o i : L) ≤ B :=
    calc _ ≤ house (U o i : L) + M * house (W o i : L) := by
          grw [← house_nat_mul, ← house_add_le]
          simp [V]
      _ ≤ s * (M + M) + M * (s ^ 2 * t) := by grw [U_le, W_le]
      _ ≤ (s + 1) ^ 2 * (M * t) := by
          linear_combination (2 * s + 1) * M * one_le + M.cast_nonneg (α := ℝ)
      _ ≤ B := hB
  have given {m} (h : UniformMod m U) : UniformMod m V := by
    have U_given : UniformMod m U W := h.of_independent (fresh.mono .rfl reads).symm
    exact (U_given.add (.comp_left .rfl (M • ·))).unconditional
  set a := ∑ j, b j
  let ζ (V) := X.digitPoint a (C ∘ V)
  have hW : HasFullNorm X a (C ∘ W) :=
    (hasFullNorm_and_reduce_eq_of_isPeriodSum X v fills (fresh.left.comp C) residues).1
  have full : ζ W = info X E :=
    hW.digitPoint_eq_info_of_isPeriodSum fills hE (factors.comp_left _)
  have absorbs : ζ V ∔ info X Z = ζ W ∔ info X Z :=
    SplittingHoms.digitPoint_add_smul_coneAdd_info hW fresh reads hM fun k => (fills k).le_one
  have long : ‖ζ V‖ = ‖ζ W‖ := by rw [← dist_coneAdd_self, absorbs, dist_coneAdd_self]
  have isLocal : DependsOnFinite V := (given hU).dependsOnFinite
  have hV : HasFullNorm X a (C ∘ V) := hW.of_norm_eq (isLocal.comp _) long
  let o := oppositeInfo X (pair E Z)
  have sum : ζ V ∔ info X Z = info X (pair E Z) := by
    rw [absorbs, full, info_pair joint.independent]
  have known : V.FactorsThrough (pair E Z) := fun _ _ eq => by
    simp [V, reads (congrArg Prod.snd eq), factors (congrArg Prod.fst eq)]
  have left : Splits (info X (pair E Z)) o (ζ V) :=
    joint.splits_oppositeInfo (dependsOnVar_digitPoint_comp.mono known)
  have right : Splits (info X (pair E Z)) o (info X Z) :=
    joint.splits_oppositeInfo (dependsOnVar_info.pair_right E)
  have opposite : IsOpposite (ζ V) (info X Z ∔ o) :=
    left.isOpposite_coneAdd joint.isOpposite_oppositeInfo right sum
  refine ⟨V, info X Z ∔ o, ?_, fun x k => ?_, given hU, fun m hm => given (uniform m hm),
    fun j => ?_, ?_, fun θ compact => ?_, ?_⟩
  ·
    simpa using (heightLE_info_zero Z).coneAdd (heightLE_oppositeInfo_zero _)
  ·
    exact ⟨(house_map_le k.2 _).trans (size k.1 x), trivial⟩
  ·
    exact hV.of_le (Finset.single_le_sum (by simp) (Finset.mem_univ j))
  ·
    rw [← hV.digitPoint_sum]
    exact opposite
  · exact neg_profileMass_le_inner_info_coneAdd compact isLocal joint.snd
  ·
    have class_known : (coordMod C.basis M ∘ V).FactorsThrough Z :=
      fun _ _ eq => by simp only [V, comp, Pi.add_apply, Pi.smul_apply, coordMod_add_smul, reads eq]
    exact (dependsOnVar_info.mono class_known).inner_info_coneAdd_nonneg joint.snd.dependsOnFinite

end FiltrationCone
