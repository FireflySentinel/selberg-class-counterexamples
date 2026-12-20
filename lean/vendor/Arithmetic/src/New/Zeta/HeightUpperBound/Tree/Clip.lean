module

public import New.Zeta.HeightUpperBound.Parameters

@[expose] public section

open Function Discrete CatZeroCone NumberField ModP FiltrationCone LatticeBox
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ Δ α : Type} [Fintype κ]
  [DecidableEq κ] [Fintype Δ] [Nonempty Δ] {q : ℕ} [NeZero q] {y : CenteredFamily X (κ → ZMod q)}
  {q' : ℕ} [NeZero q'] {u : CenteredFamily X Δ} {δ e e' B : ℝ}

variable (y q') in

abbrev withDifferenceInfo : CenteredFamily X ((κ → ZMod q') × (κ → ZMod q)) :=
  y.comap _ isBalanced_snd ∔ infoComp X (leastResidue ∘ Prod.snd - leastResidue ∘ Prod.fst)

variable (y q') in

abbrev clipped : CenteredFamily X (κ → ZMod q') := (withDifferenceInfo y q').map _ isBalanced_fst

omit [DecidableEq κ] in

theorem heightLE_clipped (h : ∀ ⦃E⦄, Uniform E → HeightLE (y E) B) ⦃E⦄
    (hE : Uniform E) : HeightLE (clipped y q' E) B := by
  obtain ⟨S, joint⟩ := hE.exists_uniform_pair (κ → ZMod q)
  have hP : Uniform (pair E S) := joint.swap
  have sum : HeightLE (withDifferenceInfo y q' (pair E S)) B := by
    simpa [hP, infoComp_apply] using! (h hP.snd).coneAdd (heightLE_info_zero _)
  exact (withDifferenceInfo y q').map_apply _ isBalanced_fst hP ▸ sum.condProj E

theorem _root_.ModP.CenteredFamily.LeAlong.clipped_le_coneAdd {f : Δ → κ → ZMod q}
    {f' : Δ → κ → ZMod q'} {t t' : Δ → κ → ℤ} (h : LeAlong f y u δ)
    (adds : HasSmallCarry e leastResidue f t) (adds' : HasSmallCarry e' leastResidue f' t')
    {d : Δ → α} (known : (t - t').FactorsThrough d) :
    LeAlong f' (clipped y q') (u ∔ infoComp X d) (δ + 2 * (e + e')) := by
  let F d := (f' d, f d)
  have moves_y : LeAlong F (y.comap _ isBalanced_snd) u δ :=
    h.comap_left (.snd (κ → ZMod q') _) _ rfl
  have carries : HasSmallCarry (e + e') (leastResidue ∘ Prod.snd - leastResidue ∘ Prod.fst)
      F (t - t') := by
    simpa [comp_def, add_comm] using!
      (adds'.prod adds).comp (AddMonoidHom.snd (κ → ℤ) (κ → ℤ) - AddMonoidHom.fst _ _)
  have moves : LeAlong F (withDifferenceInfo y q') (u ∔ infoComp X d) (δ + 2 * (e + e')) :=
    moves_y.coneAdd (carries.leAlong_infoComp_of_factorsThrough known)
  exact moves.map_left (.fst _ _) isBalanced_fst

theorem clipped_le_one (f : Δ → κ → ZMod q') : LeAlong f (clipped y q') 1 (2 * carryBound κ) := by
  simpa using! (CenteredFamily.LeAlong.zero (y := 0)).clipped_le_coneAdd
    (.of_map_add (t := 0) (by simp)) (hasSmallCarry_leastResidue f) (injective_id.factorsThrough _)

variable {S : HeightBoundParameters L}

variable (S) in

abbrev HeightBoundParameters.missed (a : κ → DigitProfile) (x : CenteredFamily X (κ → ZMod q))
    (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L := .refl ..) : ℝ :=
  missedMass S.roof a (g ∘ S.cubePoint κ 8) (g ∘ intCoordinates L κ ∘ leastResidue) x

theorem missed_clipped_le {b : κ → DigitProfile} (hb : ∀ k, (b k).IsSupportedIn S.roofBox) (g) :
    S.missed b (clipped y q') g ≤ S.missed b y g := by
  let ψ := g ∘ S.cubePoint κ 8
  let T := g ∘ intCoordinates L κ
  let t := T ∘ leastResidue (q := q)
  let t' := T ∘ leastResidue (q := q')
  have chart := (S.hasIsometricDigits_cubePoint κ 8 X).linearEquiv_comp g
  have known : (t' ∘ Prod.fst - t ∘ Prod.snd).FactorsThrough
      (leastResidue ∘ Prod.snd - leastResidue ∘ Prod.fst) :=
    fun _ _ same => by simpa [t, t', T] using congrArg (-T ·) same
  have absorbs := absorbsDigits_infoComp (X := X) (ϱ := 1) (by simpa using S.roof_le_one) known
  rw [one_smul] at absorbs
  have inside := S.isSupportedIn_roof
  calc S.missed b (clipped y q') g
    _ ≤ missedMass S.roof b ψ (t' ∘ Prod.fst) (withDifferenceInfo y q') := missedMass_map_le ..
    _ ≤ missedMass S.roof b ψ (t ∘ Prod.snd) (y.comap _ isBalanced_snd) :=
        chart.missedMass_le_of_absorbsDigits hb inside le_rfl le_rfl (chart.absorbsDigits inside)
          absorbs
    _ = S.missed b y g := missedMass_comap ..

end HeightUpperBound
