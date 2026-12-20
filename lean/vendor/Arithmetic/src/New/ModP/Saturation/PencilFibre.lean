module

public import New.ModP.Saturation.Least

@[expose] public section

open Function Set Discrete CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {Γ : Type}
  [Fintype Γ] [AddCommGroup Γ] {f f' : CenteredFamily G.M.Filtration Γ}

local notation "ℙ" => primeFieldPoint p

local notation "t" => artinSchreierRoot p
local notation "τ" => shearHom (AddMonoidHom.id Γ)

local notation "c" => leastSaturating f
local notation "b" => (p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)

local notation "n" => translates (multiples p (-AddMonoidHom.id Γ)) c b c

variable (f) in

abbrev pencilFibre : CenteredFamily G.M.Filtration (Γ × Γ) := (hnFiltration ℙ n).fibre t

local notation "η" => pencilFibre

variable [f.IsSelfAbsorbing]

theorem leAlong_zsmul_restrict {m : ℤ} (dvd : (m : ZMod p) = 0) :
    LeAlong (m • ·) f (f.restrict (nsmulAddMonoidHom p)) := by
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 dvd
  exact (leAlong_joinAlong_left.zsmul k).congr (by simp [mul_comm, mul_smul])

theorem pencilFibre_mono [f'.IsSelfAbsorbing] (le : f ≤ f') : η f ≤ η f' := by
  have carry : f.restrict (nsmulAddMonoidHom p) ≤ f'.restrict (nsmulAddMonoidHom p) :=
    restrict_leAlong_iff.2 (.of_le_left le leAlong_joinAlong_left)
  have fibres : LeAlong _ (η f) (η f') := fibre_hnFiltration_translates_leAlong (χ := 0)
    le.leastSaturating (carry.smul p) le.leastSaturating (by simp)
  exact fibres.congr (by simp)

theorem pencilFibre_smul :
    η ((p : ℝ≥0) • f) = (p : ℝ≥0) • (hnFiltration ℙ n).fibre (t + 1 : 𝔽̄_[p]) := by
  have scaled : leastSaturating ((p : ℝ≥0) • f) = (p : ℝ≥0) • c := by
    simpa using leastSaturating_pow_smul (f := f) 1
  have frobenius : (RationalMap.pow 𝔽̄_[p] (p ^ 1)).HasFibres ℙ ℙ id fun _ => p ^ 1 :=
    RationalMap.hasFibres_pow_char (map_pow_primeFieldPoint 1)
  calc η ((p : ℝ≥0) • f)
    _ = (hnFiltration ℙ ((p : ℝ≥0) • n ·)).fibre t := by
      unfold pencilFibre
      congr! with s
      cases s <;> simp [translates, prod, smul_coneAdd, scaled, smul_joinAlong, ← comap_smul]
    _ = (p : ℝ≥0) • (hnFiltration ℙ n).fibre (t ^ p : 𝔽̄_[p]) := by
      simpa [RationalMap.pow_apply] using! fibre_hnFiltration_pullback n (.some t) frobenius
    _ = _ := by rw [artinSchreierRoot_pow]

theorem pencilFibre_smul_leAlong : LeAlong τ (η ((p : ℝ≥0) • f)) ((p : ℝ≥0) • η f) := by
  let e : OnePoint (ZMod p) ≃ OnePoint (ZMod p) := (Equiv.addRight 1).optionCongr
  have nodes : ∀ s, (ℙ s).map (1 * · + 1) = ℙ (e s) :=
    OnePoint.rec rfl fun s => congrArg OnePoint.some (by simp [-ZMod.castHom_apply])
  have moved : η ((p : ℝ≥0) • f) = (p : ℝ≥0) • (hnFiltration ℙ (n <| e ·)).fibre t := by
    rw [pencilFibre_smul, fibre_hnFiltration_comp_equiv _ _ one_ne_zero 1 e nodes, one_mul]
  let κ := multiples p (-.id Γ)
  have carry (s : ZMod p) : c ⊗[κ (s + 1)] b = c ⊗[⇑(κ s - .id Γ)] b := by
    let m : ℤ := s.val + 1 - (s + 1).val
    have absorbs : LeAlong (m • ·) c b :=
      .of_le_left leastSaturating_le ((leAlong_zsmul_restrict (by simp [m])).smul p)
    refine (absorbs.congr fun B => ?_).shear_eq
    show m • B = (s + 1).val • -B - (s.val • -B - B)
    module
  let n' := translates (κ · - .id Γ) c b c
  have weights : (n <| e ·) = n' := funext (OnePoint.rec rfl carry)
  have back (s B) : (κ s - .id Γ) B + B = κ s B := sub_add_cancel ..
  have fibres : LeAlong τ ((hnFiltration ℙ n').fibre t) (η f) :=
    fibre_hnFiltration_translates_leAlong (χ := .id Γ) le_self le_self le_self back
  rw [moved, weights]
  exact fibres.smul p

local notation "𝔸" => artinSchreierPoint p

theorem saturates_pencilFibre :
    Saturates 𝔸 (fun v => multiples p (.fst Γ Γ) v.1 + multiples p (.snd Γ Γ) v.2) f (η f) := by
  let φ (i j : ZMod p) := multiples p (.fst Γ Γ) i + multiples p (.snd Γ Γ) j
  have vertical (i) : Saturates ℙ (φ i) f (prod 0 c) :=
    saturates_leastSaturating.mono_right (g := .snd Γ Γ) (χ := multiples p (.fst Γ Γ) i)
      le_self.prod_snd fun _ _ => add_comm ..
  have sloped (s j : ZMod p) : Saturates ℙ (fun i => φ i (j - s * i)) f (n s) := by
    let m (i : ZMod p) : ℤ := (j - s * i).val - (j.val - s.val * i.val)
    have absorbed : Saturates ℙ (m · • .id Γ) f b := by
      simpa using Saturates.of_leAlong (ν := ℙ) (φ := (m · • .id Γ)) fun i =>
        leAlong_zsmul_restrict (by simp [m])
    have both : Saturates ℙ (fun i => (multiples p (.id Γ) i).coprod (m i • .id Γ)) f (prod c b) :=
      saturates_leastSaturating.prod absorbed
    let κ := multiples p (-.id Γ) s
    have sheared : LeAlong (shearHom κ) (prod c b) (n s) := le_self.comap_right (isBalanced_shear κ)
    refine both.mono_right (χ := j.val • .snd Γ Γ) sheared fun i (A, B) => ?_
    show i.val • (A + s.val • -B) + m i • B + j.val • B = i.val • A + (j - s * i).val • B
    module
  exact .fibre_hnFiltration (OnePoint.rec vertical sloped)

theorem smul_leastSaturating_le_im : (p : ℝ≥0) • c ≤ (η f).im := by
  set r := (η f).im
  have plane : Saturates 𝔸 (multiples p (.id Γ) ∘ Prod.fst) f r :=
    saturates_pencilFibre.mono_right (g := .inl Γ Γ) leAlong_joinAlong_left 0
      (by simp [-ZMod.natCast_val])
  let w := (p : ℝ≥0)⁻¹ • r
  have r_eq : (p : ℝ≥0) • w = r := by simp [w, NeZero.ne p]
  obtain ⟨_, cover⟩ := exists_hasFibres_artinSchreierPoint (p := p)
  have line : Saturates ℙ (multiples p (.id Γ)) f w :=
    (saturates_iff_of_hasFibres cover).1 (by simpa [r_eq] using plane)
  have least : c ≤ w := line.leastSaturating_le
  rw [← r_eq]
  exact least.smul p

theorem ker_pencilFibre_le : (η f).ker ≤ c ∔ (p : ℝ≥0) • b := by
  have image : (Fintype.card (ZMod p) : ℝ≥0) • c ≤ (η f).im := by
    simpa using smul_leastSaturating_le_im
  simpa using ker_le_iff_le_im.2 image

theorem leastSaturating_idem (killed : f.restrict (nsmulAddMonoidHom p) = 0) :
    leastSaturating c = c := by
  have negative : Saturates ℙ (multiples p (-.id Γ)) c c := .of_le_im (s := t)
    (by simpa [pencilFibre, killed] using smul_leastSaturating_le_im (f := f))
  have self : Saturates ℙ (multiples p (.id Γ)) c c := negative.mono_right (g := -.id Γ) le_self.neg
  exact eq_of_le_of_ge self.leastSaturating_le le_leastSaturating

end ModP.CenteredFamily
