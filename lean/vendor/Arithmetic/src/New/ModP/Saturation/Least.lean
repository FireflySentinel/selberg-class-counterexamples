module

public import New.ModP.Saturation.Basic

@[expose] public section

open Discrete CatZeroCone ParabolicBundle
open scoped NNReal

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {φ : Δ →+ Γ}
  {f x : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Δ}

variable (p φ) in

def multiples (a : ZMod p) : Δ →+ Γ := a.val • φ

omit [Fact p.Prime] [Fintype Γ] [Fintype Δ] in
@[simp] theorem multiples_apply (a d) : multiples p φ a d = a.val • φ d := rfl

local notation "ℙ" => OnePoint.primeFieldPoint p

variable (f x) in

abbrev SaturatesMultiples : Prop := Saturates ℙ (multiples p (.id Γ)) f x

theorem saturates_smul_self [f.IsSelfAbsorbing] : SaturatesMultiples f ((p : ℝ≥0) • f) := by
  simpa using Saturates.of_leAlong (ν := ℙ) fun a => (le_self.zsmul a.val).congr (natCast_zsmul · _)

local notation "𝒮" => Set.ofPred fun w => IsSelfAbsorbing w ∧ SaturatesMultiples f w

variable (f) in

def leastSaturating : CenteredFamily G.M.Filtration Γ := Classical.epsilon (IsLeast 𝒮)

variable [f.IsSelfAbsorbing]

theorem isLeast_leastSaturating : IsLeast 𝒮 f.leastSaturating := by
  obtain ⟨c, self, below, greatest⟩ :=
    exists_isGLB (S := 𝒮) ⟨inferInstance, saturates_smul_self⟩ fun _ => And.left
  have saturates : SaturatesMultiples f c :=
    .of_ker_le (greatest fun w mem => mem.2.ker_leAlong le_self (below mem) 0)
  exact Classical.epsilon_spec ⟨c, ⟨self, saturates⟩, below⟩

instance : f.leastSaturating.IsSelfAbsorbing := isLeast_leastSaturating.left.left

theorem saturates_leastSaturating : SaturatesMultiples f f.leastSaturating :=
  isLeast_leastSaturating.left.right

theorem Saturates.leastSaturating_le [hx : x.IsSelfAbsorbing] (h : SaturatesMultiples f x) :
    f.leastSaturating ≤ x :=
  isLeast_leastSaturating.2 ⟨hx, h⟩

theorem leastSaturating_le : f.leastSaturating ≤ (p : ℝ≥0) • f :=
  saturates_smul_self.leastSaturating_le

theorem le_leastSaturating : f ≤ f.leastSaturating := by
  let z := translates (multiples p (.id Γ)) f 0 f.leastSaturating
  let y := (hnFiltration ℙ z).fibre (ℙ (.some 0))
  have absorbs (a : ZMod p) : LeAlong (fun (E, D) => E + a.val • D) f y :=
    .fibre_hnFiltration_right ℙ _ (.some a) (le_self.shear_right .zero)
  have difference : LeAlong Prod.snd f y :=
    ((absorbs 1).sub (absorbs 0)).congr (by simp [ZMod.val_one])
  have le_ker : f ≤ y.ker := .map_right difference
  exact le_trans le_ker (saturates_leastSaturating.ker_leAlong le_self le_self 0)

theorem LeAlong.leastSaturating [f'.IsSelfAbsorbing] (le : LeAlong φ f f') :
    LeAlong φ f.leastSaturating f'.leastSaturating := by
  let m := f.leastSaturating.meetAlong f'.leastSaturating φ
  have right : LeAlong φ m f'.leastSaturating := meet_le_right
  have saturates : SaturatesMultiples f m :=
    .of_ker_le <| leAlong_meetAlong
      (saturates_leastSaturating.ker_leAlong le_self meet_le_left 0)
      (saturates_leastSaturating.ker_leAlong le right 0)
  exact .of_le_left saturates.leastSaturating_le right

theorem leastSaturating_pow_smul (k : ℕ) :
    ((p : ℝ≥0) ^ k • f).leastSaturating = (p : ℝ≥0) ^ k • f.leastSaturating := by
  rw [← Nat.cast_pow]
  set q : ℝ≥0 := ↑(p ^ k)
  set u := (q • f).leastSaturating
  have ne : q ≠ 0 := NeZero.ne _
  have frobenius {w} : SaturatesMultiples (q • f) (q • w) ↔ SaturatesMultiples f w := by
    refine saturates_iff_of_hasFibres (φ := multiples p (.id Γ)) (j := id) (ρ := .pow _ (p ^ k)) ?_
    convert RationalMap.hasFibres_pow_char (OnePoint.map_pow_primeFieldPoint (p := p) k) with v
    · exact OnePoint.map_id
    · cases v <;> simp
  have le : u ≤ q • f.leastSaturating :=
    (frobenius.2 saturates_leastSaturating).leastSaturating_le
  have down : SaturatesMultiples f (q⁻¹ • u) :=
    frobenius.1 (by simp [u, ne, saturates_leastSaturating])
  have ge : q • f.leastSaturating ≤ u := by
    simpa [ne] using! down.leastSaturating_le.smul q
  exact eq_of_le_of_ge le ge

instance (c : ℝ≥0) : (f.dilate c).IsSelfAbsorbing :=
  ⟨le_self.dilate c, (exists_le (x := f)).elim fun ϱ le =>
    ⟨ϱ * c, by simpa only [dilate_smul, dilate_one, mul_smul] using! le.dilate c⟩⟩

theorem dilate_leastSaturating_le {c : ℝ≥0} (ne : c ≠ 0) :
    f.leastSaturating.dilate c ≤ (f.dilate c).leastSaturating := by
  set u := (f.dilate c).leastSaturating
  have back : SaturatesMultiples f (u.dilate c⁻¹) := by
    simpa [dilate_dilate, ne] using (saturates_leastSaturating (f := f.dilate c)).dilate c⁻¹
  simpa [dilate_dilate, ne] using! back.leastSaturating_le.dilate c

end ModP.CenteredFamily
