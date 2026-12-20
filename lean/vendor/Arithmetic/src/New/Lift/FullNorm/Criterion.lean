module

public import New.Lift.Residue.Main

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP DigitProfile Module
  IsDedekindDomain PadicInt
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {e : κ → ℕ} {a : κ → DigitProfile}

variable (A : FiltrationCone F)

section

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] [Algebra R (𝓞 F)] {𝔭 : HeightOneSpectrum (𝓞 F)} {𝔮 : Ideal R}
  [𝔭.asIdeal.LiesOver 𝔮] {π : ∀ j : ℕ, R →+* ZMod (𝔭.p ^ j)}
  (ker : ∀ j : ℕ, RingHom.ker (π j) = 𝔮 ^ j)
include ker

theorem red_digitPoint_pi (h : ∀ k, IsPeriodSum 𝔭.p (e k) (a k)) {V : SampleSpace → κ → R}
    (hV : DependsOnFinite V) (uniform : Uniform fun o k => π (e k) (V o k)) :
    𝔭.red (A.digitPoint a fun o k => algebraMap R (𝓞 F) (V o k)) =
      𝔭.red (info A fun o k => π (e k) (V o k)) := by
  let E (o : SampleSpace) (k : κ) := π (e k) (V o k)
  let W (o : SampleSpace) (k : κ) := algebraMap R (𝓞 F) (V o k)
  have hW : DependsOnFinite W := hV.comp (algebraMap R (𝓞 F) ∘ ·)
  have each (k) : Uniform (E · k) := uniform.apply k
  have compact : IsCompactlySupported a := isCompactlySupported_of_isPeriodSum h
  let x := A.digitPoint a W
  have sees (k) : profileInner (fun _ : Unit => a k) (fun _ => a k) ≤
      ⟪𝔭.red x, 𝔭.red (info A (E · k))⟫ := by
    let y := A.digitPoint (fun _ : Unit => a k) fun o _ => W o k
    have reads : 𝔭.red y = 𝔭.red (info A (E · k)) :=
      (h k).red_digitPoint_eq_red_info ker (hV.comp (· k)) (each k)
    obtain ⟨full, lifts : A.reduce y = _⟩ := hasFullNorm_and_reduce_eq_of_red_eq
      (fun _ : Unit => h k) (hW.comp fun w _ => w k) (each k) (by simp) reads
    calc _ ≤ ⟪A.limitDigitFiltration a W, A.reduce y⟫ :=
          lifts ▸ full.profileInner_le_inner_of_eq_comp hW (fun _ => k) rfl rfl
      _ ≤ ⟪x, y⟫ := A.inner_limitDigitFiltration_le_inner_digitPoint y
      _ ≤ _ := by grw [𝔭.inner_le_inner_red, reads]
  let z := 𝔭.red (info A E)
  have all : profileInner a a ≤ ⟪𝔭.red x, z⟫ := by
    grw [show z = _ from 𝔭.red_info_tuple uniform, ← sum_inner_le_inner_coneSum, ← sees]
    simp [profileInner]
  have norm_z : ‖z‖ ^ 2 = profileInner a a := by
    rw [𝔭.norm_red, norm_info_sq_eq_profileInner A h uniform (by simp [Nat.card_pi])]
  have short : ‖𝔭.red x‖ ≤ profileNorm a := (𝔭.norm_red x).trans_le (A.norm_digitPoint_le compact)
  exact eq_of_norm_le_of_sq_le_inner short (Real.le_sqrt_of_sq_le norm_z.le)
    (profileNorm_sq.trans_le all)

end

theorem hasFullNorm_and_reduce_eq_of_isPeriodSum (v : PadicIntPoint F)
    (h : ∀ k, IsPeriodSum v.p (e k) (a k)) {V : SampleSpace → κ → 𝓞 F} (hV : DependsOnFinite V)
    (uniform : Uniform fun o k => v.toZModPow (e k) (V o k)) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  let Q := v.ideal
  have : Q.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have reads : Q.red (A.digitPoint a V) = Q.red (info A fun o k => v.toZModPow (e k) (V o k)) :=
    A.red_digitPoint_pi v.ker_toZModPow h hV uniform
  exact hasFullNorm_and_reduce_eq_of_red_eq h hV uniform (by simp [Nat.card_pi]) reads

end FiltrationCone
