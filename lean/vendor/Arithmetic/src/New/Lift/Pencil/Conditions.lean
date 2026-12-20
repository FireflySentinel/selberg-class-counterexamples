module

public import New.Lift.Pencil.Reduction

@[expose] public section

open FiltrationCone CatZeroCone NumberField Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {C : Type} [Fintype C]
  {c : C → ℝ} {z : C → A} {t : ℝ≥0} {b : ℝ} {u : 𝓞 F}

theorem FiltrationCone.natCast_injective :
    Function.Injective fun k : ℕ => ((k : 𝓞 F) : OnePoint (𝓞 F)) :=
  OnePoint.coe_injective.comp Nat.cast_injective

namespace ParabolicBundle.LimitBundleFiltration

structure MeetsConditions (ζ : LimitBundleFiltration A)
    (Test : OnePoint (𝓞 F) → A → ℝ → Prop) (d : ℝ) : Prop where
  finite : ζ.HasFiniteDegree
  sum_sub_le : ∀ ⦃C : Type⦄ [Fintype C] {s : C → OnePoint (𝓞 F)} {z : C → A} {c : C → ℝ},
    (∀ w, Test (s w) (z w) (c w)) → ∀ apart : s.Injective,
      ∑ w, c w - d ≤ parabolicDegree (markedPointEmbedding apart) z ζ

namespace MeetsConditions

variable {Test : OnePoint (𝓞 F) → A → ℝ → Prop} {d : ℝ} {ξ : LimitBundleFiltration A} {x y : A}
  (meets : ξ.MeetsConditions Test d)
include meets

theorem degree_le : ξ.degree ≤ d := by
  simpa [parabolicDegree] using
    meets.sum_sub_le (s := Empty.elim) (z := nofun) (c := nofun) nofun nofun

theorem sub_le {s} (test : Test s y b) :
    b - d ≤ localParabolicDegree (s.map (algebraMap _ F)) y ξ - ξ.degree := by
  simpa [parabolicDegree, -tsub_le_iff_right] using!
    meets.sum_sub_le (fun _ : Unit => test) (Function.injective_of_subsingleton _)

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

theorem degreeLE_red_degree : (v.redBundleFiltration ξ).DegreeLE ξ.degree := by
  simpa [degreeLE_iff, parabolicDegree] using
    v.parabolicDegree_le_redBundleFiltration meets.finite (s := Empty.elim) nofun Empty.elim

theorem degreeLE_red : (v.redBundleFiltration ξ).DegreeLE d :=
  (meets.degreeLE_red_degree v).mono meets.degree_le

theorem add_sum_sub_le_of_condition_infty (hub : Test .infty y b)
    {s : C → 𝓞 F} (tests : ∀ w, Test (s w) (z w) (c w))
    (apart : Function.Injective fun w => v.toResidue (s w)) : letI ξ' := v.redBundleFiltration ξ
    b + ∑ w, c w - d ≤ ⟪ξ', const (v.red y)⟫ +
      ∑ w, localParabolicDegree (v.toResidue (s w)) (v.red (z w)) ξ' := by
  set ξ' := v.redBundleFiltration ξ
  let node : Option C → OnePoint (𝓞 F) := Option.map s
  have all : ∀ w, Test (node w) (w.elim y z) (w.elim b c) := Option.rec hub tests
  have all_apart : Function.Injective fun w => (node w).map v.toResidue := by
    simpa only [node, OnePoint.map, Option.map_map] using! Option.map_injective apart
  obtain ⟨finite, kept⟩ := v.parabolicDegree_le_redBundleFiltration meets.finite all_apart _
  have degree : b + ∑ w, c w - d ≤ localParabolicDegree .infty (v.red y) ξ' +
      ∑ w, localParabolicDegree (v.toResidue (s w)) (v.red (z w)) ξ' - ξ'.degree := by
    simpa only [parabolicDegree, Fintype.sum_option] using!
      (meets.sum_sub_le all (.of_comp all_apart)).trans kept
  linarith [finite.localParabolicDegree_le .infty (v.red y)]

variable {v} in

theorem le_localParabolicDegree {c c' d' : ℝ} {t' : ℝ≥0} (lt : t < t')
    (hub : Test .infty ((v.p * t) • y) (v.p * t * c + d'))
    {z : Fin v.p → A}
    (linear : ∀ w : Fin v.p, Test (w : 𝓞 F) (t' • z w) (t' * c'))
    (cap : ∀ w s, letI f := (v.redBundleFiltration ξ).fibre s
      ⟪f, v.red (z w)⟫ + ⟪f, v.red y⟫ ≤ c' + c) (test : Test u x b) :
    b ≤ localParabolicDegree (v.toResidue u) (v.red x) (v.redBundleFiltration ξ) +
      t' * (d - d') / (t' - t) := by
  let p := v.p
  set ξ' := v.redBundleFiltration ξ
  let g := ⟪ξ', const (v.red y)⟫
  have product : ⟪ξ', const (v.red ((p * t) • y))⟫ = p * t * g := by
    simp [g, v.red_smul, const_smul, CatZeroCone.inner_smul_right]
  have loses (w s) : localParabolicDegree s (v.red (t' • z w)) ξ' ≤ t' * (c' + c - g) := by
    have seen : g ≤ ⟪ξ'.fibre s, v.red y⟫ := inner_const_le_inner_fibre ..
    grw [localParabolicDegree_le_inner_fibre, IsDedekindDomain.HeightOneSpectrum.red_smul,
      CatZeroCone.inner_smul_right, ← cap w s, seen, add_sub_cancel_right]
  have balance : p * t * c + d' + p • (t' * c') - d ≤ p * t * g + p • (t' * (c' + c - g)) := by
    have apart : Function.Injective fun w : Fin p => v.toResidue w := fun w w' eq =>
      Fin.ext (CharP.natCast_injOn_Iio _ p w.2 w'.2 (by simpa only [map_natCast] using eq))
    grw [← Fin.sum_const, ← Fin.sum_const, ← sum_le_sum fun w _ => loses w _, ← product]
    exact meets.add_sum_sub_le_of_condition_infty v hub linear apart
  have excess : p * (g - c) * (t' - t) ≤ d - d' := by linear_combination balance
  set con := localParabolicDegree (v.toResidue u) (v.red x) ξ'
  have single : p * t * c + d' + b - d ≤ p * t * g + con := by
    simpa [← product, -tsub_le_iff_right] using! meets.add_sum_sub_le_of_condition_infty v hub
      (fun _ : Unit => test) (Function.injective_of_subsingleton _)
  have pos : (0 : ℝ) < t' - t := by simpa
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  linear_combination (t' - t : ℝ) * single + (t : ℝ) * excess

variable {v} (good : d ≤ (v.redBundleFiltration ξ).degree) {s : OnePoint (𝓞 F)}
include good

theorem le_of_le_degree_red (test : Test s x b) :
    b ≤ localParabolicDegree (s.map (algebraMap _ F)) x ξ := by
  linarith [meets.sub_le test, (meets.degreeLE_red_degree v).degree_le]

theorem localParabolicDegree_le_red : localParabolicDegree (s.map (algebraMap _ F)) y ξ ≤
    localParabolicDegree (s.map v.toResidue) (v.red y) (v.redBundleFiltration ξ) := by
  set ξ' := v.redBundleFiltration ξ
  have kept : ∑ _ : Unit, localParabolicDegree (s.map (algebraMap _ F)) y ξ - ξ.degree ≤
      ∑ _ : Unit, localParabolicDegree (s.map v.toResidue) (v.red y) ξ' - ξ'.degree :=
    (v.parabolicDegree_le_redBundleFiltration meets.finite (s := fun _ => s)
      (Function.injective_of_subsingleton _) fun _ => y).2
  rw [Fintype.sum_unique, Fintype.sum_unique] at kept
  linarith [meets.degree_le, good]

end ParabolicBundle.LimitBundleFiltration.MeetsConditions
