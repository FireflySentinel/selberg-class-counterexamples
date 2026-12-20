module

public import New.Lift.Adelic.FiltrationHeight
public import New.Lift.FibreHeight.Poles

@[expose] public section

open NumberField ParabolicBundle ValuedModule RankModule Finset
open scoped NNReal

variable {F : Type} [Field F] [NumberField F]

theorem PoleDiscs.exists_height_fibre_harderNarasimhanFiltration_le {ι : Type} [Fintype ι]
    {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F} {r : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) (A : AdelicModel F) {ν : ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (b v).map (algebraMap _ F)) (off : ↑(s : F) ∉ Set.range ν) :
    ∃ C : ℝ, ∀ {z : ι → A.M.Filtration} {R : ι → ℕ},
      (∀ v, (z v).HasIntegerJumps (R v)) →
      (∀ v, (z v).StepsIn {U | IsDefinableFrom A.steps U}) → ∀ I η,
      letI y := (harderNarasimhanFiltration ν z).fibre (s : F)
      letI ht (u) := A.height u - A.lattices.pair I u η
      letI E : ℝ := Fintype.card (Option ι) * (∑ v, R v :)
      ht y ≤ ∑ v : ι, (ht (z v) - Real.log (r v) / 2 * ‖z v‖ ^ 2) -
        Real.log (r none) / 2 * ‖y‖ ^ 2 + E * (C + Real.log E) := by
  obtain ⟨a, small⟩ := discs.exists_isSmallOnDisc
  let n := Fintype.card (Option ι)
  refine ⟨a + 3, fun {z R} jumps stepsIn I η => ?_⟩
  set ρ := ∑ v, R v
  set y := (harderNarasimhanFiltration ν z).fibre (s : F)
  let γ (v) := Real.log (r v)
  let w (k : Option ι × Fin ρ) := a - (k.2 + 1 / 2) * γ k.1
  have orders (m : ℕ) : ∑ j : Fin m, (j + 1 / 2 : ℝ) = m ^ 2 / 2 := by
    induction m <;> simp_all [Fin.sum_univ_castSucc]
    ring
  have sizes : ∑ k, w k = n * (ρ * a) - ρ ^ 2 / 2 * (γ none + ∑ v : ι, γ v) := by
    simp only [w, Fintype.sum_prod_type, sum_sub_distrib, ← sum_mul, orders]
    simp [n, ← mul_sum, mul_add]
  obtain ⟨B, inverse⟩ := discs.exists_inverse_coeffMatrix ρ
  have jump_le (v) : R v ≤ ρ := single_le_sum_of_canonicallyOrdered (mem_univ v)
  have rank_eq : n * ρ = ∑ _ : ι, ρ + ρ := by simp [n, add_mul]
  have small_marked (v : ι) : ∃ g, IsSmallOnDisc (discs.principalPart ρ) (ν v) (r v)
      (w · + (ρ - 1 / 2) * γ v) g :=
    integral v ▸ small ρ v
  obtain ⟨g, small_centre⟩ : ∃ g, IsSmallOnDisc (discs.principalPart ρ) (s : F) (r none)
      (w · + (ρ - 1 / 2) * γ none) g :=
    small ρ none
  let β (u : A.M.Filtration) (c) := A.lattices.pair I (u.shift c) η
  have capacity : A.height y - β y ρ ≤
      ∑ v : ι, (A.height (z v) - β (z v) (R v) - γ v / 2 * (‖z v‖ ^ 2 - ρ ^ 2)) -
        γ none / 2 * (‖y‖ ^ 2 - ρ ^ 2) + ∑ k, w k + ↑(n * ρ) * (3 + Real.log ↑(n * ρ)) := by
    refine A.capacity_bound discs.isSection_principalPart (card := by simp) inverse jumps stepsIn
      jump_le rank_eq small_marked off (d := 0) (capacity := by simp [γ]) small_centre ?_
    intro _ _ _ i _
    simp [(η i).shift_zero, (A.lattices i).mem_reesHom_self]
  have shifts : ∑ v, β (z v) (R v) - β y ρ =
      ∑ v, A.lattices.pair I (z v) η - A.lattices.pair I y η := by
    simp [β, ρ, A.lattices.pair_shift, sum_add_distrib, ← sum_mul]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div, sizes, Nat.cast_mul, γ, n]
    at capacity ⊢
  linear_combination capacity - shifts
