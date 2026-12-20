module

public import New.Zeta.HeightUpperBound.Tree.Defs

@[expose] public section

open Discrete CatZeroCone ModP LatticeBox
open Fintype (card)
open scoped NNReal RealInnerProductSpace BigOperators

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι Θ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype Θ] [Nonempty Θ] {t l : ℕ} {S : HeightBoundParameters L} {r : ℕ → ℝ≥0}

local notation "H" => Finset.entropy Finset.univ

abbrev difference {G : Type} [Sub G] (ζ : Θ → G) (p : Θ × Θ) : G := ζ p.1 - ζ p.2

section Moment

variable {v : ℝ} {ζ : Θ → ℤ} (moment : 𝔼 θ, (ζ θ : ℝ) ^ 2 ≤ v)
include moment

theorem expect_sub_sq_le : 𝔼 p, ((difference ζ p : ℤ) : ℝ) ^ 2 ≤ 2 * v := by
  simp [sub_sq, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.expect_mul]
  linarith [mul_self_nonneg (𝔼 θ, (ζ θ : ℝ))]

theorem entropy_sub_le (hv : 1 ≤ v) :
    H (difference (ζ ∘ · : (ι → Θ) → _)) ≤ card ι * (Real.log (2 * v) / 2 + 4) := by
  refine entropy_le_of_expect_sq_le (by linarith) fun k => ?_
  have eval := isBalanced_eval (α := fun _ : ι => Θ) k
  exact ((eval.prodMap eval).expect_comp _).trans_le (expect_sub_sq_le moment)

end Moment

theorem entropy_add_eq_entropy_sub (ζ : Θ → ℤ) :
    H (fun p : (ι → Θ × Θ) × (ι → Θ × Θ) => difference ζ ∘ p.1 + difference ζ ∘ p.2) =
      H (difference (difference ζ ∘ · : (ι → Θ × Θ) → _)) := by
  have swap : IsBalanced (Prod.map id (Prod.swap ∘ ·) : (ι → Θ × Θ) × (ι → Θ × Θ) → _) :=
    isBalanced_id.prodMap (.of_bijective Prod.swap_bijective.comp_left)
  refine (congrArg H ?_).trans (swap.entropy_comp _)
  ext p k
  simp [difference]
  ring

theorem HeightBoundParameters.exists_step_le (r : ℝ≥0) {w : Θ → ι → ℤ} {τ : Θ × Θ → ι ⊕ ι → ℤ}
    (τ_eq : τ = fun p => Sum.elim (w p.1) (w p.2)) {q : ℕ} [NeZero q] {e δ : ℝ}
    (adds : HasSmallCarry e leastResidue (cubeMod q ∘ τ) τ) {x} {y : CenteredFamily X Θ}
    (below : LeAlong (cubeMod q ∘ w) x y δ) :
    ∃ u, LeAlong (cubeMod q ∘ τ) (S.step r x) u (8 * r * e + 2 * δ) ∧ ⟪u, 1⟫ + r * H τ ≤
      2 * ⟪y, 1⟫ + r * (H (linearForm (some 1) ∘ τ) + H (linearForm (some 2) ∘ τ)) := by
  let left := y.comap _ (isBalanced_fst (β := Θ))
  let right := y.comap _ (isBalanced_snd (α := Θ))
  let y' (v : Option (Fin 3)) := v.elim right ![left, right, left]
  have read (v) : LeAlong (cubeMod q ∘ τ) (onPartner x v) (y' v) δ := by
    subst τ_eq
    fin_cases v <;> exact below.comap _ _ _ rfl
  let h := S.fibre (markedPointFamily r τ y')
  obtain ⟨k, known : τ.FactorsThrough (cubeMod (2 ^ k) ∘ τ),
      above : LeAlong (cubeMod (2 ^ k) ∘ τ) ((2 * r) • 1) h⟩ := S.exists_leAlong_fibre r τ y'
  obtain ⟨u, mass : ⟪u, 1⟫ + 2 * r * H (cubeMod (2 ^ k) ∘ τ) ≤ ⟪h, 1⟫, bounds⟩ :=
    above.exists_sub_infoComp
  have fibre_le : LeAlong (cubeMod q ∘ τ) (S.step r x ∔ (2 * r) • 1) h (8 * r * e + 2 * δ) := by
    rw [← S.fibre_markedPointFamily]
    refine (S.leAlong_fibre fun v => leAlong_markedPointFamily r adds .rfl (read v)).mono
      (le_of_eq ?_)
    simp
    ring
  refine ⟨u, bounds fibre_le, ?_⟩
  let line (v) := H (linearForm v ∘ τ)
  have mass_y' (v) : ⟪y' v, 1⟫ = ⟪y, 1⟫ := by fin_cases v <;> exact inner_comap_one ..
  have mass_h := calc ⟪h, 1⟫
    _ = ∑ v, (r * line v + 2⁻¹ * ⟪y' v, 1⟫) := by
        simp only [h, line, S.inner_fibre_one, inner_markedPointFamily_one]
    _ = r * (line (some 0) + line none) + r * (line (some 1) + line (some 2)) + 2 * ⟪y, 1⟫ := by
        norm_num [mass_y', Fin.sum_univ_three]
        ring
  have apart : line (some 0) + line none ≤ H τ := by
    subst τ_eq
    exact (entropy_prodMap w w).symm.trans_le <| Finset.entropy_le_of_factorsThrough
      (.comp_left .rfl (Equiv.sumArrowEquivProdArrow ι ι ℤ))
  calc ⟪u, 1⟫ + r * H τ = ⟪u, 1⟫ + 2 * r * H τ - r * H τ := by ring
    _ ≤ ⟪h, 1⟫ - r * (line (some 0) + line none) := by
        grw [apart, ← mass, ← Finset.entropy_le_of_factorsThrough known]
    _ = _ := by linear_combination mass_h

variable {κ : Type} [Fintype κ] [DecidableEq κ] {x : CenteredFamily X (κ → ZMod (S.Q ^ l))}
  (tree : S.IsTree r t x) (mono : Monotone r) (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹)
include tree mono hr

theorem exists_tree_le {v Λ : ℝ} (hv : 1 ≤ v) (hΛ : 1 ≤ Λ) {ζ : Θ → ℤ}
    (small : ∀ θ, Λ ^ 4 * |(ζ θ : ℝ)| ≤ (S.Q ^ l : ℕ))
    (moment : 𝔼 θ, (ζ θ : ℝ) ^ 2 ≤ v) :
    ∃ y, LeAlong (cubeMod _ ∘ (ζ ∘ ·)) x y (7 * (carryBound κ / Λ)) ∧
      ⟪y, 1⟫ ≤ card κ * ((∑ s ∈ .range t, r s) / 2 * Real.log 2) +
        r t * (card κ * (Real.log (2 * v) / 2 + 4) - H (difference (ζ ∘ · : (κ → Θ) → _))) := by
  induction tree generalizing Θ v Λ with
  | zero =>
    refine ⟨0, CenteredFamily.LeAlong.zero_left.mono (by positivity), ?_⟩
    grw [entropy_sub_le moment hv]
    simp
  | @succ t κ _ _ l x _ ih =>
    let ζ' := difference ζ
    have small' (p) : (4 * Λ) ^ 4 * |(ζ' p : ℝ)| ≤ (S.Q ^ (l + 1) : ℕ) := by
      grw [Int.cast_sub, abs_sub, pow_succ _ l, Nat.cast_mul, ← S.le_Q]
      linarith [small p.1, small p.2, (S.Q ^ l : ℕ).cast_nonneg (α := ℝ)]
    obtain ⟨y, below : LeAlong (cubeMod _ ∘ (ζ' ∘ ·)) x y (7 * (carryBound κ / (4 * Λ))), mass⟩ :=
      ih (by linarith) (by linarith) small' (expect_sub_sq_le moment)
    let π : (κ → Θ × Θ) × (κ → Θ × Θ) ≃ (κ ⊕ κ → Θ) × (κ ⊕ κ → Θ) :=
      (Equiv.sumArrowEquivProdArrow ..).symm.trans (.arrowProdEquivProdArrow ..)
    have balanced : IsBalanced π := .of_bijective π.bijective
    let z' := difference (ζ ∘ · : (κ ⊕ κ → Θ) → _)
    let τ := z' ∘ π
    let ε' := carryBound (κ ⊕ κ) / (4 * Λ)
    have τ_carry : HasSmallCarry ε' leastResidue (cubeMod (S.Q ^ (l + 1)) ∘ τ) τ :=
      hasSmallCarry_leastResidue_of_abs_le (by linarith) fun p k => small' ((π p).1 k, (π p).2 k)
    let line (i : Fin 3) := H (linearForm i ∘ τ)
    let δ := 8 * r t * ε' + 2 * (7 * (carryBound κ / (4 * Λ)))
    obtain ⟨u, step_le : LeAlong (cubeMod _ ∘ τ) (S.step (r t) x) u δ,
        step : ⟪u, 1⟫ + r t * H τ ≤ 2 * ⟪y, 1⟫ + r t * (line 1 + line 2)⟩ :=
      S.exists_step_le (r t) (τ := τ) (by ext p (k | k) <;> rfl) τ_carry below
    let u' := u ∔ infoComp X (Prod.snd ∘ π)
    have clip_le : LeAlong (cubeMod _ ∘ (ζ ∘ ·) ∘ Prod.fst ∘ π)
        (clipped (S.step (r t) x) (S.Q ^ l)) u' (δ + 2 * (ε' + carryBound (κ ⊕ κ) / Λ)) :=
      step_le.clipped_le_coneAdd τ_carry
        (hasSmallCarry_leastResidue_of_abs_le (τ := fun p => ζ ∘ (π p).1) hΛ fun _ _ => small _)
        fun p p' (same : (π p).2 = (π p').2) => by simp [τ, z', same]
    have first := isBalanced_fst.comp balanced
    refine ⟨u'.map _ first, .map_right (clip_le.mono ?_), ?_⟩
    ·
      unfold δ ε'
      grw [hr t, carryBound_le_carryBound_sum (κ := κ)]
      exact le_of_eq (by ring)
    have forget : ⟪u'.map _ first, 1⟫ ≤ ⟪u, 1⟫ := by
      unfold u'
      rw [← one_comap (isBalanced_snd.comp balanced)]
      exact u.inner_map_add_comap_one_le π.bijective first _ 1
    set σ := (∑ s ∈ .range t, r s : ℝ≥0)
    set b := Real.log (2 * v) / 2 + 4
    replace mass : ⟪y, 1⟫ ≤
        card κ * (σ / 2 * Real.log 2) + r t * (card κ * (Real.log 2 / 2 + b) - line 2) := by
      rwa [Real.log_mul two_ne_zero (by positivity), add_div, add_assoc] at mass
    have sum_eq : line 1 = line 2 := entropy_add_eq_entropy_sub ζ
    have deficit : 0 ≤ card (κ ⊕ κ) * b - H z' := sub_nonneg.2 (entropy_sub_le moment hv)
    calc _ ≤ 2 * ⟪y, 1⟫ + r t * (2 * line 2 - H z') := by
          rw [← show H τ = H z' from balanced.entropy_comp z']
          linear_combination forget + step + r t * sum_eq
      _ ≤ card (κ ⊕ κ) * ((σ + r t) / 2 * Real.log 2) + r t * (card (κ ⊕ κ) * b - H z') := by
          push_cast [Fintype.card_sum]
          linear_combination 2 * mass
      _ ≤ _ := by
          grw [Finset.sum_range_succ, NNReal.coe_add,
            ← show (r t : ℝ) ≤ r (t + 1) from mono t.le_succ]

theorem inner_tree_one_le (hl : l ≤ S.R + 9 * S.n) :
    ⟪x, 1⟫ ≤ card κ * ((∑ s ∈ .range t, r s) / 2 * Real.log 2) + S.errorUnit κ ^ 2 := by
  let q : ℕ := S.Q ^ l
  have small (θ : ZMod q) : |((θ.cast : ℤ) : ℝ)| ≤ q := abs_leastResidue_le (fun _ : Unit => θ) ()
  have moment : 𝔼 θ : ZMod q, ((θ.cast : ℤ) : ℝ) ^ 2 ≤ q ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun θ _ => by grw [← sq_abs, small]
  set main := (∑ s ∈ .range t, r s) / 2 * Real.log 2
  let z' := difference (ZMod.cast ∘ · : (κ → ZMod q) → κ → ℤ)
  obtain ⟨y, below,
      mass : ⟪y, 1⟫ ≤ card κ * main + r t * (card κ * (Real.log (2 * q ^ 2) / 2 + 4) - H z')⟩ :=
    exists_tree_le tree mono hr (Λ := 1) (mod_cast NeZero.one_le) le_rfl
      (by simpa only [one_pow, one_mul] using small) moment
  let ε := carryBound κ
  let N := ‖(1 : CenteredFamily X (κ → ZMod q))‖
  have mass_le : ⟪x, 1⟫ ≤ ⟪y, 1⟫ + 7 * (ε / 1) * N :=
    (below.congr (f' := id) (coordMod_boxRep _ q)).inner_one_le
  let cls (p : (κ → ZMod q) × (κ → ZMod q)) := p.1 + -p.2
  have uniform : IsBalanced cls :=
    isBalanced_fst.comp (CenteredFamily.isBalanced_shear fun d : κ → ZMod q => -d)
  have classes : card κ * Real.log q ≤ H z' :=
    calc _ = Real.log (card (κ → ZMod q)) := by simp
      _ = H cls := uniform.entropy_eq.symm
      _ ≤ H z' := Finset.entropy_le_of_factorsThrough fun _ _ same => by
        simpa [cls, z', sub_eq_add_neg, coordMod, funext_iff] using congr(cubeMod q $same)
  have light := calc ⟪y, 1⟫
    _ ≤ card κ * (main + r t * (Real.log 2 / 2 + 4)) := by
        rw [Real.log_mul two_ne_zero (mod_cast NeZero.ne _), Real.log_pow] at mass
        linear_combination mass + (r t : ℝ) * classes
    _ ≤ card κ * (main + 2⁻¹ * (2 / 2 + 4)) := by
        grw [Real.log_le_self zero_le_two, hr t]
    _ = card κ * main + 5 / 8 * ε ^ 2 := by
        simp [ε, mul_pow]
        ring
  have negligible : 100 * (2 * ε * (N + 3 * (2 * ε))) ≤ S.errorUnit κ ^ 2 :=
    S.mul_le_errorUnit_sq κ X hl (by positivity) (S.carryBound_le κ)
  linarith only [mass_le, light, negligible, sq_nonneg (S.errorUnit κ), sq_nonneg ε]

end HeightUpperBound
