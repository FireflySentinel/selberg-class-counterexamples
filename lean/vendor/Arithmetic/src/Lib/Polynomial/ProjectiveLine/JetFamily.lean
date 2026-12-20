module

public import Lib.Polynomial.ProjectiveLine.JetMatrix

@[expose] public section

open Function ParabolicBundle Matrix
open scoped Kronecker

noncomputable section

variable {σ R R' : Type} [CommRing R] [CommRing R'] {β : Type} {r : ℕ}

namespace ModP.SpectralMeasure

variable (σ) in

structure PolynomialCoords where
  β : Type
  r : ℕ
  coord : β × Fin (r + 1) ≃ σ

namespace PolynomialCoords

variable (P : PolynomialCoords σ) (x : σ) (s : R) (v : σ → R)

def IsChain {α : Type*} (rel : α → α → Prop) (a : σ → α) : Prop :=
  ∀ i : P.β × Fin P.r, rel (a (P.coord (i.1, i.2.castSucc))) (a (P.coord (i.1, i.2.succ)))

def order : ℕ := (P.coord.symm x).2

def rev : Equiv.Perm σ := P.coord.permCongr (.prodCongr (.refl _) Fin.revPerm)

@[simp] theorem order_coord (y) : P.order (P.coord y) = y.2 := by simp [order]

@[simp] theorem rev_coord (y) : P.rev (P.coord y) = P.coord (y.1, y.2.rev) := by
  simp [rev, Prod.map]

@[simp] theorem rev_rev : P.rev (P.rev x) = x := by simp [rev, Prod.map]

variable [Fintype σ]

instance : Fintype P.β := .ofInjective (P.coord <| .mk · 0) fun _ _ => by simp

section Representation

variable [DecidableEq σ]

open Classical in

def formAction : Matrix (Fin 2) (Fin 2) R →* Matrix σ σ R where
  toFun γ := reindex P.coord P.coord (1 ⊗ₖ (substMatrix γ (P.r + 1))ᵀ)
  map_one' := by simp [substMatrix_one]
  map_mul' γ δ := by simp [← mul_kronecker_mul, ← transpose_mul, substMatrix_mul_substMatrix]

variable (γ : Matrix (Fin 2) (Fin 2) R)

open Classical in
theorem formAction_coord (y y') : P.formAction γ (P.coord y) (P.coord y') =
    if y'.1 = y.1 then substMatrix γ _ y'.2 y.2 else 0 := by
  simp [formAction, Matrix.one_apply, eq_comm]

theorem formAction_map (f : R →+* R') : (P.formAction γ).map f = P.formAction (γ.map f) := by
  simp [formAction, ← Matrix.ext_iff, Matrix.one_apply, ← substMatrix_map, apply_ite f]

theorem formAction_diagonal (a d : R) :
    P.formAction !![a, 0; 0, d] = diagonal fun x => a ^ P.order x * d ^ P.order (P.rev x) := by
  simp [formAction, substMatrix_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, order, rev,
    comp_def]

end Representation

open Classical in

@[irreducible] def chart (s : OnePoint R) : (σ → R) ≃ₗ[R] σ → R :=
  let u := Units.map P.formAction (frame s)
  toLinearEquivRight'OfInv u.inv_val u.val_inv

theorem chart_apply [DecidableEq σ] (s : OnePoint R) :
    P.chart s v = v ᵥ* P.formAction (frame s).1 := by
  unfold chart
  rfl

theorem chart_coord (s : OnePoint R) (b l) :
    P.chart s v (P.coord (b, l)) = ∑ m, jetMatrix s _ l m * v (P.coord (b, m)) := by
  classical simp [chart_apply, vecMul, dotProduct, ← P.coord.sum_comp, Fintype.sum_prod_type,
    formAction_coord, jetMatrix, mul_comm]

theorem chart_coe_coord (b l) : P.chart (.some s) v (P.coord (b, l)) =
    ∑ m : Fin (P.r + 1), (m : ℕ).choose l * s ^ (m - l : ℕ) * v (P.coord (b, m)) := by
  simp [chart_coord, jetMatrix_coe_apply, mul_comm (s ^ _)]

theorem map_chart (f : R →+* R') (s : OnePoint R) :
    f ∘ P.chart s v = P.chart (s.map f) (f ∘ v) := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, ← jetMatrix_map]

theorem chart_zero : P.chart (.some 0) v = v := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_zero, Matrix.one_apply]

@[simp] theorem chart_infty : P.chart .infty v = v ∘ P.rev := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_infty_apply]

open Classical in

theorem le_of_chart_ne_zero {α : Type*} [Preorder α] {a : σ → α} (le : P.IsChain (· ≤ ·) a) :
    ∀ x y, (P.chart (.some s)).toMatrix' x y ≠ 0 → a x ≤ a y := by
  refine P.coord.surjective.forall₂.2 fun (b, l) (b', m) ne => ?_
  obtain ⟨rfl, entry⟩ : b = b' ∧ jetMatrix (.some s) _ l m ≠ 0 := by
    simpa [chart_apply, formAction_coord] using! ne
  have higher : l ≤ m := le_of_not_gt fun lower =>
    entry (by simp [jetMatrix_coe_apply, Nat.choose_eq_zero_of_lt lower])
  have monotone : Monotone fun m => a (P.coord (b, m)) :=
    Fin.monotone_iff_le_succ.2 fun m => le (b, m)
  exact monotone higher

end PolynomialCoords

variable (β r) in

abbrev stdPolynomialCoords : PolynomialCoords (β × Fin (r + 1)) := ⟨β, r, .refl _⟩

abbrev _root_.ParabolicBundle.jet [Fintype β] (s : OnePoint R) :=
  (stdPolynomialCoords β r).chart s

open Polynomial in

theorem _root_.ParabolicBundle.jet_coeff [Fintype β] (s : R) {f : β → R[X]}
    (degree : ∀ b, (f b).degree < (r + 1 : ℕ)) (b) (l : Fin (r + 1)) :
    jet (.some s) (fun k => (f k.1).coeff k.2) (b, l) = (taylor s (f b)).coeff l := by
  rw [taylor_coeff, hasseDeriv_apply, ← sum_fin _ (by simp) (degree b)]
  simpa [eval_finsetSum, mul_right_comm] using! (stdPolynomialCoords β r).chart_coe_coord s _ b l

variable (β) in

def linearPolynomialCoords : PolynomialCoords (β ⊕ β) :=
  ⟨β, 1, (Equiv.prodComm ..).trans ((finTwoEquiv.prodCongr (.refl β)).trans (.boolProdEquivSum β))⟩

@[simp] theorem linearPolynomialCoords_order (x) :
    (linearPolynomialCoords β).order x = x.elim (fun _ => 0) fun _ => 1 := by
  cases x <;> rfl

@[simp] theorem linearPolynomialCoords_rev (x) : (linearPolynomialCoords β).rev x = x.swap := by
  cases x <;> rfl

theorem PolynomialCoords.IsChain.linear {α : Type*} {rel : α → α → Prop} {a : β ⊕ β → α}
    (h : ∀ b, rel (a (.inl b)) (a (.inr b))) : (linearPolynomialCoords β).IsChain rel a :=
  fun (b, ⟨0, _⟩) => h b

@[simp] theorem linearPolynomialCoords_chart_some [Fintype β] (s : R) (v : β ⊕ β → R) :
    (linearPolynomialCoords β).chart (.some s) v =
      Sum.elim (v ∘ .inl + s • v ∘ .inr) (v ∘ .inr) := by
  let P := linearPolynomialCoords β
  ext (b | b)
  · simpa using! (P.chart_coe_coord s v b 0).trans (Fin.sum_univ_two _)
  · simpa [P, linearPolynomialCoords] using! (P.chart_coe_coord s v b 1).trans (Fin.sum_univ_two _)

end ModP.SpectralMeasure
