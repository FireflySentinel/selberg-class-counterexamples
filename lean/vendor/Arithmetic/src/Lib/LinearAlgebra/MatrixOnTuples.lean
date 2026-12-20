module

public import Mathlib

@[expose] public section

universe u

namespace Sum

variable {α β γ : Type*} {p : (α ⊕ β → γ) → Prop}

theorem exists_fun_iff_exists_elim : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) := exists_sum p

theorem forall_fun_iff_forall_elim : (∀ z, p z) ↔ ∀ x y, p (Sum.elim x y) := forall_sum

theorem elim_eq_zero_iff [Zero γ] {x : α → γ} {y : β → γ} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← elim_zero_zero, elim_eq_iff]

end Sum

namespace Matrix

variable {R : Type} [CommRing R] {ι κ μ ν : Type}

def onTuples {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] :
    Matrix κ ι R →ₗ[R] (ι → W) →ₗ[R] (κ → W) :=
  .mk₂ R (fun t x k => ∑ i, t k i • x i)
    (by simp [funext_iff, add_smul, Finset.sum_add_distrib])
    (by simp [funext_iff, mul_smul, Finset.smul_sum])
    (by simp [funext_iff, Finset.sum_add_distrib])
    (fun c => by simp [funext_iff, Finset.smul_sum, smul_comm c])

open Classical in

noncomputable def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R :=
  of fun k i => if i = f k then 1 else 0

variable {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]

theorem onTuples_apply (t : Matrix μ ι R) (x : ι → W) (k : μ) :
    t.onTuples x k = ∑ i, t k i • x i := rfl

attribute [local simp] onTuples_apply Matrix.one_apply

theorem onTuples_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    (s * t).onTuples x = s.onTuples (t.onTuples x) := by
  ext m
  simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm

@[simp] theorem onTuples_one [DecidableEq ι] (x : ι → W) :
    (1 : Matrix ι ι R).onTuples x = x := by
  simp [funext_iff]

theorem onTuples_comp {W' : Type u} [AddCommGroup W'] [Module R W'] (f : W →ₗ[R] W')
    (t : Matrix μ ι R) (x : ι → W) : t.onTuples (f ∘ x) = f ∘ t.onTuples x := by
  simp [funext_iff]

theorem onTuples_fromCols (s : Matrix μ ι R) (t : Matrix μ κ R) (x : ι ⊕ κ → W) :
    (fromCols s t).onTuples x = s.onTuples (x ∘ Sum.inl) + t.onTuples (x ∘ Sum.inr) := by
  simp [funext_iff]

theorem onTuples_fromRows (s : Matrix μ ι R) (t : Matrix ν ι R) (x : ι → W) :
    (fromRows s t).onTuples x = Sum.elim (s.onTuples x) (t.onTuples x) := by
  simp [funext_iff]

theorem onTuples_eq_sum_onTuples_submatrix {τ : κ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι)
    (t : Matrix μ ι R) (x : ι → W) :
    t.onTuples x = ∑ j, (t.submatrix id (e ∘ .mk j)).onTuples (x ∘ e ∘ .mk j) := by
  simp [funext_iff, ← e.sum_comp, Fintype.sum_sigma]

open scoped Classical

@[simp] theorem onTuples_selectionMatrix (f : μ → ι) (x : ι → W) :
    (selectionMatrix R f).onTuples x = x ∘ f := by
  simp [funext_iff, selectionMatrix]

theorem selectionMatrix_mul (f : μ → ι) (t : Matrix ι ν R) :
    selectionMatrix R f * t = t.submatrix f id := by
  simp [← ext_iff, selectionMatrix, Matrix.mul_apply]

theorem selectionMatrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : μ → ν) :
    (selectionMatrix R f).map φ = selectionMatrix S f := by
  simp [← ext_iff, selectionMatrix]

end Matrix
