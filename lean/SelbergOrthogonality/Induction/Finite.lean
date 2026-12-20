module

public import SelbergDefinitions.Induction.Finite
public import SelbergOrthogonality.Automorphic.Cusp.Propagate
public import SelbergOrthogonality.Automorphic.Reduce.IwasawaFin
public import SelbergOrthogonality.Automorphic.RS.Glue

@[expose] public section

noncomputable section

open Filter Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS

namespace Selberg.Induction

variable {n : ℕ}

theorem Upper.mul {a b : FinG n} (ha : Upper a) (hb : Upper b) : Upper (a * b) :=
  Matrix.BlockTriangular.mul ha hb

theorem Upper.inv {b : FinG n} (hb : Upper b) : Upper b⁻¹ := by
  unfold Upper
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hb

theorem diag_one (v : Place) (i : Fin n) : diag v 1 i = 1 := by
  simp [diag, localComponent_eq_loc, loc_one]

theorem diag_mul {a b : FinG n} (ha : Upper a) (hb : Upper b) (v : Place) (i : Fin n) :
    diag v (a * b) i = diag v a i * diag v b i := by
  have eq := JPSS.diag_mul_of_upper FiniteAdeles n ha hb i
  change eL v (evalAt v (((a * b : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) i i)) = _
  rw [Units.val_mul, eq, map_mul, map_mul]
  rfl

theorem diag_unit {a : FinG n} (ha : Upper a) (v : Place) (i : Fin n) :
    diag v a i * diag v a⁻¹ i = 1 := by
  rw [← diag_mul ha ha.inv, mul_inv_cancel, diag_one]

theorem diag_ne {a : FinG n} (ha : Upper a) (v : Place) (i : Fin n) : diag v a i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (diag_unit ha v i)

theorem component_unit (α : ℕ → Fin n → ℂ) {a : FinG n} (ha : Upper a) (v : Place)
    (h : IsIntMat (loc v (a : Matrix (Fin n) (Fin n) FiniteAdeles)))
    (h' : IsIntMat (loc v ((a⁻¹ : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles))) :
    component α a v = 1 := by
  unfold component
  refine prod_eq_one fun i _ => ?_
  have h1 : ‖diag v a i‖ ≤ 1 := (mem_integers_iff v _).mp (h i i)
  have h2 : ‖diag v a⁻¹ i‖ ≤ 1 := (mem_integers_iff v _).mp (h' i i)
  have h3 := congrArg (fun z : ℚ_[pr v] => ‖z‖) (diag_unit ha v i)
  rw [norm_mul, norm_one] at h3
  have hn : ‖diag v a i‖ = 1 := le_antisymm h1 (by
    calc (1 : ℝ) = ‖diag v a i‖ * ‖diag v a⁻¹ i‖ := h3.symm
      _ ≤ ‖diag v a i‖ := mul_le_of_le_one_right (norm_nonneg _) h2)
  rw [Padic.norm_eq_zpow_neg_valuation (diag_ne ha v i)] at hn
  have hpr : (1 : ℝ) < pr v := by exact_mod_cast (Fact.out : (pr v).Prime).one_lt
  have he : -(diag v a i).valuation = 0 := (zpow_right_strictMono₀ hpr).injective
    (hn.trans (zpow_zero _).symm)
  rw [neg_eq_zero.mp he, zpow_zero]

theorem component_support (α : ℕ → Fin n → ℂ) {a : FinG n} (ha : Upper a) :
    Function.HasFiniteMulSupport (component α a) := by
  have ev : ∀ᶠ v in cofinite, component α a v = 1 := by
    filter_upwards [eventually_isIntMat_loc (a : Matrix (Fin n) (Fin n) FiniteAdeles),
      eventually_isIntMat_loc ((a⁻¹ : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles)] with v hv hv'
    exact component_unit α ha v hv hv'
  exact ev

theorem finChar_unit (α : ℕ → Fin n → ℂ) {a : FinG n} (ha : Upper a) (hk : a ∈ Kf n) :
    finChar α a = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => component_unit α ha v (hk v).1 (hk v).2

def UnitsAt (α : ℕ → Fin n → ℂ) : Prop := ∀ p : ℕ, p.Prime → ∀ i, α p i ≠ 0

theorem finChar_mul {α : ℕ → Fin n → ℂ} (hα : UnitsAt α) {a b : FinG n}
    (ha : Upper a) (hb : Upper b) : finChar α (a * b) = finChar α a * finChar α b := by
  unfold finChar
  rw [← finprod_mul_distrib (component_support α ha) (component_support α hb)]
  congr 1
  funext v
  unfold component
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hp : (pr v).Prime := Fact.out
  have hz : normChar α (pr v) i ≠ 0 := mul_ne_zero (hα _ hp i)
    (zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'))
  rw [diag_mul ha hb, Padic.valuation_mul (diag_ne ha v i) (diag_ne hb v i), zpow_add₀ hz]

theorem finite_iw (g : FinG n) : ∃ a : FinG n, Upper a ∧ ∃ k ∈ Kf n, g = a * k := by
  obtain ⟨a,k,ha,hk,e⟩ := exists_iwasawa_fin g
  exact ⟨a, fun i j hij => ha i j (Fin.lt_def.mp hij), k, hk, e⟩

theorem spherical_iw {α : ℕ → Fin n → ℂ} (hα : UnitsAt α) {a k : FinG n}
    (ha : Upper a) (hk : k ∈ Kf n) : spherical α (a * k) = finChar α a := by
  unfold spherical
  generalize hy : Classical.epsilon (fun a₀ => Upper a₀ ∧ ∃ k₀ ∈ Kf n, (a * k) = a₀ * k₀) = y
  have hs := (Classical.epsilon_spec (finite_iw (a * k)))
  rw [hy] at hs
  obtain ⟨hu,j,hj,he⟩ := hs
  have eq : a⁻¹ * y = k * j⁻¹ := by rw [← mul_inv_eq_of_eq_mul he]; group
  have q := finChar_unit α (ha.inv.mul hu) (eq.symm ▸ (Kf n).mul_mem hk ((Kf n).inv_mem hj))
  calc finChar α y = finChar α (a * (a⁻¹ * y)) := by rw [mul_inv_cancel_left]
    _ = finChar α a := by rw [finChar_mul hα ha (ha.inv.mul hu), q, mul_one]

theorem spherical_one {α : ℕ → Fin n → ℂ} (hα : UnitsAt α) : spherical α 1 = 1 := by
  have hu : Upper (1 : FinG n) := Matrix.blockTriangular_one
  simpa using (spherical_iw hα hu (Kf n).one_mem).trans (finChar_unit α hu (Kf n).one_mem)

theorem spherical_right {α : ℕ → Fin n → ℂ} (hα : UnitsAt α) (g : FinG n) {k : FinG n}
    (hk : k ∈ Kf n) : spherical α (g * k) = spherical α g := by
  obtain ⟨a,ha,j,hj,rfl⟩ := finite_iw g
  rw [mul_assoc, spherical_iw hα ha ((Kf n).mul_mem hj hk), spherical_iw hα ha hj]

theorem spherical_left {α : ℕ → Fin n → ℂ} (hα : UnitsAt α) {a : FinG n}
    (ha : Upper a) (g : FinG n) : spherical α (a * g) = finChar α a * spherical α g := by
  obtain ⟨b,hb,j,hj,rfl⟩ := finite_iw g
  rw [← mul_assoc, spherical_iw hα (ha.mul hb) hj, finChar_mul hα ha hb, spherical_iw hα hb hj]

end Selberg.Induction
