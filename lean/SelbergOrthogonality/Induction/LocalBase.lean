module

public import SelbergDefinitions.Induction.LocalBase
public import SelbergOrthogonality.Induction.Finite
public import SelbergOrthogonality.Automorphic.Cusp.LeviClaim
public import SelbergOrthogonality.Automorphic.RS.AdelicIwasawa

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

theorem local_upper (v : Place) {a : FinG n} (ha : Upper a) : locP v a ∈ B (pr v) n := by
  intro i j hij
  change eL v (evalAt v (a.val i j)) = 0
  rw [ha hij,map_zero,map_zero]

theorem local_compact (v : Place) {k : FinG n} (hk : k ∈ Kf n) : locP v k ∈ K (pr v) n := by
  rw [K,mem_K_iff,← map_inv]
  exact ⟨fun i j => (mem_integers_iff v _).mp ((hk v).1 i j),
    fun i j => (mem_integers_iff v _).mp ((hk v).2 i j)⟩

theorem iw (g : G p n) : ∃ b ∈ B p n, ∃ k ∈ K p n, g = b*k := by
  suffices h : ∀ (v : Place) (x : G (pr v) n), ∃ b ∈ B (pr v) n, ∃ k ∈ K (pr v) n, x = b*k by
    obtain ⟨v,hv⟩ : ∃ v : Place, pr v = p := ⟨placeOf p,pr_placeOf (Fact.out : p.Prime)⟩
    subst p
    exact h v g
  intro v x
  obtain ⟨b,hb,k,hk,he⟩ := finite_iw (iota v x)
  exact ⟨_,local_upper v hb,_,local_compact v hk,by rw [← map_mul,← he,locP_iota]⟩

theorem diag_basic {a b : G p n} (ha : a ∈ B p n) (hb : b ∈ B p n) (i : Fin n) :
    (a*b).val i i = a.val i i * b.val i i := JPSS.diag_mul_of_upper _ _ ha hb i

theorem diag_inv {a : G p n} (ha : a ∈ B p n) (i : Fin n) :
    a.val i i * (a⁻¹).val i i = 1 := by
  rw [← diag_basic ha ((B p n).inv_mem ha),mul_inv_cancel]; simp

theorem diag_nz {a : G p n} (ha : a ∈ B p n) (i : Fin n) : a.val i i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (diag_inv ha i)

theorem value_mul {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) {b c : G p n}
    (hb : b ∈ B p n) (hc : c ∈ B p n) : value a (b*c) = value a b * value a c := by
  simp only [value,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [diag_basic hb hc,Padic.valuation_mul (diag_nz hb i) (diag_nz hc i),zpow_add₀ (ha i)]

theorem diag_unit_norm {b : G p n} (hb : b ∈ B p n) (hk : b ∈ K p n) (i : Fin n) :
    ‖b.val i i‖ = 1 := by
  have h := congrArg norm (diag_inv hb i)
  rw [norm_mul,norm_one] at h
  obtain ⟨h1,h2⟩ := mem_K_iff.mp hk
  exact le_antisymm (h1 i i) (h.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) (h2 i i)))

theorem value_unit (a : Fin n → ℂ) {b : G p n} (hb : b ∈ B p n) (hk : b ∈ K p n) :
    value a b = 1 := by
  refine prod_eq_one fun i _ => ?_
  have e := diag_unit_norm hb hk i
  rw [Padic.norm_eq_zpow_neg_valuation (diag_nz hb i)] at e
  have h := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective (e.trans (zpow_zero _).symm)
  rw [neg_eq_zero.mp h,zpow_zero]

theorem vector_iw {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) {b k : G p n} (hb : b ∈ B p n)
    (hk : k ∈ K p n) : vector a (b*k) = value a b := by
  unfold vector
  generalize hy : Classical.epsilon (fun b₀ => b₀ ∈ B p n ∧ ∃ k₀ ∈ K p n, (b*k) = b₀*k₀) = y
  have hh := (Classical.epsilon_spec (iw (b*k)))
  rw [hy] at hh
  obtain ⟨hu,j,hj,he⟩ := hh
  have eq : b⁻¹*y = k*j⁻¹ := by rw [← mul_inv_eq_of_eq_mul he]; group
  have hc := (B p n).mul_mem ((B p n).inv_mem hb) hu
  have h1 := value_unit a hc (eq.symm ▸ (K p n).mul_mem hk ((K p n).inv_mem hj))
  calc value a y = value a (b*(b⁻¹*y)) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [value_mul ha hb hc,h1,mul_one]

theorem vector_K {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) {k : G p n} (hk : k ∈ K p n) :
    vector a k = 1 := by
  simpa using (vector_iw ha (B p n).one_mem hk).trans (value_unit a (B p n).one_mem (K p n).one_mem)

theorem vector_right {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) (g : G p n) {k : G p n}
    (hk : k ∈ K p n) : vector a (g*k) = vector a g := by
  obtain ⟨b,hb,j,hj,rfl⟩ := iw g
  rw [mul_assoc,vector_iw ha hb ((K p n).mul_mem hj hk),vector_iw ha hb hj]

def transforms (a : Fin n → ℂ) (f : G p n → ℂ) : Prop :=
  ∀ b ∈ B p n, ∀ g, f (b*g) = value a b * f g

theorem vector_left {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) : transforms (p := p) a (vector a) := by
  intro b hb g
  obtain ⟨c,hc,k,hk,rfl⟩ := iw g
  rw [← mul_assoc,vector_iw ha ((B p n).mul_mem hb hc) hk,vector_iw ha hc hk,value_mul ha hb hc]

abbrev Fun (p n : ℕ) [Fact p.Prime] := G p n → ℂ

def R (g : G p n) : Module.End ℂ (Fun p n) where
  toFun f x := f (x*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem R_apply (g : G p n) (f : Fun p n) (x : G p n) : R g f x = f (x*g) := rfl

theorem R_mul (g h : G p n) (f : Fun p n) : R (g*h) f = R g (R h f) := by
  funext x
  simp only [R_apply,mul_assoc]

theorem transforms.R {a : Fin n → ℂ} {f : Fun p n} (hf : transforms a f) (x : G p n) :
    transforms a (R x f) := by
  intro b hb g
  rw [R_apply,mul_assoc,hf b hb]; rfl

def cyclic (f : Fun p n) := Submodule.span ℂ (Set.range fun x => R x f)

theorem mem_cyclic (f : Fun p n) : f ∈ cyclic f := by
  exact Submodule.subset_span ⟨1,by funext x; simp [R_apply]⟩

theorem cyclic_R (f : Fun p n) (g : G p n) {h : Fun p n} (hh : h ∈ cyclic f) :
    R g h ∈ cyclic f := by
  suffices H : cyclic f ≤ (cyclic f).comap (R g) from H hh
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨g*x,R_mul g x f⟩

theorem transforms_cyclic {a : Fin n → ℂ} {f h : Fun p n} (hf : transforms a f)
    (hh : h ∈ cyclic f) : transforms a h := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨x,rfl⟩
    exact hf.R _
  · intro b hb g
    simp
  · intro u v _ _ hu hv b hb g
    simp [hu b hb,hv b hb,mul_add]
  · intro c u _ hu b hb g
    simp [hu b hb,mul_left_comm]

end Selberg.Induction.PadicModel
