module

public import SelbergOrthogonality.Automorphic.HC.Poly

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace Selberg.Automorphic.HC

variable {a n : ℕ}

def wt (σ : Fin a → Fin n) (α : Fin n × Fin n →₀ ℕ) : ℕ :=
  ∑ k : Fin n, ∑ i : Fin a, (i : ℕ) * α (k, σ i)

def dg (α : Fin n × Fin n →₀ ℕ) : ℕ := ∑ v, α v

theorem wt_add (σ : Fin a → Fin n) (α β : Fin n × Fin n →₀ ℕ) :
    wt σ (α + β) = wt σ α + wt σ β := by
  simp only [wt, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

theorem dg_add (α β : Fin n × Fin n →₀ ℕ) : dg (α + β) = dg α + dg β := by
  simp only [dg, Finsupp.add_apply, Finset.sum_add_distrib]

theorem wt_single {σ : Fin a → Fin n} (hσ : Function.Injective σ) (k : Fin n) (i : Fin a) :
    wt σ (Finsupp.single (k, σ i) 1) = i := by
  classical
  unfold wt
  rw [Finset.sum_eq_single k, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hσ.eq_iff, Ne.symm hi']
  · simp
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun i' _ => ?_
    simp [Ne.symm hk']
  · simp

theorem dg_single (v : Fin n × Fin n) : dg (Finsupp.single v 1) = 1 := by
  classical
  unfold dg
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

theorem wt_le {σ : Fin a → Fin n} (hσ : Function.Injective σ) (α : Fin n × Fin n →₀ ℕ) :
    wt σ α ≤ a * dg α := by
  classical
  unfold wt dg
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ∑ i : Fin a, (i : ℕ) * α (k, σ i) ≤ ∑ i : Fin a, a * α (k, σ i) :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ i.isLt.le
    _ = a * ∑ i : Fin a, α (k, σ i) := by rw [Finset.mul_sum]
    _ ≤ a * ∑ l : Fin n, α (k, l) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun l => α (k, l)) (fun x _ y _ h => hσ h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem Lop_coeff_ne {p q : Fin n} {f : Pol n} {β : Fin n × Fin n →₀ ℕ}
    (h : (Lop q p f).coeff β ≠ 0) :
    ∃ k γ, β = γ + Finsupp.single (k, q) 1 ∧ f.coeff (γ + Finsupp.single (k, p) 1) ≠ 0 := by
  classical
  rw [Lop_apply] at h
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_X_mul', coeff_pderiv] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hm : (k, q) ∈ β.support
  · rw [ite_eq_left hm] at hk
    refine ⟨k, β - Finsupp.single (k, q) 1, ?_, left_ne_zero_of_mul hk⟩
    rw [tsub_add_cancel_of_le]
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
  · rw [ite_eq_right hm] at hk; exact absurd rfl hk

theorem descent {σ : Fin a → Fin n} (hσ : Function.Injective σ) (P : Pol n → Prop)
    (hP : ∀ i j : Fin a, i < j → ∀ f, P f → P (Lop (σ j) (σ i) f)) (f : Pol n) (hf : P f)
    (hf0 : f ≠ 0) : ∃ w, P w ∧ w ≠ 0 ∧ ∀ i j : Fin a, i < j → Lop (σ j) (σ i) w = 0 := by
  classical
  set d := f.support.sup dg
  have claim : ∀ k t (g : Pol n), a * d < t + k → P g → g ≠ 0 →
      (∀ α ∈ g.support, dg α ≤ d) → (∀ α ∈ g.support, t ≤ wt σ α) →
      ∃ w, P w ∧ w ≠ 0 ∧ ∀ i j : Fin a, i < j → Lop (σ j) (σ i) w = 0 := by
    intro k
    induction k with
    | zero =>
      intro t g hlt _ hg0 hdg hwt
      obtain ⟨α, hα⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hg0)
      have h1 := hwt α hα
      have h2 := wt_le hσ α
      have h3 := Nat.mul_le_mul_left a (hdg α hα)
      omega
    | succ k ih =>
      intro t g hlt hPg hg0 hdg hwt
      by_cases hall : ∀ i j : Fin a, i < j → Lop (σ j) (σ i) g = 0
      · exact ⟨g, hPg, hg0, hall⟩
      push Not at hall
      obtain ⟨i, j, hij, hne⟩ := hall
      refine ih (t + 1) _ (by omega) (hP i j hij g hPg) hne ?_ ?_
      · intro β hβ
        obtain ⟨k', γ, rfl, hγ⟩ := Lop_coeff_ne (mem_support_iff.mp hβ)
        have := hdg _ (mem_support_iff.mpr hγ)
        rw [dg_add, dg_single] at this ⊢
        exact this
      · intro β hβ
        obtain ⟨k', γ, rfl, hγ⟩ := Lop_coeff_ne (mem_support_iff.mp hβ)
        have := hwt _ (mem_support_iff.mpr hγ)
        rw [wt_add, wt_single hσ] at this ⊢
        have : (i : ℕ) < j := hij
        omega
  exact claim (a * d + 1) 0 f (by omega) hf hf0 (fun α hα => Finset.le_sup hα)
    (fun _ _ => Nat.zero_le _)

def Nsp (σ : Fin a → Fin n) : Submodule ℚ (Pol n) :=
  Submodule.span ℚ {y | ∃ i j : Fin a, i < j ∧ ∃ x, y = Lop (σ i) (σ j) x}

theorem fis_Nsp {σ : Fin a → Fin n} {y w : Pol n} (hy : y ∈ Nsp σ)
    (hw : ∀ i j : Fin a, i < j → Lop (σ j) (σ i) w = 0) : fis y w = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hij, x, rfl⟩ := hy
    rw [fis_Lop, hw i j hij, fis_zero_right]
  | zero => exact fis_zero_left w
  | add y z _ _ hy hz => rw [fis_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [fis_smul_left, hy, mul_zero]

theorem inj_poly {σ : Fin a → Fin n} (hσ : Function.Injective σ) (Z : Module.End ℚ (Pol n))
    (hc : ∀ i j : Fin a, i < j → Commute Z (Lop (σ j) (σ i))) (hZ : ∀ f, Z f ∈ Nsp σ) :
    Z = 0 := by
  refine LinearMap.ext fun f => ?_
  by_contra h
  obtain ⟨w, ⟨f', rfl⟩, hw0, hw⟩ := descent hσ (fun g => ∃ f', g = Z f') (by
    rintro i j hij _ ⟨f', rfl⟩
    exact ⟨Lop (σ j) (σ i) f', (LinearMap.congr_fun (hc i j hij).eq f').symm⟩) (Z f)
    ⟨f, rfl⟩ h
  exact hw0 (fis_self_eq_zero (fis_Nsp (hZ f') hw))

def eσ (σ : Fin a → Fin n) (c : ℕ) : Fin a → Fin a → Module.End ℚ (Pol n) :=
  shiftE (fun i j => Lop (σ i) (σ j)) (c : Module.End ℚ (Pol n))

theorem glRel_reindex {σ : Fin a → Fin n} (hσ : Function.Injective σ) :
    GlRel (fun i j => Lop (σ i) (σ j)) := by
  intro i j k l
  have h := glRel_Lop (σ i) (σ j) (σ k) (σ l)
  simp only [hσ.eq_iff] at h
  exact h

theorem glRel_eσ {σ : Fin a → Fin n} (hσ : Function.Injective σ) (c : ℕ) : GlRel (eσ σ c) :=
  glRel_shiftE (glRel_reindex hσ) c

def JN (σ : Fin a → Fin n) : Submodule ℚ (Module.End ℚ (Pol n)) where
  carrier := {T | ∀ f, T f ∈ Nsp σ}
  add_mem' {_ _} hS hT f := (Nsp σ).add_mem (hS f) (hT f)
  zero_mem' _ := (Nsp σ).zero_mem
  smul_mem' c _ hT f := (Nsp σ).smul_mem c (hT f)

theorem Lop_Nsp {σ : Fin a → Fin n} (hσ : StrictMono σ) {i j : Fin a} (hij : i ≤ j) {y : Pol n}
    (hy : y ∈ Nsp σ) : Lop (σ i) (σ j) y ∈ Nsp σ := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, l, hkl, x, rfl⟩ := hy
    have h := LinearMap.congr_fun (glRel_Lop (σ i) (σ j) (σ k) (σ l)) x
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    have e : Lop (σ i) (σ j) (Lop (σ k) (σ l) x) = Lop (σ k) (σ l) (Lop (σ i) (σ j) x) +
        ((if σ j = σ k then Lop (σ i) (σ l) else 0) x - (if σ l = σ i then Lop (σ k) (σ j) else 0) x) := by
      rw [← h]; abel
    rw [e]
    refine (Nsp σ).add_mem (Submodule.subset_span ⟨k, l, hkl, _, rfl⟩) ((Nsp σ).sub_mem ?_ ?_)
    · split_ifs with h1
      · have : j = k := hσ.injective h1
        exact Submodule.subset_span ⟨i, l, by subst this; exact lt_of_le_of_lt hij hkl, x, rfl⟩
      · exact (Nsp σ).zero_mem
    · split_ifs with h1
      · have : l = i := hσ.injective h1
        exact Submodule.subset_span ⟨k, j, by subst this; exact lt_of_lt_of_le hkl hij, x, rfl⟩
      · exact (Nsp σ).zero_mem
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (Nsp σ).add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact (Nsp σ).smul_mem c hy

theorem borJ_eσ {σ : Fin a → Fin n} (hσ : StrictMono σ) (c : ℕ) :
    BorJ (eσ σ c) (JN σ).toAddSubgroup where
  n_left i j hij x f := by
    simp only [eσ, shiftE, ite_eq_right hij.ne, add_zero, Module.End.mul_apply]
    exact Submodule.subset_span ⟨i, j, hij, x f, rfl⟩
  right x hx y f := by
    simp only [Module.End.mul_apply]
    exact hx (y f)
  b_left i j hij x hx f := by
    simp only [eσ, shiftE, Module.End.mul_apply, LinearMap.add_apply]
    refine (Nsp σ).add_mem (Lop_Nsp hσ hij (hx f)) ?_
    split_ifs
    · rw [Module.End.natCast_apply]; exact (Nsp σ).smul_of_tower_mem c (hx f)
    · exact (Nsp σ).zero_mem

theorem gelfand_poly {σ : Fin a → Fin n} (hσ : StrictMono σ) (c : ℕ) {J : ℕ} (hJ : a < J) :
    newt a (gtr (eσ σ c) univ) J = 0 := by
  have he := glRel_eσ hσ.injective c
  have hB := borJ_eσ hσ c
  have hD : ∀ r, borH (eσ σ c) r ∈ leftStab (JN σ) := fun r =>
    Subalgebra.sum_mem _ fun i _ => borD_mem (leftStab (JN σ))
      (fun i => mem_leftStab.mpr fun x hx => hB.b_left i i le_rfl x hx) r i
  have h1 := newt_congr (J := JN σ) (fun x hx y => hB.right x hx y)
    (fun r => hB.gtr_congr he r) hD a J
  have hcomm : ∀ i j, Commute (eσ σ c i i) (eσ σ c j j) := by
    intro i j
    have := he i i j j
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), sub_zero] at this
      exact sub_eq_zero.mp this
  rw [newt_borH_eq_zero' (eσ σ c) hcomm hJ, sub_zero] at h1
  refine inj_poly hσ.injective _ (fun i j hij => ?_) h1
  have hji : eσ σ c j i = Lop (σ j) (σ i) := by
    simp only [eσ, shiftE, ite_eq_right hij.ne', add_zero]
  rw [← hji]
  exact (commute_newt (fun r => commute_e_gtr he univ (by simp) r) a J).symm

end Selberg.Automorphic.HC
