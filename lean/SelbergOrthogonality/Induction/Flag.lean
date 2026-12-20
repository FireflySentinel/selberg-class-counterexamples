module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
open Finset

namespace Selberg.Induction.PadicModel

variable {n p : ℕ}

def flagTail (n j : ℕ) (i : Fin n) : ℂ := if j ≤ i.val then 1 else 0

def flagDelta (j : Fin n) (i : Fin n) : ℂ := if i = j then 1 else 0

theorem flag_sub (j : Fin n) :
    flagTail n j.val - flagTail n (j.val + 1) = flagDelta j := by
  funext i
  simp only [Pi.sub_apply,flagTail,flagDelta]
  split_ifs <;> first | omega | simp

theorem flag_sum (f : Fin n → ℂ) : f = ∑ j, f j • flagDelta j := by
  funext i
  simp [Finset.sum_apply,flagDelta]

theorem flag_cyclic (hp : 1 < p) (d : Fin n → ℂ) (R : ℝ) (hr : 0 < R)
    (hd : ∀ i, ‖d i‖ = R) (T : Module.End ℂ (Fin n → ℂ))
    (ht : ∀ j i, T (flagTail n j) i = if j ≤ i.val then d i * (p : ℂ) ^ (i.val - j) else 0)
    (W : Submodule ℂ (Fin n → ℂ)) (h1 : (fun _ => (1 : ℂ)) ∈ W)
    (hs : ∀ f ∈ W, T f ∈ W) : W = ⊤ := by
  have hcol (j i : Fin n) : T (flagDelta j) i = T (flagTail n j.val) i -
      T (flagTail n (j.val + 1)) i := by rw [← flag_sub, map_sub]; rfl
  have diag (f : Fin n → ℂ) (i : Fin n) (h : ∀ j < i, f j = 0) : T f i = d i * f i := by
    conv_lhs => rw [flag_sum f,map_sum,Finset.sum_apply]
    rw [Fintype.sum_eq_single i]
    · simp [hcol,ht,mul_comm]
    intro j hj
    rcases lt_or_gt_of_ne hj with he | he
    · rw [h j he,zero_smul,map_zero]; rfl
    · have hlt := Fin.lt_def.mp he
      simp [hcol,ht,not_le.mpr hlt,show ¬ j.val + 1 ≤ i.val by omega]
  have step (j : Fin n) (hj : flagTail n j.val ∈ W) : flagDelta j ∈ W := by
    let L : Module.End ℂ (Fin n → ℂ) := (p : ℂ) • T - d j • LinearMap.id
    have app (f : Fin n → ℂ) (i : Fin n) : L f i = p * T f i - d j * f i := by
      simp [L]
    have inj : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro f hf
      funext i
      induction i using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)) with
      | h i ih =>
        have hne : (p : ℂ) * d i ≠ d j := by
          intro e
          have ee := congrArg norm e
          rw [norm_mul,hd,hd,Complex.norm_natCast] at ee
          exact (ne_of_gt (show R < p * R by exact lt_mul_of_one_lt_left hr (by exact_mod_cast hp))) ee
        have e := congrFun hf i
        rw [app,diag f i ih,← mul_assoc,← sub_mul] at e
        exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
    have st : ∀ f ∈ W, L f ∈ W := fun f hf =>
      W.sub_mem (W.smul_mem _ (hs f hf)) (W.smul_mem _ hf)
    have key : L (flagDelta j) = ((p : ℂ)-1) • T (flagTail n j.val) := by
      funext i
      rw [app,hcol,Pi.smul_apply,smul_eq_mul,ht,ht,flagDelta]
      rcases lt_trichotomy i j with e | e | e
      · simp [not_le.mpr (Fin.lt_def.mp e),e.ne,show ¬ j.val + 1 ≤ i.val by omega]
      · subst i
        simp
        ring
      · have h : i.val - j.val = i.val - (j.val + 1) + 1 := by omega
        rw [ite_eq_left (Fin.le_def.mp e.le),ite_eq_left (show j.val + 1 ≤ i.val by omega),
          ite_eq_right (ne_of_gt e),h,pow_succ]
        ring
    have hm : L (flagDelta j) ∈ W := key.symm ▸ W.smul_mem _ (hs _ hj)
    have surj : Function.Surjective (L.restrict st) := LinearMap.injective_iff_surjective.mp
      (fun a b e => Subtype.ext (inj (congrArg Subtype.val e)))
    obtain ⟨a,ha⟩ := surj ⟨_,hm⟩
    exact inj (show L a.val = L (flagDelta j) from congrArg Subtype.val ha) ▸ a.property
  have hall (k : ℕ) (hk : k ≤ n) : flagTail n k ∈ W := by
    induction k with
    | zero => rwa [show flagTail n 0 = fun _ => 1 by funext i; simp [flagTail]]
    | succ k ih =>
      have hv := ih (by omega)
      have he := W.sub_mem hv (step ⟨k,hk⟩ hv)
      rw [← flag_sub] at he
      simpa using he
  apply top_unique
  intro f _
  rw [flag_sum f]
  exact W.sum_mem fun i _ => W.smul_mem _ (step i (hall i.val i.isLt.le))

variable [NeZero p]

def firstNonzero (i : Fin n) (x : Fin n → Fin p) : Fin n :=
  (univ.filter fun k => k = i ∨ x k ≠ 0).min' ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩

theorem first_test (i : Fin n) (x : Fin n → Fin p) (j : ℕ) :
    j ≤ (firstNonzero i x).val ↔ j ≤ i.val ∧ ∀ k, k.val < j → x k = 0 := by
  have he (k : Fin n) (hk : k = i ∨ x k ≠ 0) : firstNonzero i x ≤ k :=
    min'_le (univ.filter fun l : Fin n => l = i ∨ x l ≠ 0) k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  constructor
  · intro h
    refine ⟨h.trans (Fin.le_def.mp (he i (Or.inl rfl))),fun k hk => ?_⟩
    by_contra hn
    exact (not_le_of_gt hk) (h.trans (Fin.le_def.mp (he k (Or.inr hn))))
  · rintro ⟨hi,hx⟩
    have hm : firstNonzero i x = i ∨ x (firstNonzero i x) ≠ 0 :=
      (mem_filter.mp (min'_mem (univ.filter fun l : Fin n => l = i ∨ x l ≠ 0)
        ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩)).2
    by_contra! h
    exact hm.elim (fun e => by omega) (fun he => he (hx _ h))

def flagShift (p : ℕ) [NeZero p] (a : Fin n → ℂ) : Module.End ℂ (Fin n → ℂ) where
  toFun f i := a i * ∑ x : Fin n → Fin p, f (firstNonzero i x)
  map_add' f g := by funext i; simp [Finset.sum_add_distrib,mul_add]
  map_smul' c f := by funext i; simp [← Finset.mul_sum,mul_left_comm]

theorem shift_tail (a : Fin n → ℂ) (j : ℕ) (i : Fin n) :
    flagShift p a (flagTail n j) i =
      if j ≤ i.val then (a i * (p : ℂ) ^ (n - i.val)) * (p : ℂ) ^ (i.val - j) else 0 := by
  change a i * (∑ x : Fin n → Fin p, flagTail n j (firstNonzero i x)) = _
  simp only [flagTail,first_test]
  by_cases hj : j ≤ i.val
  · have hjn : j < n := lt_of_le_of_lt hj i.isLt
    let r : Fin n := ⟨j,hjn⟩
    let c (k : Fin n) (z : Fin p) : ℂ := if k.val < j → z = 0 then 1 else 0
    have ht (k : Fin n) : ∑ z, c k z = if k ∈ Ici r then (p : ℂ) else 1 := by
      by_cases h : k.val < j
      · have ha : k ∉ Ici r := fun hm => (not_le.mpr h) (Fin.le_def.mp (mem_Ici.mp hm))
        simp [c,h,ha]
      have ha : k ∈ Ici r := mem_Ici.mpr (Fin.le_def.mpr (not_lt.mp h))
      simp [c,h,ha]
    have hc : (∑ x : Fin n → Fin p, ∏ k, c k (x k)) = (p : ℂ) ^ (n - j) := by
      rw [← Fintype.prod_sum]
      simp only [ht]
      rw [prod_ite_mem_eq (Ici r) (fun _ => (p : ℂ)),prod_const,Fin.card_Ici]
    have he (x : Fin n → Fin p) : (∏ k, c k (x k)) =
        if j ≤ i.val ∧ ∀ k : Fin n, k.val < j → x k = 0 then 1 else 0 := by
      simp only [c,Fintype.prod_ite_zero,prod_const_one,hj,true_and]
    simp_rw [he] at hc
    rw [ite_eq_left hj,hc,mul_assoc,← pow_add,show n-i.val+(i.val-j) = n-j by omega]
  · simp [hj]

end Selberg.Induction.PadicModel
