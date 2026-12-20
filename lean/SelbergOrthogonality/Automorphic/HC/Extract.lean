module

public import SelbergOrthogonality.Automorphic.HC.Sym

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped ContDiff

namespace Selberg.Automorphic.HC

variable {n : ℕ}

theorem pdW_perm {w w' : List (Fin n × Fin n)} (h : w.Perm w') (p : Pol n) :
    pdW w p = pdW w' p := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [pdW_cons, pdW_cons, ih]
  | swap x y l => simp only [pdW_cons]; exact pderiv_comm _ _ _
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem pdW_monomial (α : Fin n × Fin n →₀ ℕ) (a : ℚ) : ∀ w : List (Fin n × Fin n),
    pdW w (monomial α a) = monomial (α - Multiset.toFinsupp (w : Multiset _))
      (a * ∏ v, ((α v).descFactorial ((w : Multiset _).count v) : ℚ))
  | [] => by simp [pdW_nil]
  | v :: w => by
    rw [pdW_cons, pdW_monomial α a w, pderiv_monomial, ← Multiset.cons_coe]
    have key : ∀ u, ((α u).descFactorial ((v ::ₘ (w : Multiset _)).count u) : ℚ) =
        (α u).descFactorial ((w : Multiset _).count u) *
          (if u = v then ((α v - (w : Multiset _).count v : ℕ) : ℚ) else 1) := by
      intro u
      by_cases h : u = v
      · subst h
        rw [Multiset.count_cons_self, Nat.descFactorial_succ, ite_eq_left rfl, Nat.cast_mul]
        ring
      · rw [Multiset.count_cons, ite_eq_right h, add_zero, ite_eq_right h, mul_one]
    have hs : α - Multiset.toFinsupp (w : Multiset _) - Finsupp.single v 1 =
        α - Multiset.toFinsupp (v ::ₘ (w : Multiset _)) := by
      ext u
      by_cases h : u = v
      · subst h
        simp [Multiset.toFinsupp_apply]
        omega
      · simp [Multiset.toFinsupp_apply, h, Ne.symm h]
    have hc : a * (∏ u, ((α u).descFactorial ((w : Multiset _).count u) : ℚ)) *
        (((α - Multiset.toFinsupp (w : Multiset (Fin n × Fin n))) v : ℕ) : ℚ) =
        a * ∏ u, ((α u).descFactorial ((v ::ₘ (w : Multiset _)).count u) : ℚ) := by
      rw [Finset.prod_congr rfl fun u _ => key u, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        ite_eq_left (Finset.mem_univ v), Finsupp.tsub_apply, Multiset.toFinsupp_apply, mul_assoc]
    rw [hs, hc]

theorem coeffs_zero (S : Finset (Multiset (Fin n × Fin n))) (g : Multiset (Fin n × Fin n) → Pol n)
    (h : ∀ p, ∑ β ∈ S, g β * pdW β.toList p = 0) : ∀ β ∈ S, g β = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨β, hβ, hβ0, hmin⟩ : ∃ β ∈ S, g β ≠ 0 ∧
      ∀ γ ∈ S, g γ ≠ 0 → Multiset.card β ≤ Multiset.card γ := by
    have hT : (S.filter fun β => g β ≠ 0).Nonempty := by
      obtain ⟨β, hβ, h0⟩ := hne
      exact ⟨β, mem_filter.mpr ⟨hβ, h0⟩⟩
    obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image _ (fun β => Multiset.card β) hT
    exact ⟨β, (mem_filter.mp hβ).1, (mem_filter.mp hβ).2,
      fun γ hγ h0 => hmin γ (mem_filter.mpr ⟨hγ, h0⟩)⟩
  have hp := h (monomial (Multiset.toFinsupp β) 1)
  rw [Finset.sum_eq_single β] at hp
  · rw [pdW_monomial, Multiset.coe_toList, tsub_self, one_mul, ← C_apply, mul_eq_zero,
      C_eq_zero] at hp
    rcases hp with hp | hp
    · exact hβ0 hp
    · rw [Finset.prod_eq_zero_iff] at hp
      obtain ⟨v, _, hv⟩ := hp
      rw [Multiset.toFinsupp_apply, Nat.descFactorial_self] at hv
      exact Nat.factorial_ne_zero _ (by exact_mod_cast hv)
  · intro γ hγ hne'
    by_cases h0 : g γ = 0
    · rw [h0, zero_mul]
    · rw [pdW_monomial, one_mul]
      have hle : ¬ γ ≤ β := fun hle => by
        have h1 := Multiset.card_lt_card (lt_of_le_of_ne hle hne')
        have h2 := hmin γ hγ h0
        omega
      rw [Multiset.le_iff_count] at hle
      push Not at hle
      obtain ⟨v, hv⟩ := hle
      rw [Finset.prod_eq_zero (Finset.mem_univ v), monomial_zero, mul_zero]
      rw [Multiset.toFinsupp_apply, Multiset.coe_toList]
      exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr hv
  · intro h'; exact absurd hβ h'

abbrev msw (w : List (Fin n × Fin n)) : Multiset (Fin n × Fin n) := w

def grp (O : Op n) (β : Multiset (Fin n × Fin n)) : Pol n :=
  ∑ w ∈ O.support with msw w = β, O w

theorem coe_toList_eq {w : List (Fin n × Fin n)} {β : Multiset (Fin n × Fin n)}
    (h : msw w = β) : w.Perm β.toList := by
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← h]

theorem actP_grp (O : Op n) (p : Pol n) :
    actP O p = ∑ β ∈ O.support.image msw, grp O β * pdW β.toList p := by
  unfold actP grp Finsupp.sum
  rw [← Finset.sum_fiberwise_of_maps_to (g := msw)
    (t := O.support.image _) (fun w hw => Finset.mem_image_of_mem _ hw)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only
  rw [pdW_perm (coe_toList_eq (Finset.mem_filter.mp hw).2)]

variable {U : Set (Mat n)}

theorem act_grp (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) (O : Op n) {y : Mat n}
    (hy : y ∈ U) : act O F y = ∑ β ∈ O.support.image msw,
      ev (grp O β) y * dW β.toList F y := by
  unfold act grp Finsupp.sum
  rw [← Finset.sum_fiberwise_of_maps_to (g := msw)
    (t := O.support.image _) (fun w hw => Finset.mem_image_of_mem _ hw)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [show ev (∑ w ∈ O.support with msw w = β, O w) y =
    ∑ w ∈ O.support with msw w = β, ev (O w) y by simp [ev, map_sum], Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only
  rw [dW_perm hU hF (coe_toList_eq (Finset.mem_filter.mp hw).2) y hy]

theorem act_eq_zero (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) (O : Op n)
    (hO : ∀ p, actP O p = 0) : ∀ y ∈ U, act O F y = 0 := by
  intro y hy
  have hg := coeffs_zero _ (grp O) (fun p => (actP_grp O p).symm.trans (hO p))
  rw [act_grp hU hF O hy]
  exact Finset.sum_eq_zero fun β hβ => by rw [hg β hβ, ev_zero]; simp

end Selberg.Automorphic.HC
