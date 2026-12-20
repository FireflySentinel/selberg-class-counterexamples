module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι]

def GlRel (e : ι → ι → R) : Prop :=
  ∀ i j k l, e i j * e k l - e k l * e i j = (if j = k then e i l else 0) - (if l = i then e k j else 0)

def pw (e : ι → ι → R) (S : Finset ι) : ℕ → ι → ι → R
  | 0, i, j => if i = j then 1 else 0
  | r + 1, i, j => ∑ l ∈ S, e i l * pw e S r l j

def gtr (e : ι → ι → R) (S : Finset ι) (r : ℕ) : R := ∑ i ∈ S, pw e S r i i

theorem pw_zero (e : ι → ι → R) (S : Finset ι) (i j : ι) :
    pw e S 0 i j = if i = j then 1 else 0 := rfl

theorem pw_succ (e : ι → ι → R) (S : Finset ι) (r : ℕ) (i j : ι) :
    pw e S (r + 1) i j = ∑ l ∈ S, e i l * pw e S r l j := rfl

theorem gtr_zero (e : ι → ι → R) (S : Finset ι) : gtr e S 0 = S.card := by
  simp [gtr, pw_zero]

theorem comm_pw {e : ι → ι → R} (he : GlRel e) (S : Finset ι) {p q : ι} (hpq : p ∈ S ↔ q ∈ S) :
    ∀ r s t, e p q * pw e S r s t - pw e S r s t * e p q =
      (if q = s then pw e S r p t else 0) - (if p = t then pw e S r s q else 0)
  | 0, s, t => by
    simp only [pw_zero]
    split_ifs <;> subst_vars <;> simp_all
  | r + 1, s, t => by
    simp only [pw_succ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have key : ∀ u, e p q * (e s u * pw e S r u t) - e s u * pw e S r u t * e p q =
        (if q = s then e p u else 0) * pw e S r u t - (if u = p then e s q else 0) * pw e S r u t +
          (e s u * (if q = u then pw e S r p t else 0) - e s u * (if p = t then pw e S r u q else 0)) := by
      intro u
      have h1 := he p q s u
      have h2 := comm_pw he S hpq r u t
      calc e p q * (e s u * pw e S r u t) - e s u * pw e S r u t * e p q
          = (e p q * e s u - e s u * e p q) * pw e S r u t +
              e s u * (e p q * pw e S r u t - pw e S r u t * e p q) := by noncomm_ring
        _ = _ := by rw [h1, h2]; noncomm_ring
    simp_rw [key]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ u ∈ S, (if q = s then e p u else 0) * pw e S r u t =
        if q = s then ∑ u ∈ S, e p u * pw e S r u t else 0 := by
      split_ifs <;> simp
    have e2 : ∑ u ∈ S, (if u = p then e s q else 0) * pw e S r u t =
        if p ∈ S then e s q * pw e S r p t else 0 := by
      simp [ite_mul, Finset.sum_ite_eq']
    have e3 : ∑ u ∈ S, e s u * (if q = u then pw e S r p t else 0) =
        if q ∈ S then e s q * pw e S r p t else 0 := by
      simp [mul_ite, Finset.sum_ite_eq]
    have e4 : ∑ u ∈ S, e s u * (if p = t then pw e S r u q else 0) =
        if p = t then ∑ u ∈ S, e s u * pw e S r u q else 0 := by
      split_ifs <;> simp
    rw [e1, e2, e3, e4]
    by_cases hp : p ∈ S
    · simp only [hp, hpq.mp hp, ite_true]; abel
    · simp only [hp, (not_congr hpq).mp hp, ite_false]; abel

theorem commute_e_gtr {e : ι → ι → R} (he : GlRel e) (S : Finset ι) {p q : ι} (hpq : p ∈ S ↔ q ∈ S)
    (r : ℕ) : Commute (e p q) (gtr e S r) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  unfold gtr
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [comm_pw he S hpq r]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq]
  by_cases hp : p ∈ S
  · simp only [hp, hpq.mp hp, ite_true, sub_self]
  · simp only [hp, (not_congr hpq).mp hp, ite_false, sub_self]

end Selberg.Automorphic.HC
