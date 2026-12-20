module

public import SelbergOrthogonality.Automorphic.HC.GlRel
public import Mathlib.Algebra.Group.Submonoid.BigOperators

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] [Fintype ι]

structure ParJ (e : ι → ι → R) (L : Finset ι) (J : AddSubgroup R) : Prop where
  n_left : ∀ i ∈ L, ∀ j ∉ L, ∀ x, e i j * x ∈ J
  right : ∀ x ∈ J, ∀ y, x * y ∈ J
  m_left : ∀ i j, (i ∈ L ↔ j ∈ L) → ∀ x ∈ J, e i j * x ∈ J

def shiftE (e : ι → ι → R) (c : R) : ι → ι → R := fun i j => e i j + if i = j then c else 0

theorem glRel_shiftE {e : ι → ι → R} (he : GlRel e) (c : ℕ) : GlRel (shiftE e (c : R)) := by
  let _ := ‹Fintype ι›
  intro i j k l
  have hc : ∀ (x : R) (P : Prop) [Decidable P], Commute x (if P then (c : R) else 0) := by
    intro x P _
    split_ifs
    · exact (Nat.cast_commute c x).symm
    · exact Commute.zero_right x
  simp only [shiftE]
  have h1 : (e i j + (if i = j then (c : R) else 0)) * (e k l + if k = l then (c : R) else 0) -
      (e k l + (if k = l then (c : R) else 0)) * (e i j + if i = j then (c : R) else 0) =
      e i j * e k l - e k l * e i j := by
    have a1 := (hc (e i j) (k = l)).eq
    have a2 := (hc (e k l) (i = j)).eq
    have a3 := (hc (if i = j then (c : R) else 0) (k = l)).eq
    calc _ = (e i j * e k l - e k l * e i j) +
          (e i j * (if k = l then (c : R) else 0) - (if k = l then (c : R) else 0) * e i j) +
          ((if i = j then (c : R) else 0) * e k l - e k l * (if i = j then (c : R) else 0)) +
          ((if i = j then (c : R) else 0) * (if k = l then (c : R) else 0) -
            (if k = l then (c : R) else 0) * (if i = j then (c : R) else 0)) := by noncomm_ring
      _ = _ := by rw [a1, a2, a3]; abel
  rw [h1, he i j k l]
  by_cases hjk : j = k <;> by_cases hli : l = i
  · subst hjk hli; simp
  · simp [hjk, hli, Ne.symm hli]
  · simp [hjk, hli, Ne.symm hjk]
  · simp [hjk, hli]

variable {e : ι → ι → R} {L : Finset ι} {J : AddSubgroup R}

theorem ParJ.pw_off (hJ : ParJ e L J) : ∀ r, ∀ l ∈ L, ∀ j ∉ L, pw e univ r l j ∈ J
  | 0, l, hl, j, hj => by
    rw [pw_zero, ite_eq_right (by rintro rfl; exact hj hl)]; exact J.zero_mem
  | r + 1, l, hl, j, hj => by
    rw [pw_succ]
    refine sum_mem fun u _ => ?_
    by_cases hu : u ∈ L
    · exact hJ.m_left l u (iff_of_true hl hu) _ (hJ.pw_off r u hu j hj)
    · exact hJ.n_left l hl u hu _

theorem ParJ.pw_L (hJ : ParJ e L J) : ∀ r, ∀ i ∈ L, ∀ j ∈ L, pw e univ r i j - pw e L r i j ∈ J
  | 0, i, _, j, _ => by simp [pw_zero, J.zero_mem]
  | r + 1, i, hi, j, hj => by
    rw [pw_succ, pw_succ, ← Finset.sum_add_sum_compl L]
    have e1 : ∑ u ∈ L, e i u * pw e univ r u j + ∑ u ∈ Lᶜ, e i u * pw e univ r u j -
        ∑ u ∈ L, e i u * pw e L r u j =
        ∑ u ∈ L, e i u * (pw e univ r u j - pw e L r u j) + ∑ u ∈ Lᶜ, e i u * pw e univ r u j := by
      simp only [mul_sub, Finset.sum_sub_distrib]; abel
    rw [e1]
    refine J.add_mem (sum_mem fun u hu => ?_) (sum_mem fun u hu => ?_)
    · exact hJ.m_left i u (iff_of_true hi hu) _ (hJ.pw_L r u hu j hj)
    · exact hJ.n_left i hi u (Finset.mem_compl.mp hu) _

def tailT (e : ι → ι → R) (L : Finset ι) (r : ℕ) (i j : ι) : R :=
  pw (shiftE e (L.card : R)) Lᶜ r i j -
    ∑ k ∈ range r, gtr e L k * pw (shiftE e (L.card : R)) Lᶜ (r - 1 - k) i j

theorem ParJ.pw_R (he : GlRel e) (hJ : ParJ e L J) :
    ∀ r, ∀ i ∉ L, ∀ j ∉ L, pw e univ r i j - tailT e L r i j ∈ J
  | 0, i, _, j, _ => by simp [tailT, pw_zero, J.zero_mem]
  | r + 1, i, hi, j, hj => by
    have hcomm : ∀ k, ∀ u ∉ L, ∀ v ∉ L, Commute (gtr e L k) (shiftE e (L.card : R) u v) := by
      intro k u hu v hv
      refine Commute.add_right ?_ ?_
      · exact (commute_e_gtr he L (iff_of_false hu hv) k).symm
      · split_ifs
        · exact (Nat.cast_commute _ _).symm
        · exact Commute.zero_right _
    have hA : ∑ u ∈ Lᶜ, shiftE e (L.card : R) i u * tailT e L r u j =
        pw (shiftE e (L.card : R)) Lᶜ (r + 1) i j -
          ∑ k ∈ range r, gtr e L k * pw (shiftE e (L.card : R)) Lᶜ (r - k) i j := by
      simp only [tailT, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [pw_succ, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show r - k = (r - 1 - k) + 1 by have := Finset.mem_range.mp hk; omega, pw_succ,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← mul_assoc, ← mul_assoc, (hcomm k i hi u (Finset.mem_compl.mp hu)).eq]
    have hS : ∑ u ∈ Lᶜ, shiftE e (L.card : R) i u * tailT e L r u j =
        ∑ u ∈ Lᶜ, e i u * tailT e L r u j + (L.card : R) * tailT e L r i j := by
      simp only [shiftE, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_compl.mpr hi, ite_true]
    have hstep : tailT e L (r + 1) i j =
        ∑ u ∈ Lᶜ, e i u * tailT e L r u j + (L.card : R) * tailT e L r i j -
          (if i = j then gtr e L r else 0) := by
      rw [← hS, hA]
      unfold tailT
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pw_zero]
      split_ifs <;> simp only [mul_one, mul_zero, add_zero, sub_zero, sub_add_eq_sub_sub]
    rw [hstep, pw_succ, ← Finset.sum_add_sum_compl L]
    have hL : ∀ u ∈ L, e i u * pw e univ r u j =
        pw e univ r u j * e i u + (pw e univ r i j - if i = j then pw e univ r u u else 0) := by
      intro u _
      have := comm_pw he univ (p := i) (q := u) (by simp) r u j
      rw [ite_eq_left rfl] at this
      rw [← this]; abel
    rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const]
    have hA : ∑ u ∈ L, pw e univ r u j * e i u ∈ J :=
      sum_mem fun u hu => hJ.right _ (hJ.pw_off r u hu j hj) _
    have hB : (∑ u ∈ L, pw e univ r u u) - gtr e L r ∈ J := by
      unfold gtr
      rw [← Finset.sum_sub_distrib]
      exact sum_mem fun u hu => hJ.pw_L r u hu u hu
    have hC : ∑ u ∈ Lᶜ, e i u * pw e univ r u j - ∑ u ∈ Lᶜ, e i u * tailT e L r u j ∈ J := by
      rw [← Finset.sum_sub_distrib]
      refine sum_mem fun u hu => ?_
      rw [← mul_sub]
      exact hJ.m_left i u (iff_of_false hi (Finset.mem_compl.mp hu)) _
        (hJ.pw_R he r u (Finset.mem_compl.mp hu) j hj)
    have hD : L.card • (pw e univ r i j - tailT e L r i j) ∈ J :=
      nsmul_mem (hJ.pw_R he r i hi j hj) _
    have key : ∀ X : R, X = ∑ u ∈ L, pw e univ r u j * e i u +
        L.card • (pw e univ r i j - tailT e L r i j) +
        (∑ u ∈ Lᶜ, e i u * pw e univ r u j - ∑ u ∈ Lᶜ, e i u * tailT e L r u j) -
        (if i = j then (∑ u ∈ L, pw e univ r u u) - gtr e L r else 0) → X ∈ J := by
      rintro X rfl
      refine J.sub_mem (J.add_mem (J.add_mem hA hD) hC) ?_
      split_ifs
      · exact hB
      · exact J.zero_mem
    apply key
    by_cases hij : i = j <;>
      simp only [hij, ite_true, ite_false, Finset.sum_const_zero, sub_zero, nsmul_eq_mul, mul_sub] <;>
      abel

def parMu (e : ι → ι → R) (L : Finset ι) (r : ℕ) : R :=
  gtr e L r + gtr (shiftE e (L.card : R)) Lᶜ r -
    ∑ k ∈ range r, gtr e L k * gtr (shiftE e (L.card : R)) Lᶜ (r - 1 - k)

theorem ParJ.gtr_congr (he : GlRel e) (hJ : ParJ e L J) (r : ℕ) :
    gtr e univ r - parMu e L r ∈ J := by
  have e1 : gtr e univ r - parMu e L r =
      ∑ i ∈ L, (pw e univ r i i - pw e L r i i) + ∑ i ∈ Lᶜ, (pw e univ r i i - tailT e L r i i) := by
    simp only [gtr, parMu, tailT, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← Finset.sum_add_sum_compl L (fun i => pw e univ r i i), Finset.sum_comm (s := Lᶜ)]
    abel
  rw [e1]
  exact J.add_mem (sum_mem fun i hi => hJ.pw_L r i hi i hi)
    (sum_mem fun i hi => hJ.pw_R he r i (Finset.mem_compl.mp hi) i
      (Finset.mem_compl.mp hi))

end Selberg.Automorphic.HC
