module

public import SelbergOrthogonality.Automorphic.HC.Congr
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

variable {R : Type*} [Ring R] {n : ℕ}

structure BorJ (e : Fin n → Fin n → R) (J : AddSubgroup R) : Prop where
  n_left : ∀ i j : Fin n, i < j → ∀ x, e i j * x ∈ J
  right : ∀ x ∈ J, ∀ y, x * y ∈ J
  b_left : ∀ i j : Fin n, i ≤ j → ∀ x ∈ J, e i j * x ∈ J

def borD (e : Fin n → Fin n → R) : ℕ → Fin n → R
  | 0, _ => 1
  | r + 1, i => (e i i + ((i : ℕ) : R)) * borD e r i - ∑ u ∈ Iio i, borD e r u

def borH (e : Fin n → Fin n → R) (r : ℕ) : R := ∑ i, borD e r i

variable {e : Fin n → Fin n → R} {J : AddSubgroup R}

theorem BorJ.pw_lt (he : GlRel e) (hJ : BorJ e J) : ∀ r, ∀ u i : Fin n, u < i → pw e univ r u i ∈ J
  | 0, u, i, h => by rw [pw_zero, ite_eq_right h.ne]; exact J.zero_mem
  | r + 1, u, i, h => by
    rw [pw_succ]
    refine sum_mem fun v _ => ?_
    rcases lt_trichotomy v u with hv | rfl | hv
    · have hc := comm_pw he univ (p := u) (q := v) (by simp) r v i
      rw [ite_eq_left rfl, ite_eq_right h.ne, sub_zero] at hc
      have : e u v * pw e univ r v i = pw e univ r v i * e u v + pw e univ r u i := by
        rw [← hc]; abel
      rw [this]
      exact J.add_mem (hJ.right _ (hJ.pw_lt he r v i (hv.trans h)) _) (hJ.pw_lt he r u i h)
    · exact hJ.b_left v v le_rfl _ (hJ.pw_lt he r v i h)
    · exact hJ.n_left u v hv _

theorem BorJ.natCast_mul (hJ : BorJ e J) (m : ℕ) {x : R} (hx : x ∈ J) : (m : R) * x ∈ J := by
  let _ := hJ
  rw [← nsmul_eq_mul]; exact nsmul_mem hx m

theorem BorJ.pw_diag (he : GlRel e) (hJ : BorJ e J) : ∀ r, ∀ i : Fin n, pw e univ r i i - borD e r i ∈ J
  | 0, i => by simp [pw_zero, borD, J.zero_mem]
  | r + 1, i => by
    set f : Fin n → R := fun v =>
      if v < i then pw e univ r i i - pw e univ r v v else if v = i then e i i * pw e univ r i i else 0
      with hf
    have hterm : ∀ v, e i v * pw e univ r v i - f v ∈ J := by
      intro v
      rcases lt_trichotomy v i with hv | rfl | hv
      · have hc := comm_pw he univ (p := i) (q := v) (by simp) r v i
        rw [ite_eq_left rfl, ite_eq_left rfl] at hc
        simp only [hf, ite_eq_left hv]
        rw [← hc, sub_sub_cancel]
        exact hJ.right _ (hJ.pw_lt he r v i hv) _
      · simp only [hf, lt_irrefl, ite_false, ite_true, sub_self]
        exact J.zero_mem
      · simp only [hf, ite_eq_right (not_lt.mpr hv.le), ite_eq_right hv.ne', sub_zero]
        exact hJ.n_left i v hv _
    have hsum : ∑ v, f v = ((i : ℕ) : R) * pw e univ r i i - ∑ v ∈ Iio i, pw e univ r v v +
        e i i * pw e univ r i i := by
      have h1 : ∑ v, f v = ∑ v ∈ Iio i, (pw e univ r i i - pw e univ r v v) +
          ∑ v ∈ (Iio i)ᶜ, (if v = i then e i i * pw e univ r i i else 0) := by
        rw [← Finset.sum_add_sum_compl (Iio i) f]
        congr 1
        · exact Finset.sum_congr rfl fun v hv => by simp [hf, Finset.mem_Iio.mp hv]
        · exact Finset.sum_congr rfl fun v hv => by
            simp [hf, not_lt.mpr (le_of_not_gt (fun h => (Finset.mem_compl.mp hv) (Finset.mem_Iio.mpr h)))]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_Iio, Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_compl.mpr (by simp)), nsmul_eq_mul]
    have hdiff : pw e univ (r + 1) i i - borD e (r + 1) i =
        (∑ v, (e i v * pw e univ r v i - f v)) +
          (e i i * (pw e univ r i i - borD e r i) + ((i : ℕ) : R) * (pw e univ r i i - borD e r i) -
            ∑ v ∈ Iio i, (pw e univ r v v - borD e r v)) := by
      rw [Finset.sum_sub_distrib, hsum, pw_succ, borD, Finset.sum_sub_distrib]
      noncomm_ring
    rw [hdiff]
    refine J.add_mem (sum_mem fun v _ => hterm v) (J.sub_mem (J.add_mem ?_ ?_) ?_)
    · exact hJ.b_left i i le_rfl _ (hJ.pw_diag he r i)
    · exact hJ.natCast_mul _ (hJ.pw_diag he r i)
    · exact sum_mem fun v _ => hJ.pw_diag he r v

theorem BorJ.gtr_congr (he : GlRel e) (hJ : BorJ e J) (r : ℕ) : gtr e univ r - borH e r ∈ J := by
  unfold gtr borH
  rw [← Finset.sum_sub_distrib]
  exact sum_mem fun i _ => hJ.pw_diag he r i

end Selberg.Automorphic.HC
