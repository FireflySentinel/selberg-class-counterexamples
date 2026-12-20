module

public import SelbergOrthogonality.Automorphic.HC.Congr
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

variable {R : Type*} [Ring R] {n : ℕ}

def opath (e : Fin n → Fin n → R) : ∀ m, Fin n → (Fin m → Fin n) → Fin n → R
  | 0, a, _, q => e a q
  | m + 1, a, t, q => e a (t 0) * opath e m (t 0) (Fin.tail t) q

theorem sum_opath (e : Fin n → Fin n → R) :
    ∀ m (a q : Fin n), ∑ t : Fin m → Fin n, opath e m a t q = pw e univ (m + 1) a q
  | 0, a, q => by simp [opath, pw_succ, pw_zero]
  | m + 1, a, q => by
    rw [pw_succ, ← (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n)
      (fun p => opath e (m + 1) a (Fin.cons p.1 p.2) q) (fun t => opath e (m + 1) a t q)
      (fun _ => rfl)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [opath, Fin.cons_zero, Fin.tail_cons]
    rw [← Finset.mul_sum, sum_opath e m b q]

def gpath (e : Fin n → Fin n → R) (m : ℕ) (i : Fin (m + 1) → Fin n) (q : Fin n) : R :=
  (List.ofFn fun r : Fin (m + 1) =>
    e (i r) (if h : (r : ℕ) + 1 < m + 1 then i ⟨r + 1, h⟩ else q)).prod

theorem gpath_succ (e : Fin n → Fin n → R) (m : ℕ) (i : Fin (m + 2) → Fin n) (q : Fin n) :
    gpath e (m + 1) i q = e (i 0) (i 1) * gpath e m (Fin.tail i) q := by
  unfold gpath
  rw [List.ofFn_succ, List.prod_cons]
  congr 1
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  simp only [Fin.tail]
  congr 1
  by_cases h : (r : ℕ) + 1 < m + 1
  · rw [dite_eq_left (show (r.succ : ℕ) + 1 < m + 1 + 1 by simp; omega), dite_eq_left h]
    congr 1
  · rw [dite_eq_right (show ¬ (r.succ : ℕ) + 1 < m + 1 + 1 by simp; omega), dite_eq_right h]

theorem gpath_eq (e : Fin n → Fin n → R) :
    ∀ m (a : Fin n) (t : Fin m → Fin n) (q : Fin n), gpath e m (Fin.cons a t) q = opath e m a t q
  | 0, a, t, q => by simp [gpath, opath]
  | m + 1, a, t, q => by
    rw [gpath_succ, opath, ← gpath_eq e m (t 0) (Fin.tail t) q, Fin.cons_self_tail, Fin.tail_cons]
    rfl

def cterm (e : Fin n → Fin n → R) (k : ℕ) (i : Fin k → Fin n) : R :=
  (List.ofFn fun r : Fin k => e (i r) (i (finRotate k r))).prod

theorem cterm_eq (e : Fin n → Fin n → R) (m : ℕ) (i : Fin (m + 1) → Fin n) :
    cterm e (m + 1) i = gpath e m i (i 0) := by
  unfold cterm gpath
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  congr 1
  by_cases h : (r : ℕ) + 1 < m + 1
  · rw [dite_eq_left h]
    congr 1
    ext
    rw [coe_finRotate_of_ne_last (by intro h'; rw [h'] at h; simp at h)]
  · rw [dite_eq_right h]
    have : r = Fin.last m := by ext; simp; omega
    rw [this, finRotate_last]

theorem gtr_eq_sum_cterm (e : Fin n → Fin n → R) (m : ℕ) :
    gtr e univ (m + 1) = ∑ i : Fin (m + 1) → Fin n, cterm e (m + 1) i := by
  rw [← (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n)
      (fun p => cterm e (m + 1) (Fin.cons p.1 p.2)) _ (fun _ => rfl)), Fintype.sum_prod_type, gtr]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [cterm_eq, Fin.cons_zero, gpath_eq]
  rw [sum_opath]

theorem pw_shift (e : Fin n → Fin n → R) (S : Finset (Fin n)) (c : R)
    (hc : ∀ i j, Commute c (e i j)) :
    ∀ r, ∀ i ∈ S, ∀ j, pw (shiftE e c) S r i j =
      ∑ m ∈ range (r + 1), ((r.choose m : ℕ) : R) * c ^ (r - m) * pw e S m i j
  | 0, i, _, j => by simp [pw_zero]
  | r + 1, i, hi, j => by
    have hA : ∀ (k p : ℕ) (l : Fin n) (x : R),
        e i l * ((k : R) * c ^ p * x) = (k : R) * c ^ p * (e i l * x) := by
      intro k p l x
      rw [← mul_assoc, ← ((Nat.cast_commute k (e i l)).mul_left ((hc i l).pow_left p)).eq,
        mul_assoc]
    have hc1 : ∀ (k p : ℕ) (x : R), c * ((k : R) * c ^ p * x) = (k : R) * c ^ (p + 1) * x := by
      intro k p x
      rw [← mul_assoc, ← mul_assoc, ← (Nat.cast_commute k c).eq, mul_assoc (k : R) c, ← pow_succ']
    have h1 : ∑ l ∈ S, shiftE e c i l * pw (shiftE e c) S r l j =
        ∑ l ∈ S, e i l * pw (shiftE e c) S r l j + c * pw (shiftE e c) S r i j := by
      simp only [shiftE, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        ite_eq_left hi]
    rw [pw_succ, h1, Finset.sum_congr rfl fun l hl => by rw [pw_shift e S c hc r l hl j],
      pw_shift e S c hc r i hi j]
    simp only [Finset.mul_sum, hA, hc1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← pw_succ]
    rw [Finset.sum_range_succ' _ (r + 1),
      Finset.sum_range_succ' (fun m => ((r.choose m : ℕ) : R) * c ^ (r - m + 1) * pw e S m i j) r]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right, Nat.succ_sub_succ, Nat.sub_zero]
    rw [Finset.sum_range_succ (fun m => ((r.choose (m + 1) : ℕ) : R) * c ^ (r - m) *
      pw e S (m + 1) i j) r, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    have h2 : ∑ m ∈ range r, ((r.choose (m + 1) : ℕ) : R) * c ^ (r - (m + 1) + 1) *
        pw e S (m + 1) i j = ∑ m ∈ range r, ((r.choose (m + 1) : ℕ) : R) * c ^ (r - m) *
        pw e S (m + 1) i j := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [show r - (m + 1) + 1 = r - m by simp at hm; omega]
    rw [h2]
    abel

theorem gtr_shift (e : Fin n → Fin n → R) (S : Finset (Fin n)) (c : R)
    (hc : ∀ i j, Commute c (e i j)) (k : ℕ) :
    gtr (shiftE e c) S k = ∑ m ∈ range (k + 1), ((k.choose m : ℕ) : R) * c ^ (k - m) * gtr e S m := by
  unfold gtr
  rw [Finset.sum_congr rfl fun i hi => pw_shift e S c hc k i hi i, Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem shiftE_shiftE (e : Fin n → Fin n → R) (c : R) : shiftE (shiftE e c) (-c) = e := by
  funext i j
  unfold shiftE
  split_ifs <;> simp

theorem map_pw {R' : Type*} [Ring R'] (f : R →+* R') (e : Fin n → Fin n → R) (S : Finset (Fin n)) :
    ∀ r i j, f (pw e S r i j) = pw (fun i j => f (e i j)) S r i j
  | 0, i, j => by simp only [pw_zero]; split_ifs <;> simp
  | r + 1, i, j => by simp only [pw_succ, map_sum, map_mul, map_pw f e S r]

theorem map_gtr {R' : Type*} [Ring R'] (f : R →+* R') (e : Fin n → Fin n → R) (S : Finset (Fin n))
    (r : ℕ) : f (gtr e S r) = gtr (fun i j => f (e i j)) S r := by
  simp only [gtr, map_sum, map_pw]

theorem map_shiftE {R' : Type*} [Ring R'] (f : R →+* R') (e : Fin n → Fin n → R) (c : R) :
    (fun i j => f (shiftE e c i j)) = shiftE (fun i j => f (e i j)) (f c) := by
  funext i j
  simp only [shiftE, map_add]
  split_ifs <;> simp

end Selberg.Automorphic.HC
