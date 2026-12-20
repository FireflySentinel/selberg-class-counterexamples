module

public import SelbergOrthogonality.Automorphic.Reduce.Words
public import SelbergOrthogonality.Automorphic.Cusp.Calculus

@[expose] public section

noncomputable section

open Finset Matrix

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce

variable {n : ℕ}

def Dop (c : ℂ) (a b : Fin n) (ψ : Fn n) : Fn n :=
  lieDeriv (single a b (1 : ℝ)) ψ + (if a = b then c else 0) • ψ

def opw (c : ℂ) : ℕ → Fin n → Fin n → Fn n → Fn n
  | 0, a, b, ψ => if a = b then ψ else 0
  | r + 1, a, b, ψ => ∑ l, Dop c a l (opw c r l b ψ)

theorem realSmooth_Dop {ψ : Fn n} (hψ : RealSmooth ψ) (c : ℂ) (a b : Fin n) :
    RealSmooth (Dop c a b ψ) :=
  (hψ.lieDerivSmooth _).add (hψ.smul _)

theorem realSmooth_opw {ψ : Fn n} (hψ : RealSmooth ψ) (c : ℂ) :
    ∀ r (a b : Fin n), RealSmooth (opw c r a b ψ)
  | 0, a, b => by
    simp only [opw]
    split_ifs
    · exact hψ
    · exact realSmooth_zero
  | r + 1, a, b => realSmooth_sum _ fun l _ => realSmooth_Dop (realSmooth_opw hψ c r l b) c a l

theorem Dop_sum (c : ℂ) (a b : Fin n) {ι : Type*} (s : Finset ι) {F : ι → Fn n}
    (hF : ∀ i ∈ s, RealSmooth (F i)) : Dop c a b (∑ i ∈ s, F i) = ∑ i ∈ s, Dop c a b (F i) := by
  simp only [Dop, lieDeriv_sum _ s hF, smul_sum, sum_add_distrib]

theorem Dop_smul (c : ℂ) (a b : Fin n) (x : ℂ) (ψ : Fn n) :
    Dop c a b (x • ψ) = x • Dop c a b ψ := by
  simp only [Dop, Cusp.lieDeriv_smul, smul_add, smul_comm x]

theorem sum_Dop (c : ℂ) (a : Fin n) (Y : Fin n → Fn n) :
    ∑ l, Dop c a l (Y l) = ∑ l, Dop 0 a l (Y l) + c • Y a := by
  simp only [Dop, ite_smul, zero_smul, ite_self, add_zero, sum_add_distrib, sum_ite_eq,
    mem_univ, ↓reduceIte]

theorem pascal {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℂ) (v : ℕ → M) (r : ℕ) :
    ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r - m)) • (v (m + 1) + c • v m) =
      ∑ m ∈ range (r + 2), (((r + 1).choose m : ℂ) * c ^ (r + 1 - m)) • v m := by
  have h1 : ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r - m)) • (c • v m) =
      ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r + 1 - m)) • v m := by
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [smul_smul, show r + 1 - m = (r - m) + 1 by omega, pow_succ]
    ring_nf
  have hb : ∀ m, (((r + 1).choose (m + 1) : ℂ) * c ^ (r + 1 - (m + 1))) =
      (r.choose m : ℂ) * c ^ (r - m) + (r.choose (m + 1) : ℂ) * c ^ (r - m) := by
    intro m
    rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, Nat.add_sub_add_right]
  have h3 : ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r + 1 - m)) • v m =
      ∑ m ∈ range (r + 1), ((r.choose (m + 1) : ℂ) * c ^ (r - m)) • v (m + 1) +
        c ^ (r + 1) • v 0 := by
    rw [sum_range_succ', sum_range_succ (fun m => ((r.choose (m + 1) : ℂ) * c ^ (r - m)) •
      v (m + 1)), Nat.choose_succ_self]
    simp [Nat.add_sub_add_right]
  rw [sum_range_succ' _ (r + 1)]
  simp only [smul_add, sum_add_distrib, h1, h3, hb, add_smul]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  abel

theorem opw_binom {ψ : Fn n} (hψ : RealSmooth ψ) (c : ℂ) :
    ∀ r (a b : Fin n), opw c r a b ψ =
      ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r - m)) • opw 0 m a b ψ
  | 0, a, b => by simp [opw]
  | r + 1, a, b => by
    have hs : ∀ (l : Fin n), ∀ m ∈ range (r + 1),
        RealSmooth (((r.choose m : ℂ) * c ^ (r - m)) • opw 0 m l b ψ) :=
      fun l m _ => (realSmooth_opw hψ 0 m l b).smul _
    calc opw c (r + 1) a b ψ = ∑ l, Dop c a l (opw c r l b ψ) := rfl
      _ = ∑ l, ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r - m)) •
            Dop c a l (opw 0 m l b ψ) := by
          refine sum_congr rfl fun l _ => ?_
          rw [opw_binom hψ c r l b, Dop_sum c a l _ (hs l)]
          simp only [Dop_smul]
      _ = ∑ m ∈ range (r + 1), ((r.choose m : ℂ) * c ^ (r - m)) •
            (opw 0 (m + 1) a b ψ + c • opw 0 m a b ψ) := by
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [← smul_sum, sum_Dop]
          rfl
      _ = _ := pascal c (fun m => opw 0 m a b ψ) r

def word (L : List (Fin n × Fin n)) (ψ : Fn n) : Fn n :=
  L.foldr (fun p acc => lieDeriv (single p.1 p.2 (1 : ℝ)) acc) ψ

theorem word_cons (p : Fin n × Fin n) (L : List (Fin n × Fin n)) (ψ : Fn n) :
    word (p :: L) ψ = lieDeriv (single p.1 p.2 (1 : ℝ)) (word L ψ) := rfl

theorem realSmooth_word {ψ : Fn n} (hψ : RealSmooth ψ) : ∀ L : List (Fin n × Fin n),
    RealSmooth (word L ψ)
  | [] => hψ
  | _ :: L => (realSmooth_word hψ L).lieDerivSmooth _

theorem foldr_map_word (L : List (Fin n × Fin n)) (ψ : Fn n) :
    (L.map fun p => lieDeriv (single p.1 p.2 (1 : ℝ))).foldr (fun D acc => D ∘ acc) id ψ =
      word L ψ := by
  induction L with
  | nil => rfl
  | cons p L ih => exact congrArg (lieDeriv (single p.1 p.2 (1 : ℝ))) ih

def pth {m : ℕ} (a : Fin n) (x : Fin m → Fin n) (b : Fin n) : List (Fin n × Fin n) :=
  List.ofFn fun r : Fin (m + 1) => ((Fin.cons a x : Fin (m + 1) → Fin n) r,
    (Fin.snoc x b : Fin (m + 1) → Fin n) r)

theorem pth_zero (a : Fin n) (x : Fin 0 → Fin n) (b : Fin n) : pth a x b = [(a, b)] := by
  simp only [pth, List.ofFn_succ, List.ofFn_zero]
  rfl

theorem pth_cons {m : ℕ} (a l : Fin n) (x : Fin m → Fin n) (b : Fin n) :
    pth a (Fin.cons l x : Fin (m + 1) → Fin n) b = (a, l) :: pth l x b := by
  unfold pth
  rw [List.ofFn_succ, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem opw_zero_succ {ψ : Fn n} (hψ : RealSmooth ψ) :
    ∀ (m : ℕ) (a b : Fin n), opw 0 (m + 1) a b ψ = ∑ x : Fin m → Fin n, word (pth a x b) ψ
  | 0, a, b => by
    have e : ∀ l, Dop 0 a l (opw 0 0 l b ψ) =
        if l = b then lieDeriv (single a b (1 : ℝ)) ψ else 0 := by
      intro l
      simp only [opw]
      split_ifs with h
      · subst h
        simp [Dop]
      · simp [Dop, Cusp.lieDeriv_zero]
    have hs : opw 0 (0 + 1) a b ψ = lieDeriv (single a b (1 : ℝ)) ψ := by
      show ∑ l, Dop 0 a l (opw 0 0 l b ψ) = _
      simp only [e, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hs, univ_unique, sum_singleton, pth_zero]
    rfl
  | m + 1, a, b => by
    have hs : ∀ (l : Fin n), ∀ x ∈ (univ : Finset (Fin m → Fin n)), RealSmooth (word (pth l x b) ψ) :=
      fun l x _ => realSmooth_word hψ _
    calc opw 0 (m + 1 + 1) a b ψ = ∑ l, Dop 0 a l (opw 0 (m + 1) l b ψ) := rfl
      _ = ∑ l, ∑ x : Fin m → Fin n, word (pth a (Fin.cons l x : Fin (m + 1) → Fin n) b) ψ := by
          refine sum_congr rfl fun l _ => ?_
          rw [opw_zero_succ hψ m l b, Dop_sum 0 a l _ (hs l)]
          refine sum_congr rfl fun x _ => ?_
          rw [pth_cons, word_cons]
          simp [Dop]
      _ = ∑ y : Fin (m + 1) → Fin n, word (pth a y b) ψ := by
          rw [← Fintype.sum_prod_type']
          exact (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp
            (fun y => word (pth a y b) ψ)

theorem rot_eq {m : ℕ} (a : Fin n) (x : Fin m → Fin n) (r : Fin (m + 1)) :
    (Fin.cons a x : Fin (m + 1) → Fin n) (finRotate (m + 1) r) =
      (Fin.snoc x a : Fin (m + 1) → Fin n) r := by
  induction r using Fin.lastCases with
  | last => simp
  | cast j =>
    have e : finRotate (m + 1) j.castSucc = j.succ := by
      rw [show j.castSucc = ⟨j, j.isLt.trans_le m.le_succ⟩ from rfl, finRotate_of_lt j.isLt]
      rfl
    rw [e, Fin.cons_succ, Fin.snoc_castSucc]

theorem casWord (k : ℕ) (i : Fin k → Fin n) (ψ : Fn n) :
    (List.ofFn fun r : Fin k => lieDeriv (single (i r) (i (finRotate k r)) (1 : ℝ))).foldr
      (fun D acc => D ∘ acc) id ψ = word (List.ofFn fun r => (i r, i (finRotate k r))) ψ := by
  rw [← foldr_map_word, List.map_ofFn]
  rfl

theorem casimir_eq_opw {ψ : Fn n} (hψ : RealSmooth ψ) (m : ℕ) :
    casimir (m + 1) ψ = ∑ a, opw 0 (m + 1) a a ψ := by
  simp only [opw_zero_succ hψ m]
  unfold casimir
  simp only [casWord]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  show word (List.ofFn fun r => ((Fin.cons a x : Fin (m + 1) → Fin n) r,
    (Fin.cons a x : Fin (m + 1) → Fin n) (finRotate (m + 1) r))) ψ = _
  unfold pth
  congr 2
  funext r
  rw [rot_eq]

def casZ (k : ℕ) (ψ : Fn n) : Fn n := if k = 0 then (n : ℂ) • ψ else casimir k ψ

theorem sum_opw_zero {ψ : Fn n} (hψ : RealSmooth ψ) (k : ℕ) : ∑ a, opw 0 k a a ψ = casZ k ψ := by
  cases k with
  | zero => simp [opw, casZ, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  | succ m =>
    simp only [casZ, Nat.succ_ne_zero, ↓reduceIte]
    rw [casimir_eq_opw hψ]

theorem casimir_shift {T : Fn n → Fn n} (c : ℂ)
    (hT : ∀ ψ, RealSmooth ψ → RealSmooth (T ψ))
    (hadd : ∀ ψ χ, T (ψ + χ) = T ψ + T χ) (hsmul : ∀ (x : ℂ) ψ, T (x • ψ) = x • T ψ)
    (hlie : ∀ ψ, RealSmooth ψ → ∀ a b : Fin n,
      lieDeriv (single a b (1 : ℝ)) (T ψ) = T (Dop c a b ψ))
    {ψ : Fn n} (hψ : RealSmooth ψ) (k : ℕ) (hk : 1 ≤ k) :
    casimir k (T ψ) =
      T (∑ m ∈ range (k + 1), ((k.choose m : ℂ) * c ^ (k - m)) • casZ m ψ) := by
  have Tzero : T 0 = 0 := by simpa using hsmul 0 0
  have Tsum : ∀ {ι : Type} (s : Finset ι) (F : ι → Fn n), T (∑ i ∈ s, F i) = ∑ i ∈ s, T (F i) := by
    intro ι s F
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Tzero
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hadd, ih]
  have key : ∀ r (a b : Fin n) {χ : Fn n}, RealSmooth χ → opw 0 r a b (T χ) = T (opw c r a b χ) := by
    intro r
    induction r with
    | zero =>
      intro a b χ _
      simp only [opw]
      split_ifs
      · rfl
      · exact Tzero.symm
    | succ r ih =>
      intro a b χ hχ
      simp only [opw]
      rw [Tsum]
      refine sum_congr rfl fun l _ => ?_
      rw [ih l b hχ]
      have h0 : Dop 0 a l (T (opw c r l b χ)) = lieDeriv (single a l (1 : ℝ)) (T (opw c r l b χ)) := by
        simp [Dop]
      rw [h0, hlie _ (realSmooth_opw hχ c r l b)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [casimir_eq_opw (hT ψ hψ), show (∑ a, opw 0 (m + 1) a a (T ψ)) =
    ∑ a, T (opw c (m + 1) a a ψ) from sum_congr rfl fun a _ => key (m + 1) a a hψ, ← Tsum]
  congr 1
  simp only [opw_binom hψ c (m + 1)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← smul_sum, sum_opw_zero hψ]

end Selberg.Automorphic.RS
