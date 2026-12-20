module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

noncomputable section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Selberg.Automorphic.Arch.KirLie

abbrev Lg (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

abbrev Ug (n : ℕ) := UniversalEnvelopingAlgebra ℂ (Lg n)

abbrev Ix (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def kirAct (n : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule (Lg n) M]
    [LieModule ℂ (Lg n) M] : Ug n →ₐ[ℂ] Module.End ℂ M :=
  UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ (Lg n) M)

def e {n : ℕ} (p : Ix n) : Ug n := UniversalEnvelopingAlgebra.ι ℂ (single p.1 p.2 (1 : ℂ))

def wprod {n : ℕ} (w : List (Ix n)) : Ug n := (w.map e).prod

def wt {n : ℕ} (p : Ix n) : ℤ := (p.1 : ℤ) - p.2 + 1

def wtL {n : ℕ} (w : List (Ix n)) : ℤ := (w.map wt).sum

variable {n : ℕ}

theorem wprod_cons (p : Ix n) (w : List (Ix n)) : wprod (p :: w) = e p * wprod w := by
  simp [wprod]

theorem wprod_append (w w' : List (Ix n)) : wprod (w ++ w') = wprod w * wprod w' := by
  simp [wprod]

theorem wprod_singleton (p : Ix n) : wprod [p] = e p := by
  simp [wprod]

theorem wtL_nil : wtL ([] : List (Ix n)) = 0 := rfl

theorem wtL_cons (p : Ix n) (w : List (Ix n)) : wtL (p :: w) = wt p + wtL w := by
  simp [wtL]

theorem wtL_append (w w' : List (Ix n)) : wtL (w ++ w') = wtL w + wtL w' := by
  simp [wtL]

theorem wtL_perm {w w' : List (Ix n)} (h : w.Perm w') : wtL w = wtL w' :=
  (h.map wt).sum_eq

theorem single_mul_one (a b c d : Fin (n + 1)) :
    (single a b (1 : ℂ)) * single c d 1 = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · simp [h]

theorem e_comm (p q : Ix n) :
    e p * e q = e q * e p + ((if p.2 = q.1 then e (p.1, q.2) else 0) -
      (if q.2 = p.1 then e (q.1, p.2) else 0)) := by
  have h := (UniversalEnvelopingAlgebra.ι ℂ : Lg n →ₗ⁅ℂ⁆ Ug n).map_lie
    (single p.1 p.2 (1 : ℂ)) (single q.1 q.2 1)
  rw [Ring.lie_def, Ring.lie_def, single_mul_one, single_mul_one] at h
  have h2 : e p * e q - e q * e p =
      (if p.2 = q.1 then e (p.1, q.2) else 0) - (if q.2 = p.1 then e (q.1, p.2) else 0) := by
    unfold e
    rw [← h, map_sub]
    congr 1 <;> split_ifs <;> simp
  rw [← h2]
  abel

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Lg n) M] [LieModule ℂ (Lg n) M]

theorem act_e (p : Ix n) (m : M) : kirAct n M (e p) m = ⁅single p.1 p.2 (1 : ℂ), m⁆ := by
  simp [kirAct, e]

theorem act_mul (x y : Ug n) (m : M) : kirAct n M (x * y) m = kirAct n M x (kirAct n M y m) := by
  rw [map_mul, Module.End.mul_apply]

def chi (c : Fin n → ℂ) (p : Ix n) : ℂ :=
  if h : (p.2 : ℕ) = p.1 + 1 then c ⟨p.1, by have := p.2.isLt; omega⟩ else 0

theorem chi_wt {c : Fin n → ℂ} {p : Ix n} (hp : chi c p ≠ 0) : wt p = 0 := by
  unfold chi at hp
  split_ifs at hp with h
  · unfold wt
    omega
  · exact absurd rfl hp

theorem wtL_ge_length {u : List (Ix n)} (hu : ∀ p ∈ u, (p.2 : ℕ) ≤ p.1) :
    (u.length : ℤ) ≤ wtL u := by
  induction u with
  | nil => simp [wtL_nil]
  | cons q u' ih =>
    have hq := hu q List.mem_cons_self
    have := ih (fun p hp => hu p (List.mem_cons_of_mem _ hp))
    rw [wtL_cons, List.length_cons]
    unfold wt
    push_cast
    omega

section Path

variable {ι : Type*}

def nxt {m : ℕ} (i : Fin m → ι) (b : ι) (r : Fin m) : ι :=
  if h : (r : ℕ) + 1 < m then i ⟨r + 1, h⟩ else b

theorem cons_mk_succ {k : ℕ} (a : ι) (i : Fin (k + 1) → ι) (j : ℕ) (hj : j + 1 < k + 1 + 1) :
    (Fin.cons a i : Fin (k + 1 + 1) → ι) ⟨j + 1, hj⟩ = i ⟨j, by omega⟩ := by
  rw [show (⟨j + 1, hj⟩ : Fin (k + 1 + 1)) = Fin.succ ⟨j, by omega⟩ from Fin.ext rfl, Fin.cons_succ]

theorem nxt_cons_zero {k : ℕ} (a : ι) (i : Fin (k + 1) → ι) (b : ι) :
    nxt (Fin.cons a i : Fin (k + 1 + 1) → ι) b 0 = i 0 := by
  unfold nxt
  rw [dite_eq_left (by simp)]
  exact cons_mk_succ a i 0 _

theorem nxt_cons_succ {k : ℕ} (a : ι) (i : Fin (k + 1) → ι) (b : ι) (r : Fin (k + 1)) :
    nxt (Fin.cons a i : Fin (k + 1 + 1) → ι) b r.succ = nxt i b r := by
  unfold nxt
  by_cases h : (r : ℕ) + 1 < k + 1
  · rw [dite_eq_left h, dite_eq_left (by simp; omega)]
    exact cons_mk_succ a i _ _
  · rw [dite_eq_right h, dite_eq_right (by simp; omega)]

variable {R : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

theorem pow_succ_paths (A : Matrix ι ι R) (k : ℕ) (a b : ι) :
    (A ^ (k + 1)) a b = ∑ i : Fin (k + 1) → ι, if i 0 = a then
      (List.ofFn fun r : Fin (k + 1) => A (i r) (nxt i b r)).prod else 0 := by
  induction k generalizing a with
  | zero =>
    show (A ^ 1) a b = ∑ i : Fin 1 → ι, _
    rw [pow_one, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [nxt]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_rhs => rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, nxt_cons_zero, nxt_cons_succ]

theorem trace_pow_paths (A : Matrix ι ι R) (k : ℕ) (hk : 1 ≤ k) :
    (A ^ k).trace =
      ∑ i : Fin k → ι, (List.ofFn fun r : Fin k => A (i r) (i (finRotate k r))).prod := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold Matrix.trace
  simp only [Matrix.diag_apply, pow_succ_paths]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine List.ofFn_inj.mpr (funext fun r => ?_)
  congr 1
  unfold nxt
  by_cases h : (r : ℕ) + 1 < k + 1
  · rw [dite_eq_left h]
    congr 1
    apply Fin.ext
    rw [coe_finRotate, ite_eq_right]
    rintro rfl
    simp at h
  · rw [dite_eq_right h]
    congr 1
    apply Fin.ext
    rw [coe_finRotate, ite_eq_left]
    · rfl
    · apply Fin.ext
      simp
      omega

end Path

section Gel

variable (n) in
def Emat : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ug n) := Matrix.of fun i j => e (i, j)

variable (n) in
def gelT (k : ℕ) : Ug n := (Emat n ^ k).trace

variable (n) in
def gel (k : ℕ) : Ug n :=
  ∑ i : Fin k → Fin (n + 1), (List.ofFn fun r : Fin k =>
    UniversalEnvelopingAlgebra.ι ℂ (Matrix.single (i r) (i (finRotate k r)) (1 : ℂ))).prod

theorem e_pow_comm (a b : Fin (n + 1)) (k : ℕ) (i j : Fin (n + 1)) :
    e (a, b) * (Emat n ^ k) i j = (Emat n ^ k) i j * e (a, b) +
      ((if b = i then (Emat n ^ k) a j else 0) - (if j = a then (Emat n ^ k) i b else 0)) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> subst_vars <;> simp_all
  | succ k ih =>
    have key : ∀ m : Fin (n + 1), e (a, b) * (e (i, m) * (Emat n ^ k) m j) =
        e (i, m) * (Emat n ^ k) m j * e (a, b) +
          (((if b = i then e (a, m) * (Emat n ^ k) m j else 0) -
            (if m = a then e (i, b) * (Emat n ^ k) m j else 0)) +
          ((if b = m then e (i, m) * (Emat n ^ k) a j else 0) -
            (if j = a then e (i, m) * (Emat n ^ k) m b else 0))) := by
      intro m
      rw [← mul_assoc, e_comm (a, b) (i, m), add_mul, mul_assoc, ih m j]
      simp only
      split_ifs <;> simp [mul_add, mul_sub, sub_mul, mul_assoc] <;> abel
    simp only [pow_succ', Matrix.mul_apply, show ∀ i j, Emat n i j = e (i, j) from fun _ _ => rfl]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl (fun m _ => key m)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    by_cases hb : b = i <;> by_cases hj : j = a <;>
      simp [hb, hj, Finset.sum_ite_eq, Finset.sum_ite_eq']
    all_goals abel

theorem e_gelT (a b : Fin (n + 1)) (k : ℕ) : e (a, b) * gelT n k = gelT n k * e (a, b) := by
  unfold gelT Matrix.trace
  simp only [Matrix.diag_apply]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl (fun i _ => e_pow_comm a b k i i),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem gel_eq {k : ℕ} (hk : 1 ≤ k) : gel n k = gelT n k := by
  rw [gelT, trace_pow_paths _ k hk]
  rfl

theorem gel_zero : gel n 0 = 1 := by
  simp [gel]

theorem e_gel (a b : Fin (n + 1)) (k : ℕ) : e (a, b) * gel n k = gel n k * e (a, b) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gel_zero]
  · rw [gel_eq hk]
    exact e_gelT a b k

theorem uea_ind {P : Ug n → Prop} (halg : ∀ r : ℂ, P (algebraMap ℂ (Ug n) r))
    (hι : ∀ x : Lg n, P (UniversalEnvelopingAlgebra.ι ℂ x))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hadd : ∀ a b, P a → P b → P (a + b)) (g : Ug n) :
    P g := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ (Lg n)) g
  induction t using TensorAlgebra.induction with
  | algebraMap r => exact halg r
  | ι x => exact hι x
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

theorem ι_eq_sum (x : Lg n) :
    UniversalEnvelopingAlgebra.ι ℂ x = ∑ a, ∑ b, x a b • e (a, b) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [e, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem mem_center_of {z : Ug n} (hz : ∀ a b : Fin (n + 1), e (a, b) * z = z * e (a, b)) :
    z ∈ Subalgebra.center ℂ (Ug n) := by
  rw [Subalgebra.mem_center_iff]
  intro g
  induction g using uea_ind with
  | halg r => exact Algebra.commutes r z
  | hι x =>
    rw [ι_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hz]
  | hmul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | hadd a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem gel_mem (k : ℕ) : gel n k ∈ Subalgebra.center ℂ (Ug n) :=
  mem_center_of fun a b => e_gel a b k

variable (n) in
def Cprod (cs : List ℕ) : Ug n := (cs.map (gel n)).prod

theorem Cprod_mem (cs : List ℕ) : Cprod n cs ∈ Subalgebra.center ℂ (Ug n) := by
  unfold Cprod
  induction cs with
  | nil => simp
  | cons k cs ih =>
    rw [List.map_cons, List.prod_cons]
    exact (Subalgebra.center ℂ (Ug n)).mul_mem (gel_mem k) ih

theorem Cprod_comm (cs : List ℕ) (g : Ug n) : Cprod n cs * g = g * Cprod n cs :=
  ((Subalgebra.mem_center_iff.mp (Cprod_mem cs)) g).symm

theorem Cprod_append (cs cs' : List ℕ) : Cprod n (cs ++ cs') = Cprod n cs * Cprod n cs' := by
  simp [Cprod]

theorem gel_one : gel n 1 = ∑ i, e (i, i) := by
  rw [gel_eq le_rfl]
  simp [gelT, Matrix.trace, Emat]

theorem Cprod_singleton (k : ℕ) : Cprod n [k] = gel n k := by
  simp [Cprod]

end Gel

section Blk

variable (n) in
def blkM (A : Matrix (Fin n) (Fin n) ℂ) : Lg n :=
  Matrix.of fun i j => if h : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem blkM_mul (A B : Matrix (Fin n) (Fin n) ℂ) : blkM n (A * B) = blkM n A * blkM n B := by
  ext i j
  simp only [blkM, Matrix.of_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n <;> simp [hi, hj]

theorem blkM_sub (A B : Matrix (Fin n) (Fin n) ℂ) : blkM n (A - B) = blkM n A - blkM n B := by
  ext i j
  simp only [blkM, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

variable (n) in
def blkLie : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Lg n where
  toFun := blkM n
  map_add' A B := by
    ext i j
    simp only [blkM, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r A := by
    ext i j
    simp only [blkM, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  map_lie' := by
    intro A B
    change blkM n (A * B - B * A) = blkM n A * blkM n B - blkM n B * blkM n A
    rw [blkM_sub, blkM_mul, blkM_mul]

variable (n) in
def blkU : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] Ug n :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (blkLie n))

theorem blkU_single (a b : Fin n) :
    blkU n (UniversalEnvelopingAlgebra.ι ℂ (single a b (1 : ℂ))) = e (a.castSucc, b.castSucc) := by
  rw [blkU, UniversalEnvelopingAlgebra.lift_ι_apply]
  simp only [LieHom.coe_comp, Function.comp_apply]
  unfold e
  congr 1
  ext i j
  change blkM n (single a b 1) i j = _
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [blkM, Matrix.single_apply, Fin.castSucc_inj]

theorem wprod_mem_range (y : List (Ix n)) (hy : ∀ p ∈ y, (p.1 : ℕ) < n ∧ (p.2 : ℕ) < n) :
    wprod y ∈ (blkU n).range := by
  induction y with
  | nil => exact (blkU n).range.one_mem
  | cons p y ih =>
    rw [wprod_cons]
    refine (blkU n).range.mul_mem ?_ (ih fun q hq => hy q (List.mem_cons_of_mem _ hq))
    obtain ⟨h1, h2⟩ := hy p List.mem_cons_self
    exact ⟨UniversalEnvelopingAlgebra.ι ℂ (single ⟨p.1, h1⟩ ⟨p.2, h2⟩ (1 : ℂ)),
      by show blkU n _ = e p; rw [blkU_single]; rfl⟩

theorem e_last_comm (y : List (Ix n)) (hy : ∀ p ∈ y, (p.1 : ℕ) < n ∧ (p.2 : ℕ) < n) :
    e (Fin.last n, Fin.last n) * wprod y = wprod y * e (Fin.last n, Fin.last n) := by
  induction y with
  | nil => simp [wprod]
  | cons p y ih =>
    obtain ⟨h1, h2⟩ := hy p List.mem_cons_self
    have hp1 : Fin.last n ≠ p.1 := fun h => by rw [← h] at h1; simp at h1
    have hp2 : p.2 ≠ Fin.last n := fun h => by rw [h] at h2; simp at h2
    rw [wprod_cons, ← mul_assoc, e_comm]
    simp only [hp1, hp2, ↓reduceIte, sub_zero, add_zero]
    rw [mul_assoc, ih fun q hq => hy q (List.mem_cons_of_mem _ hq), ← mul_assoc]

end Blk

theorem wt_last (j : Fin (n + 1)) : wt (Fin.last n, j) = (n : ℤ) - j + 1 := by
  simp [wt]

section Key

variable (c : Fin n → ℂ)

def phi (c : Fin n → ℂ) (l : Fin (n + 1)) (p : Ix n) : DualNumber ℂ :=
  if (p.1 : ℕ) < p.2 then TrivSqZeroExt.inl (chi c p)
  else if p = (Fin.last n, l) then DualNumber.eps else 0

theorem phi_upper (l : Fin (n + 1)) {p : Ix n} (hp : (p.1 : ℕ) < p.2) :
    phi c l p = TrivSqZeroExt.inl (chi c p) := by
  unfold phi
  split_ifs
  rfl

theorem phi_lower (l : Fin (n + 1)) {p : Ix n} (hp : (p.2 : ℕ) ≤ p.1) :
    phi c l p = if p = (Fin.last n, l) then DualNumber.eps else 0 := by
  unfold phi
  split_ifs <;> first | rfl | omega

theorem prod_upper (l : Fin (n + 1)) (up : List (Ix n)) (hup : ∀ p ∈ up, (p.1 : ℕ) < p.2) :
    (up.map (phi c l)).prod = TrivSqZeroExt.inl ((up.map (chi c)).prod) := by
  induction up with
  | nil => simp
  | cons p up ih =>
    rw [List.map_cons, List.prod_cons, phi_upper c l (hup p List.mem_cons_self),
      ih (fun q hq => hup q (List.mem_cons_of_mem _ hq)), List.map_cons, List.prod_cons,
      TrivSqZeroExt.inl_mul]

theorem prod_lower (l : Fin (n + 1)) (bp : List (Ix n)) (hbp : ∀ p ∈ bp, (p.2 : ℕ) ≤ p.1) :
    (bp.map (phi c l)).prod =
      if bp = [] then 1 else if bp = [(Fin.last n, l)] then DualNumber.eps else 0 := by
  induction bp with
  | nil => simp
  | cons p bp ih =>
    rw [List.map_cons, List.prod_cons, phi_lower c l (hbp p List.mem_cons_self),
      ih (fun q hq => hbp q (List.mem_cons_of_mem _ hq))]
    by_cases hp : p = (Fin.last n, l)
    · subst hp
      by_cases hb : bp = []
      · subst hb
        simp
      · by_cases hb2 : bp = [(Fin.last n, l)]
        · subst hb2
          simp
        · simp [hb, hb2]
    · simp [hp]

theorem snd_lower (l : Fin (n + 1)) (bp : List (Ix n)) (hbp : ∀ p ∈ bp, (p.2 : ℕ) ≤ p.1) :
    ((bp.map (phi c l)).prod).snd = if bp = [(Fin.last n, l)] then 1 else 0 := by
  rw [prod_lower c l bp hbp]
  split_ifs with h h'
  · subst h
    simp at h'
  · simp
  · rfl
  · rfl

end Key

section Free

def fw (w : List (Ix n)) : FreeAlgebra ℂ (Ix n) := (w.map (FreeAlgebra.ι ℂ)).prod

variable (n) in
def toU : FreeAlgebra ℂ (Ix n) →ₐ[ℂ] Ug n := FreeAlgebra.lift ℂ e

def toPhi (c : Fin n → ℂ) (l : Fin (n + 1)) : FreeAlgebra ℂ (Ix n) →ₐ[ℂ] DualNumber ℂ :=
  FreeAlgebra.lift ℂ (phi c l)

theorem toU_fw (w : List (Ix n)) : toU n (fw w) = wprod w := by
  simp [fw, toU, wprod, map_list_prod, List.map_map, Function.comp_def]

theorem toPhi_fw (c : Fin n → ℂ) (l : Fin (n + 1)) (w : List (Ix n)) :
    toPhi c l (fw w) = (w.map (phi c l)).prod := by
  simp [fw, toPhi, map_list_prod, List.map_map, Function.comp_def]

variable (n) in
def Wsp (k : ℤ) : Submodule ℂ (FreeAlgebra ℂ (Ix n)) :=
  Submodule.span ℂ {x | ∃ w : List (Ix n), wtL w ≤ k ∧ x = fw w}

variable (n) in
def Fmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (FreeAlgebra ℂ (Ix n)) :=
  Matrix.of fun i j => FreeAlgebra.ι ℂ (i, j)

theorem Fmat_pow_mem (k : ℕ) (i j : Fin (n + 1)) :
    (Fmat n ^ k) i j ∈ Wsp n ((k : ℤ) + i - j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      exact Submodule.subset_span ⟨[], by simp [wtL_nil], by simp [fw]⟩
    · exact zero_mem _
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    have hx := ih m j
    change FreeAlgebra.ι ℂ (i, m) * (Fmat n ^ k) m j ∈ _
    generalize (Fmat n ^ k) m j = x at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      refine Submodule.subset_span ⟨(i, m) :: w, ?_, by simp [fw]⟩
      rw [wtL_cons]
      unfold wt
      push_cast
      linarith
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem trace_mem (W : ℕ) : (Fmat n ^ W).trace ∈ Wsp n W := by
  refine Submodule.sum_mem _ fun i _ => ?_
  have := Fmat_pow_mem W i i
  simpa using this

theorem toU_trace (W : ℕ) : toU n ((Fmat n ^ W).trace) = gelT n W := by
  have hmat : (toU n).mapMatrix (Fmat n) = Emat n := by
    ext i j
    simp [Fmat, Emat, toU]
  unfold gelT
  rw [← hmat, ← map_pow]
  simp [Matrix.trace, map_sum]

def Phimat (c : Fin n → ℂ) (l : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber ℂ) :=
  Matrix.of fun i j => phi c l (i, j)

theorem toPhi_trace (c : Fin n → ℂ) (l : Fin (n + 1)) (W : ℕ) :
    toPhi c l ((Fmat n ^ W).trace) = (Phimat c l ^ W).trace := by
  have hmat : (toPhi c l).mapMatrix (Fmat n) = Phimat c l := by
    refine Matrix.ext fun i j => ?_
    simp [Fmat, Phimat, toPhi]
  rw [← hmat, ← map_pow]
  simp [Matrix.trace, map_sum]

end Free

section Trace

def cc (c : Fin n → ℂ) (t : ℕ) : ℂ := if h : t < n then c ⟨t, h⟩ else 0

def Nc (c : Fin n → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => chi c (i, j)

theorem chi_eq (c : Fin n → ℂ) (a b : Fin (n + 1)) :
    chi c (a, b) = if (b : ℕ) = a + 1 then cc c a else 0 := by
  unfold chi cc
  simp only
  split_ifs with h1 h2 <;> first | rfl | omega

theorem map_fst_mul (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber ℂ)) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst := by
  ext i j
  simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]

theorem map_snd_mul (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber ℂ)) :
    (A * B).map TrivSqZeroExt.snd = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]

theorem Phimat_fst (c : Fin n → ℂ) (l : Fin (n + 1)) :
    (Phimat c l).map TrivSqZeroExt.fst = Nc c := by
  ext i j
  simp only [Phimat, Nc, Matrix.map_apply, Matrix.of_apply, phi]
  split_ifs with h1 h2
  · rfl
  · rw [chi_eq, ite_eq_right (by omega)]
    rfl
  · rw [chi_eq, ite_eq_right (by omega)]
    rfl

theorem Phimat_snd (c : Fin n → ℂ) (l : Fin (n + 1)) :
    (Phimat c l).map TrivSqZeroExt.snd = single (Fin.last n) l 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [Phimat, Matrix.map_apply, Matrix.of_apply, phi, Matrix.single_apply]
  by_cases h1 : (i : ℕ) < j
  · have h3 : ¬(Fin.last n = i ∧ l = j) := fun h => by
      rw [← h.1] at h1
      have := j.isLt
      simp at h1
      omega
    rw [ite_eq_left h1, ite_eq_right h3]
    rfl
  · rw [ite_eq_right h1]
    by_cases h2 : i = Fin.last n ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h2
      simp
    · have h2' : (i, j) ≠ (Fin.last n, l) := fun h => h2 (Prod.ext_iff.mp h)
      have h3 : ¬(Fin.last n = i ∧ l = j) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right h2', ite_eq_right h3]
      rfl

theorem pow_fst (c : Fin n → ℂ) (l : Fin (n + 1)) (k : ℕ) :
    (Phimat c l ^ k).map TrivSqZeroExt.fst = Nc c ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matrix.map_one (f := TrivSqZeroExt.fst) TrivSqZeroExt.fst_zero TrivSqZeroExt.fst_one
  | succ k ih => rw [pow_succ', map_fst_mul, ih, Phimat_fst, ← pow_succ']

theorem pow_snd (c : Fin n → ℂ) (l : Fin (n + 1)) (k : ℕ) :
    (Phimat c l ^ k).map TrivSqZeroExt.snd =
      ∑ s ∈ Finset.range k, Nc c ^ s * single (Fin.last n) l 1 * Nc c ^ (k - 1 - s) := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> rfl
  | succ k ih =>
    rw [pow_succ', map_snd_mul, ih, Phimat_fst, Phimat_snd, pow_fst, Finset.sum_range_succ',
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.mp hs
      rw [show k + 1 - 1 - (s + 1) = k - 1 - s by omega, pow_succ']
      simp only [Matrix.mul_assoc]
    · simp

theorem Nc_pow (c : Fin n → ℂ) (m : ℕ) (a b : Fin (n + 1)) :
    (Nc c ^ m) a b = if (b : ℕ) = a + m then ∏ t ∈ Finset.range m, cc c (a + t) else 0 := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [add_zero, Finset.range_zero, Finset.prod_empty]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext h'.symm))]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases ha : (a : ℕ) < n
    · rw [Finset.sum_eq_single (⟨a + 1, by omega⟩ : Fin (n + 1))]
      · rw [ih]
        simp only [Nc, Matrix.of_apply, chi_eq]
        rw [ite_eq_left trivial]
        by_cases hb : (b : ℕ) = a + (m + 1)
        · rw [ite_eq_left (by omega), ite_eq_left hb, Finset.prod_range_succ',
            add_zero, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun t _ => ?_
          congr 1
          omega
        · rw [ite_eq_right (by omega), ite_eq_right hb, mul_zero]
      · intro i _ hi
        simp only [Nc, Matrix.of_apply, chi_eq]
        rw [ite_eq_right, zero_mul]
        intro h
        exact hi (Fin.ext h)
      · simp
    · rw [Finset.sum_eq_zero]
      · rw [ite_eq_right]
        have := b.isLt
        omega
      · intro i _
        simp only [Nc, Matrix.of_apply, chi_eq]
        rw [ite_eq_right, zero_mul]
        have := i.isLt
        omega

theorem trace_snd (c : Fin n → ℂ) (l : Fin (n + 1)) (W : ℕ) (hW : 1 ≤ W) :
    ((Phimat c l ^ W).trace).snd = (W : ℂ) * (Nc c ^ (W - 1)) l (Fin.last n) := by
  have h1 : ((Phimat c l ^ W).trace).snd = ((Phimat c l ^ W).map TrivSqZeroExt.snd).trace := by
    simp [Matrix.trace, TrivSqZeroExt.snd_sum]
  rw [h1, pow_snd, Matrix.trace_sum]
  have h2 : ∀ s ∈ Finset.range W,
      (Nc c ^ s * single (Fin.last n) l 1 * Nc c ^ (W - 1 - s)).trace =
        (Nc c ^ (W - 1)) l (Fin.last n) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [Matrix.trace_mul_cycle, ← pow_add, Matrix.trace_mul_comm, Matrix.trace_single_mul,
      one_smul, show W - 1 - s + s = W - 1 by omega]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Trace

section Dual

variable (M) in
def ract (x : Ug n) : Module.Dual ℂ M →ₗ[ℂ] Module.Dual ℂ M := (kirAct n M x).dualMap

theorem ract_apply (x : Ug n) (μ : Module.Dual ℂ M) (m : M) :
    ract M x μ m = μ (kirAct n M x m) := rfl

theorem ract_mul (x y : Ug n) (μ : Module.Dual ℂ M) :
    ract M (x * y) μ = ract M y (ract M x μ) := by
  ext m
  simp only [ract_apply, act_mul]

theorem ract_one (μ : Module.Dual ℂ M) : ract M (1 : Ug n) μ = μ := by
  ext m
  simp [ract_apply]

theorem ract_add (x y : Ug n) (μ : Module.Dual ℂ M) :
    ract M (x + y) μ = ract M x μ + ract M y μ := by
  ext m
  simp [ract_apply]

theorem ract_sub (x y : Ug n) (μ : Module.Dual ℂ M) :
    ract M (x - y) μ = ract M x μ - ract M y μ := by
  ext m
  simp [ract_apply]

theorem ract_zero (μ : Module.Dual ℂ M) : ract M (0 : Ug n) μ = 0 := by
  ext m
  simp [ract_apply]

theorem ract_smul (a : ℂ) (x : Ug n) (μ : Module.Dual ℂ M) :
    ract M (a • x) μ = a • ract M x μ := by
  ext m
  simp [ract_apply]

theorem ract_sum {α : Type*} (s : Finset α) (f : α → Ug n) (μ : Module.Dual ℂ M) :
    ract M (∑ i ∈ s, f i) μ = ∑ i ∈ s, ract M (f i) μ := by
  ext m
  simp [ract_apply, map_sum, LinearMap.sum_apply]

theorem rcomm (p q : Ix n) (μ : Module.Dual ℂ M) :
    ract M (e p) (ract M (e q) μ) = ract M (e q) (ract M (e p) μ) +
      ((if q.2 = p.1 then ract M (e (q.1, p.2)) μ else 0) -
        (if p.2 = q.1 then ract M (e (p.1, q.2)) μ else 0)) := by
  rw [← ract_mul, e_comm q p, ract_add, ract_sub, ract_mul]
  split_ifs <;> simp [ract_zero]

variable (lam : Module.Dual ℂ M)

def Psi (u : List (Ix n)) : Module.Dual ℂ M := ract M (wprod u.reverse) lam

theorem Psi_nil : Psi lam ([] : List (Ix n)) = lam := by
  simp [Psi, wprod, ract_one]

theorem Psi_cons (p : Ix n) (u : List (Ix n)) : Psi lam (p :: u) = ract M (e p) (Psi lam u) := by
  unfold Psi
  rw [List.reverse_cons, wprod_append, wprod_singleton, ract_mul]

theorem Psi_append (u u' : List (Ix n)) :
    Psi lam (u ++ u') = ract M (wprod u.reverse) (Psi lam u') := by
  unfold Psi
  rw [List.reverse_append, wprod_append, ract_mul]

variable (n) in
def PsiC (cs : List ℕ) (y : List (Ix n)) : Module.Dual ℂ M :=
  ract M (Cprod n cs * wprod y.reverse) lam

theorem PsiC_cons (cs : List ℕ) (p : Ix n) (y : List (Ix n)) :
    PsiC n lam cs (p :: y) = ract M (e p) (PsiC n lam cs y) := by
  unfold PsiC
  rw [List.reverse_cons, wprod_append, wprod_singleton, ← mul_assoc, ract_mul]

theorem PsiC_nil (cs : List ℕ) : PsiC n lam cs [] = ract M (Cprod n cs) lam := by
  simp [PsiC, wprod]

theorem wtL_reverse (w : List (Ix n)) : wtL w.reverse = wtL w :=
  wtL_perm (List.reverse_perm w)

variable (c : Fin n → ℂ)
  (h0 : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < j → ∀ m : M, lam ⁅single i j (1 : ℂ), m⁆ = 0)
  (h1 : ∀ i : Fin n, ∀ m : M, lam ⁅single i.castSucc i.succ (1 : ℂ), m⁆ = c i * lam m)

include h0 h1 in
theorem r_upper (p : Ix n) (hp : (p.1 : ℕ) < p.2) : ract M (e p) lam = chi c p • lam := by
  ext m
  rw [ract_apply, act_e, LinearMap.smul_apply, smul_eq_mul]
  unfold chi
  split_ifs with h
  · have hp1 : (p.1 : ℕ) < n := by have := p.2.isLt; omega
    have e1 : (⟨p.1, hp1⟩ : Fin n).castSucc = p.1 := Fin.ext rfl
    have e2 : (⟨p.1, hp1⟩ : Fin n).succ = p.2 := Fin.ext (by simp [h])
    have := h1 ⟨p.1, hp1⟩ m
    rw [e1, e2] at this
    exact this
  · rw [h0 p.1 p.2 (by omega) m, zero_mul]

variable (n) in
def Bk (k : ℤ) : Submodule ℂ (Module.Dual ℂ M) :=
  Submodule.span ℂ {μ | ∃ u : List (Ix n), (∀ p ∈ u, (p.2 : ℕ) ≤ p.1) ∧ wtL u ≤ k ∧
    μ = Psi lam u}

theorem Bk_mono {k k' : ℤ} (h : k ≤ k') : Bk n lam k ≤ Bk n lam k' := by
  apply Submodule.span_mono
  rintro m ⟨u, hu, hk, rfl⟩
  exact ⟨u, hu, hk.trans h, rfl⟩

theorem word_mem_Bk {u : List (Ix n)} (hu : ∀ p ∈ u, (p.2 : ℕ) ≤ p.1) {k : ℤ} (hk : wtL u ≤ k) :
    Psi lam u ∈ Bk n lam k :=
  Submodule.subset_span ⟨u, hu, hk, rfl⟩

theorem lam_mem_Bk : lam ∈ Bk n lam 0 := by
  have := word_mem_Bk (n := n) lam (u := []) (by simp) (le_refl _)
  rwa [Psi_nil, wtL_nil] at this

theorem lower_mem_Bk (r : Ix n) (hr : (r.2 : ℕ) ≤ r.1) {k : ℤ} {μ : Module.Dual ℂ M}
    (hm : μ ∈ Bk n lam k) : ract M (e r) μ ∈ Bk n lam (k + wt r) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, hk, rfl⟩ := hx
    rw [← Psi_cons]
    refine word_mem_Bk lam ?_ ?_
    · intro p hp
      rcases List.mem_cons.mp hp with h | h
      · rw [h]; exact hr
      · exact hu p h
    · rw [wtL_cons]; linarith
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

include h0 h1 in
theorem letter_word_mem (u : List (Ix n)) (hu : ∀ p ∈ u, (p.2 : ℕ) ≤ p.1) :
    ∀ (r : Ix n) (k : ℤ), wtL u ≤ k → ract M (e r) (Psi lam u) ∈ Bk n lam (k + wt r) := by
  induction u with
  | nil =>
    intro r k hk
    by_cases hr : (r.2 : ℕ) ≤ r.1
    · exact lower_mem_Bk lam r hr (word_mem_Bk lam hu hk)
    · rw [Psi_nil, r_upper lam c h0 h1 r (by omega)]
      by_cases hc : chi c r = 0
      · rw [hc, zero_smul]
        exact zero_mem _
      · rw [chi_wt hc, add_zero]
        rw [wtL_nil] at hk
        exact Submodule.smul_mem _ _ (Bk_mono lam hk (lam_mem_Bk lam))
  | cons q u' ih =>
    intro r k hk
    have hq : (q.2 : ℕ) ≤ q.1 := hu q List.mem_cons_self
    have ih' := ih (fun p hp => hu p (List.mem_cons_of_mem _ hp))
    rw [wtL_cons] at hk
    by_cases hr : (r.2 : ℕ) ≤ r.1
    · exact lower_mem_Bk lam r hr (word_mem_Bk lam hu (by rw [wtL_cons]; exact hk))
    · rw [Psi_cons, rcomm]
      refine add_mem ?_ (sub_mem ?_ ?_)
      · have h := lower_mem_Bk lam q hq (ih' r (k - wt q) (by linarith))
        refine Bk_mono lam (le_of_eq ?_) h
        ring
      · split_ifs with h
        · refine Bk_mono lam ?_ (ih' (q.1, r.2) (k - wt q) (by linarith))
          have hh : ((q.2 : ℕ) : ℤ) = r.1 := by rw [h]
          unfold wt
          simp only
          linarith
        · exact zero_mem _
      · split_ifs with h
        · refine Bk_mono lam ?_ (ih' (r.1, q.2) (k - wt q) (by linarith))
          have hh : ((r.2 : ℕ) : ℤ) = q.1 := by rw [h]
          unfold wt
          simp only
          linarith
        · exact zero_mem _

include h0 h1 in
theorem letter_mem (r : Ix n) {k : ℤ} {μ : Module.Dual ℂ M} (hm : μ ∈ Bk n lam k) :
    ract M (e r) μ ∈ Bk n lam (k + wt r) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, hk, rfl⟩ := hx
    exact letter_word_mem lam c h0 h1 u hu r k hk
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

include h0 h1 in
theorem word_any (w : List (Ix n)) : Psi lam w ∈ Bk n lam (wtL w) := by
  induction w with
  | nil => simpa [Psi_nil, wtL_nil] using lam_mem_Bk lam
  | cons p w ih =>
    rw [Psi_cons, wtL_cons, add_comm]
    exact letter_mem lam c h0 h1 p ih

include h0 h1 in
theorem perm_diff {w w' : List (Ix n)} (h : w.Perm w') :
    Psi lam w - Psi lam w' ∈ Bk n lam (wtL w - 1) := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    rw [Psi_cons, Psi_cons, ← map_sub, wtL_cons]
    refine Bk_mono lam (le_of_eq ?_) (letter_mem lam c h0 h1 x ih)
    ring
  | swap x y l =>
    rw [Psi_cons, Psi_cons, Psi_cons, Psi_cons, rcomm y x, add_sub_cancel_left]
    have hl := word_any lam c h0 h1 l
    refine sub_mem ?_ ?_
    · split_ifs with hh
      · refine Bk_mono lam (le_of_eq ?_) (letter_mem lam c h0 h1 _ hl)
        rw [wtL_cons, wtL_cons]
        unfold wt
        rw [hh]
        ring
      · exact zero_mem _
    · split_ifs with hh
      · refine Bk_mono lam (le_of_eq ?_) (letter_mem lam c h0 h1 _ hl)
        rw [wtL_cons, wtL_cons]
        unfold wt
        rw [hh]
        ring
      · exact zero_mem _
  | @trans l₁ l₂ l₃ h1' _ ih1 ih2 =>
    rw [← sub_add_sub_cancel _ (Psi lam l₂)]
    exact add_mem ih1 (by rw [wtL_perm h1']; exact ih2)

end Dual

section DualS

variable (lam : Module.Dual ℂ M)

variable (n) in
def Sk (k : ℤ) : Submodule ℂ (Module.Dual ℂ M) :=
  Submodule.span ℂ {μ | ∃ y : List (Ix n), (∀ p ∈ y, (p.1 : ℕ) < n ∧ (p.2 : ℕ) ≤ p.1) ∧
    ∃ cs : List ℕ, (∀ j ∈ cs, 1 ≤ j ∧ j ≤ n + 1) ∧ wtL y + (cs.sum : ℤ) ≤ k ∧
      μ = PsiC n lam cs y}

theorem Sk_mono {k k' : ℤ} (h : k ≤ k') : Sk n lam k ≤ Sk n lam k' := by
  apply Submodule.span_mono
  rintro m ⟨y, hy, cs, hcs, hk, rfl⟩
  exact ⟨y, hy, cs, hcs, hk.trans h, rfl⟩

theorem gen_mem_Sk {y : List (Ix n)} (hy : ∀ p ∈ y, (p.1 : ℕ) < n ∧ (p.2 : ℕ) ≤ p.1)
    (cs : List ℕ) (hcs : ∀ j ∈ cs, 1 ≤ j ∧ j ≤ n + 1) {k : ℤ} (hk : wtL y + (cs.sum : ℤ) ≤ k) :
    PsiC n lam cs y ∈ Sk n lam k :=
  Submodule.subset_span ⟨y, hy, cs, hcs, hk, rfl⟩

theorem lam_mem_Sk : lam ∈ Sk n lam 0 := by
  have := gen_mem_Sk (n := n) lam (y := []) (by simp) [] (by simp) (k := 0) (by simp [wtL_nil])
  rwa [PsiC_nil, Cprod, List.map_nil, List.prod_nil, ract_one] at this

theorem Sk_ind {k : ℤ} {P : Module.Dual ℂ M → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : ℂ) x, P x → P (a • x))
    (hgen : ∀ y : List (Ix n), (∀ p ∈ y, (p.1 : ℕ) < n ∧ (p.2 : ℕ) ≤ p.1) → ∀ cs : List ℕ,
      (∀ j ∈ cs, 1 ≤ j ∧ j ≤ n + 1) → wtL y + (cs.sum : ℤ) ≤ k → P (PsiC n lam cs y))
    {m : Module.Dual ℂ M} (hm : m ∈ Sk n lam k) : P m := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, cs, hcs, hk, rfl⟩ := hx
    exact hgen y hy cs hcs hk
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

theorem bn_mem_Sk (r : Ix n) (hr : (r.1 : ℕ) < n ∧ (r.2 : ℕ) ≤ r.1) {k : ℤ}
    {m : Module.Dual ℂ M} (hm : m ∈ Sk n lam k) : ract M (e r) m ∈ Sk n lam (k + wt r) := by
  refine Sk_ind lam (P := fun m => ract M (e r) m ∈ Sk n lam (k + wt r)) (by simp)
    (fun x y hx hy => by simp only [map_add]; exact add_mem hx hy)
    (fun a x hx => by simp only [map_smul]; exact Submodule.smul_mem _ a hx) ?_ hm
  intro y hy cs hcs hk
  rw [← PsiC_cons]
  refine gen_mem_Sk lam ?_ cs hcs ?_
  · intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; exact hr
    · exact hy p h
  · rw [wtL_cons]; linarith

theorem C_mem_Sk (cs' : List ℕ) (hcs' : ∀ j ∈ cs', 1 ≤ j ∧ j ≤ n + 1) {k : ℤ}
    {m : Module.Dual ℂ M} (hm : m ∈ Sk n lam k) :
    ract M (Cprod n cs') m ∈ Sk n lam (k + cs'.sum) := by
  refine Sk_ind lam (P := fun m => ract M (Cprod n cs') m ∈ Sk n lam (k + cs'.sum)) (by simp)
    (fun x y hx hy => by simp only [map_add]; exact add_mem hx hy)
    (fun a x hx => by simp only [map_smul]; exact Submodule.smul_mem _ a hx) ?_ hm
  intro y hy cs hcs hk
  have e1 : ract M (Cprod n cs') (PsiC n lam cs y) = PsiC n lam (cs ++ cs') y := by
    unfold PsiC
    rw [← ract_mul, Cprod_append, mul_assoc, ← Cprod_comm cs' (wprod _), ← mul_assoc]
  rw [e1]
  refine gen_mem_Sk lam hy _ ?_ ?_
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hcs j h
    · exact hcs' j h
  · rw [List.sum_append, Nat.cast_add]
    linarith

theorem nn_mem_Sk {k : ℤ} {m : Module.Dual ℂ M} (hm : m ∈ Sk n lam k) :
    ract M (e (Fin.last n, Fin.last n)) m ∈ Sk n lam (k + 1) := by
  refine Sk_ind lam (P := fun m => ract M (e (Fin.last n, Fin.last n)) m ∈ Sk n lam (k + 1))
    (by simp) (fun x y hx hy => by simp only [map_add]; exact add_mem hx hy)
    (fun a x hx => by simp only [map_smul]; exact Submodule.smul_mem _ a hx) ?_ hm
  intro y hy cs hcs hk
  have hy' : ∀ p ∈ y.reverse, (p.1 : ℕ) < n ∧ (p.2 : ℕ) < n := fun p hp => by
    rw [List.mem_reverse] at hp
    exact ⟨(hy p hp).1, lt_of_le_of_lt (hy p hp).2 (hy p hp).1⟩
  have hgl : e (Fin.last n, Fin.last n) =
      gel n 1 - ∑ i : Fin n, e (i.castSucc, i.castSucc) := by
    rw [gel_one, Fin.sum_univ_castSucc, add_sub_cancel_left]
  have key : Cprod n cs * wprod y.reverse * e (Fin.last n, Fin.last n) =
      Cprod n (cs ++ [1]) * wprod y.reverse -
        ∑ i : Fin n, Cprod n cs * wprod (y ++ [(i.castSucc, i.castSucc)]).reverse := by
    calc Cprod n cs * wprod y.reverse * e (Fin.last n, Fin.last n)
        = Cprod n cs * e (Fin.last n, Fin.last n) * wprod y.reverse := by
          rw [mul_assoc, ← e_last_comm _ hy', ← mul_assoc]
      _ = _ := by
          rw [hgl, mul_sub, sub_mul, Cprod_append, Cprod_singleton, Finset.mul_sum,
            Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append, wprod_cons,
            mul_assoc]
  have hrw : ract M (e (Fin.last n, Fin.last n)) (PsiC n lam cs y) =
      PsiC n lam (cs ++ [1]) y - ∑ i : Fin n, PsiC n lam cs (y ++ [(i.castSucc, i.castSucc)]) := by
    unfold PsiC
    rw [← ract_mul, key, ract_sub, ract_sum]
  rw [hrw]
  refine sub_mem (gen_mem_Sk lam hy _ ?_ ?_)
    (Submodule.sum_mem _ fun i _ => gen_mem_Sk lam ?_ cs hcs ?_)
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hcs j h
    · rw [List.mem_singleton] at h
      omega
  · rw [List.sum_append, List.sum_singleton, Nat.cast_add, Nat.cast_one]
    linarith
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hy p h
    · rw [List.mem_singleton] at h
      rw [h]
      exact ⟨i.isLt, le_refl _⟩
  · have h1 : wtL [((i.castSucc : Fin (n + 1)), (i.castSucc : Fin (n + 1)))] = 1 := by
      simp [wtL, wt]
    rw [wtL_append, h1]
    linarith

theorem lastrow_gen (K : ℤ)
    (hP : ∀ l : Fin (n + 1), (l : ℕ) < n → wt (Fin.last n, l) ≤ K →
      ract M (e (Fin.last n, l)) lam ∈ Sk n lam (wt (Fin.last n, l))) :
    ∀ y : List (Ix n), (∀ p ∈ y, (p.1 : ℕ) < n ∧ (p.2 : ℕ) ≤ p.1) → ∀ (cs : List ℕ),
      (∀ j ∈ cs, 1 ≤ j ∧ j ≤ n + 1) →
      ∀ (j : Fin (n + 1)), (j : ℕ) < n → wt (Fin.last n, j) + wtL y - y.length ≤ K →
      ract M (e (Fin.last n, j)) (PsiC n lam cs y) ∈
        Sk n lam (wt (Fin.last n, j) + wtL y + cs.sum) := by
  intro y
  induction y with
  | nil =>
    intro _ cs hcs j hj hK
    rw [PsiC_nil, ← ract_mul, Cprod_comm cs, ract_mul, wtL_nil, add_zero]
    exact C_mem_Sk lam cs hcs (hP j hj (by simpa [wtL_nil] using hK))
  | cons Y y' ih =>
    intro hy cs hcs j hj hK
    have hY := hy Y List.mem_cons_self
    have hy' : ∀ p ∈ y', (p.1 : ℕ) < n ∧ (p.2 : ℕ) ≤ p.1 :=
      fun p hp => hy p (List.mem_cons_of_mem _ hp)
    have hwY : 1 ≤ wt Y := by unfold wt; omega
    rw [wtL_cons, List.length_cons] at hK
    push_cast at hK
    have hne : Y.2 ≠ Fin.last n := by
      intro h
      have := hY.2
      have := hY.1
      rw [h] at *
      simp at *
      omega
    rw [PsiC_cons, rcomm]
    simp only [hne, ↓reduceIte, zero_sub]
    refine add_mem ?_ (neg_mem ?_)
    · have := bn_mem_Sk lam Y hY (ih hy' cs hcs j hj (by linarith))
      refine Sk_mono lam (le_of_eq ?_) this
      rw [wtL_cons]
      ring
    · split_ifs with hjY
      · have hY2 : (Y.2 : ℕ) < n := lt_of_le_of_lt hY.2 hY.1
        have hw : wt (Fin.last n, Y.2) = wt (Fin.last n, j) + wt Y - 1 := by
          rw [wt_last, wt_last, hjY]
          unfold wt
          ring
        refine Sk_mono lam ?_ (ih hy' cs hcs Y.2 hY2 (by rw [hw]; linarith))
        rw [hw, wtL_cons]
        linarith
      · exact zero_mem _

theorem lastrow_mem (K : ℤ)
    (hP : ∀ l : Fin (n + 1), (l : ℕ) < n → wt (Fin.last n, l) ≤ K →
      ract M (e (Fin.last n, l)) lam ∈ Sk n lam (wt (Fin.last n, l)))
    (j : Fin (n + 1)) (hj : (j : ℕ) < n) (hK1 : wt (Fin.last n, j) ≤ K) {k : ℤ}
    (hK2 : wt (Fin.last n, j) + k - 1 ≤ K) {m : Module.Dual ℂ M} (hm : m ∈ Sk n lam k) :
    ract M (e (Fin.last n, j)) m ∈ Sk n lam (k + wt (Fin.last n, j)) := by
  refine Sk_ind lam (P := fun m => ract M (e (Fin.last n, j)) m ∈
      Sk n lam (k + wt (Fin.last n, j))) (by simp)
    (fun x y hx hy => by simp only [map_add]; exact add_mem hx hy)
    (fun a x hx => by simp only [map_smul]; exact Submodule.smul_mem _ a hx) ?_ hm
  intro y hy cs hcs hk
  have hcs0 : (0 : ℤ) ≤ cs.sum := Nat.cast_nonneg _
  refine Sk_mono lam ?_ (lastrow_gen lam K hP y hy cs hcs j hj ?_)
  · linarith
  · rcases y with _ | ⟨Y, y'⟩
    · simpa [wtL_nil] using hK1
    · simp only [List.length_cons]
      push_cast
      have : wtL (Y :: y') ≤ k := by linarith
      linarith

theorem T_step (W : ℕ) (hQ : ∀ W' : ℕ, W' < W → Bk n lam W' ≤ Sk n lam W')
    (u : List (Ix n)) (hu : ∀ p ∈ u, (p.2 : ℕ) ≤ p.1) (hw : wtL u ≤ W)
    (hex : ∀ j : Fin (n + 1), (j : ℕ) < n → u = [(Fin.last n, j)] → wt (Fin.last n, j) < W) :
    Psi lam u ∈ Sk n lam W := by
  have hB : ∀ u : List (Ix n), (∀ p ∈ u, (p.2 : ℕ) ≤ p.1) → wtL u < W →
      Psi lam u ∈ Sk n lam (wtL u) := by
    intro u hu hlt
    have h0' : (0 : ℤ) ≤ wtL u := le_trans (Nat.cast_nonneg _) (wtL_ge_length hu)
    have hk : ((wtL u).toNat : ℤ) = wtL u := Int.toNat_of_nonneg h0'
    have := hQ (wtL u).toNat (by omega) (word_mem_Bk lam hu (le_of_eq hk.symm))
    rwa [hk] at this
  have hP : ∀ l : Fin (n + 1), (l : ℕ) < n → wt (Fin.last n, l) ≤ (W : ℤ) - 1 →
      ract M (e (Fin.last n, l)) lam ∈ Sk n lam (wt (Fin.last n, l)) := by
    intro l hl hwl
    have := hB [(Fin.last n, l)] (by simp only [List.mem_singleton, forall_eq, Fin.val_last]; omega)
      (by simp [wtL]; linarith)
    simpa [Psi_cons, Psi_nil, wtL] using this
  rcases u with _ | ⟨⟨x1, x2⟩, u'⟩
  · rw [Psi_nil]
    exact Sk_mono lam (by exact_mod_cast Nat.zero_le W) (lam_mem_Sk lam)
  · have hX : (x2 : ℕ) ≤ x1 := hu (x1, x2) List.mem_cons_self
    have hu' : ∀ p ∈ u', (p.2 : ℕ) ≤ p.1 := fun p hp => hu p (List.mem_cons_of_mem _ hp)
    have hwX : 1 ≤ wt (x1, x2) := by unfold wt; simp only; omega
    rw [wtL_cons] at hw
    have hlen := wtL_ge_length hu'
    have hm : Psi lam u' ∈ Sk n lam (wtL u') := hB u' hu' (by linarith)
    rw [Psi_cons]
    by_cases hX1 : (x1 : ℕ) < n
    · exact Sk_mono lam (by linarith) (bn_mem_Sk lam (x1, x2) ⟨hX1, hX⟩ hm)
    · have hx1 : x1 = Fin.last n := Fin.ext (by have := x1.isLt; simp; omega)
      subst hx1
      by_cases hX2 : (x2 : ℕ) < n
      · rcases u' with _ | ⟨Z, u''⟩
        · have := hex x2 hX2 rfl
          have := hB [(Fin.last n, x2)] hu (by simp [wtL]; linarith)
          rw [Psi_cons, Psi_nil] at this
          rw [Psi_nil]
          exact Sk_mono lam (by simp [wtL] at hw; simp [wtL]; linarith) this
        · have hl1 : (1 : ℤ) ≤ wtL (Z :: u'') := by
            have := wtL_ge_length hu'
            simp only [List.length_cons] at this
            push_cast at this
            linarith [(Nat.cast_nonneg (u''.length) : (0 : ℤ) ≤ _)]
          exact Sk_mono lam (by linarith)
            (lastrow_mem lam ((W : ℤ) - 1) hP x2 hX2 (by linarith) (by linarith) hm)
      · have hx2 : x2 = Fin.last n := Fin.ext (by have := x2.isLt; simp; omega)
        subst hx2
        have h1' : wt (Fin.last n, Fin.last n) = 1 := by simp [wt]
        rw [h1'] at hw
        exact Sk_mono lam (by linarith) (nn_mem_Sk lam hm)

end DualS

section DualFinal

variable (lam : Module.Dual ℂ M) (c : Fin n → ℂ)
  (h0 : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < j → ∀ m : M, lam ⁅single i j (1 : ℂ), m⁆ = 0)
  (h1 : ∀ i : Fin n, ∀ m : M, lam ⁅single i.castSucc i.succ (1 : ℂ), m⁆ = c i * lam m)

include h0 h1 in
theorem Psi_upper (up : List (Ix n)) (hup : ∀ p ∈ up, (p.1 : ℕ) < p.2) :
    Psi lam up = (up.map (chi c)).prod • lam := by
  induction up with
  | nil => simp [Psi_nil]
  | cons p up ih =>
    rw [Psi_cons, ih (fun q hq => hup q (List.mem_cons_of_mem _ hq)), map_smul,
      r_upper lam c h0 h1 p (hup p List.mem_cons_self), smul_smul, List.map_cons,
      List.prod_cons, mul_comm]

include h0 h1 in
theorem key_word (W : ℕ) (hW : 2 ≤ W) (hQ : ∀ W' : ℕ, W' < W → Bk n lam W' ≤ Sk n lam W')
    (l : Fin (n + 1)) (hwl : wt (Fin.last n, l) = W) (w : List (Ix n)) (hw : wtL w ≤ W) :
    Psi lam w - ((w.map (phi c l)).prod).snd • ract M (e (Fin.last n, l)) lam ∈ Sk n lam W := by
  set bp := w.filter (fun p => decide ((p.2 : ℕ) ≤ p.1)) with hbpd
  set up := w.filter (fun p => !decide ((p.2 : ℕ) ≤ p.1)) with hupd
  have hperm : (bp ++ up).Perm w := List.filter_append_perm _ _
  have hbp : ∀ p ∈ bp, (p.2 : ℕ) ≤ p.1 := fun p hp => by
    simpa using (List.mem_filter.mp hp).2
  have hup : ∀ p ∈ up, (p.1 : ℕ) < p.2 := fun p hp => by
    have := (List.mem_filter.mp hp).2
    simp at this
    omega
  have hW1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ W)]
    simp
  have hd' : Psi lam w - Psi lam (bp ++ up) ∈ Sk n lam W := by
    have hd := perm_diff lam c h0 h1 hperm.symm
    have h2 : Bk n lam (wtL w - 1) ≤ Bk n lam ((W - 1 : ℕ) : ℤ) :=
      Bk_mono lam (by rw [hW1]; linarith)
    exact Sk_mono lam (by rw [hW1]; linarith) (hQ (W - 1) (by omega) (h2 hd))
  have hσ : (w.map (phi c l)).prod =
      (bp.map (phi c l)).prod * TrivSqZeroExt.inl ((up.map (chi c)).prod) := by
    rw [← (hperm.map (phi c l)).prod_eq, List.map_append, List.prod_append, prod_upper c l up hup]
  have hact : Psi lam (bp ++ up) = (up.map (chi c)).prod • Psi lam bp := by
    rw [Psi_append, Psi_upper lam c h0 h1 up hup, map_smul]
    rfl
  rw [hσ, DualNumber.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, mul_zero, zero_add]
  set a := (up.map (chi c)).prod with had
  have hsplit : Psi lam w - (((bp.map (phi c l)).prod).snd * a) • ract M (e (Fin.last n, l)) lam =
      (Psi lam w - Psi lam (bp ++ up)) +
        (a • Psi lam bp - (((bp.map (phi c l)).prod).snd * a) • ract M (e (Fin.last n, l)) lam) := by
    rw [hact]
    abel
  rw [hsplit]
  refine add_mem hd' ?_
  by_cases ha : a = 0
  · simp [ha]
  · have hchi : ∀ p ∈ up, chi c p ≠ 0 := by
      intro p hp h
      apply ha
      rw [had, List.prod_eq_zero_iff]
      exact h ▸ List.mem_map_of_mem hp
    have hup0 : wtL up = 0 := by
      unfold wtL
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact chi_wt (hchi p hp)
    have hwb : wtL bp ≤ W := by
      rw [← wtL_perm hperm, wtL_append, hup0] at hw
      linarith
    rw [snd_lower c l bp hbp]
    split_ifs with hb
    · rw [hb, Psi_cons, Psi_nil, one_mul, sub_self]
      exact zero_mem _
    · rw [zero_mul, zero_smul, sub_zero]
      refine Submodule.smul_mem _ _ (T_step lam W hQ bp hbp hwb fun j hj hbj => ?_)
      have hle : wt (Fin.last n, j) ≤ W := by
        rw [hbj] at hwb
        simpa [wtL] using hwb
      refine lt_of_le_of_ne hle fun heq => hb ?_
      rw [hbj]
      have : j = l := by
        rw [← hwl, wt_last, wt_last] at heq
        exact Fin.ext (by omega)
      rw [this]

include h0 h1 in
theorem key_span (W : ℕ) (hW : 2 ≤ W) (hQ : ∀ W' : ℕ, W' < W → Bk n lam W' ≤ Sk n lam W')
    (l : Fin (n + 1)) (hwl : wt (Fin.last n, l) = W) {x : FreeAlgebra ℂ (Ix n)}
    (hx : x ∈ Wsp n W) :
    ract M (toU n x) lam - (toPhi c l x).snd • ract M (e (Fin.last n, l)) lam ∈ Sk n lam W := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [toU_fw, toPhi_fw]
    have := key_word lam c h0 h1 W hW hQ l hwl w.reverse (by rwa [wtL_reverse])
    rwa [show Psi lam w.reverse = ract M (wprod w) lam by simp [Psi], List.map_reverse,
      List.prod_reverse] at this
  | zero => simp [ract_zero]
  | add x y _ _ hx hy =>
    have : ract M (toU n (x + y)) lam -
        (toPhi c l (x + y)).snd • ract M (e (Fin.last n, l)) lam =
        (ract M (toU n x) lam - (toPhi c l x).snd • ract M (e (Fin.last n, l)) lam) +
          (ract M (toU n y) lam - (toPhi c l y).snd • ract M (e (Fin.last n, l)) lam) := by
      simp only [map_add, ract_add, TrivSqZeroExt.snd_add, add_smul]
      abel
    rw [this]
    exact add_mem hx hy
  | smul a x _ hx =>
    have : ract M (toU n (a • x)) lam -
        (toPhi c l (a • x)).snd • ract M (e (Fin.last n, l)) lam =
        a • (ract M (toU n x) lam - (toPhi c l x).snd • ract M (e (Fin.last n, l)) lam) := by
      simp only [map_smul, ract_smul, TrivSqZeroExt.snd_smul, smul_eq_mul, mul_smul, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ a hx

include h0 h1 in
theorem P_step (hc : ∀ i, c i ≠ 0) (W : ℕ) (hW : 2 ≤ W)
    (hQ : ∀ W' : ℕ, W' < W → Bk n lam W' ≤ Sk n lam W') (l : Fin (n + 1))
    (hwl : wt (Fin.last n, l) = W) : ract M (e (Fin.last n, l)) lam ∈ Sk n lam W := by
  have hk := key_span lam c h0 h1 W hW hQ l hwl (trace_mem W)
  rw [toU_trace, toPhi_trace, trace_snd c l W (by omega), Nc_pow] at hk
  have hn : ((Fin.last n : Fin (n + 1)) : ℕ) = l + (W - 1) := by
    rw [wt_last] at hwl
    simp only [Fin.val_last]
    omega
  rw [ite_eq_left hn] at hk
  have hWn : W ≤ n + 1 := by
    rw [wt_last] at hwl
    omega
  have hg : ract M (gelT n W) lam ∈ Sk n lam W := by
    have := gen_mem_Sk (n := n) lam (y := []) (by simp) [W] (by simp; omega) (k := W)
      (by simp [wtL_nil])
    rwa [PsiC_nil, Cprod_singleton, gel_eq (by omega)] at this
  have hσ := sub_mem hg hk
  rw [sub_sub_cancel] at hσ
  set σ : ℂ := (W : ℂ) * ∏ t ∈ Finset.range (W - 1), cc c (l + t) with hσd
  have hσ0 : σ ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (by omega : W ≠ 0)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hlt : (l : ℕ) + t < n := by
      rw [Fin.val_last] at hn
      omega
    unfold cc
    rw [dite_eq_left hlt]
    exact hc _
  have := Submodule.smul_mem _ σ⁻¹ hσ
  rwa [smul_smul, inv_mul_cancel₀ hσ0, one_smul] at this

include h0 h1 in
theorem main_Q (hc : ∀ i, c i ≠ 0) (W : ℕ) : Bk n lam W ≤ Sk n lam W := by
  induction W using Nat.strong_induction_on with
  | _ W hQ =>
  apply Submodule.span_le.mpr
  rintro m ⟨u, hu, hw, rfl⟩
  have hle : ∀ j : Fin (n + 1), u = [(Fin.last n, j)] → wt (Fin.last n, j) ≤ W := by
    intro j hj
    rw [hj] at hw
    simpa [wtL] using hw
  by_cases hex : ∃ l : Fin (n + 1), (l : ℕ) < n ∧ wt (Fin.last n, l) = W
  · obtain ⟨l, hl, hwl⟩ := hex
    have hW : 2 ≤ W := by
      rw [wt_last] at hwl
      omega
    by_cases hb : u = [(Fin.last n, l)]
    · rw [hb, Psi_cons, Psi_nil]
      exact P_step lam c h0 h1 hc W hW hQ l hwl
    · refine T_step lam W hQ u hu hw fun j hj hbj => lt_of_le_of_ne (hle j hbj) fun heq => hb ?_
      have : j = l := by
        rw [← hwl, wt_last, wt_last] at heq
        exact Fin.ext (by omega)
      rw [hbj, this]
  · exact T_step lam W hQ u hu hw fun j hj hbj =>
      lt_of_le_of_ne (hle j hbj) fun heq => hex ⟨j, hj, heq⟩

end DualFinal

theorem Cprod_mem_adjoin (cs : List ℕ) (hcs : ∀ j ∈ cs, 1 ≤ j ∧ j ≤ n + 1) :
    Cprod n cs ∈ Algebra.adjoin ℂ (gel n '' Set.Icc 1 (n + 1)) := by
  induction cs with
  | nil => exact (Algebra.adjoin ℂ _).one_mem
  | cons k cs ih =>
    rw [Cprod, List.map_cons, List.prod_cons, ← Cprod]
    exact (Algebra.adjoin ℂ _).mul_mem
      (Algebra.subset_adjoin ⟨k, hcs k List.mem_cons_self, rfl⟩)
      (ih fun j hj => hcs j (List.mem_cons_of_mem _ hj))

theorem kirLieDual {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Lg n) M]
    [LieModule ℂ (Lg n) M] (lam : M →ₗ[ℂ] ℂ) (c : Fin n → ℂ) (hc : ∀ i, c i ≠ 0)
    (h0 : ∀ i j : Fin (n + 1), (i : ℕ) + 1 < j → ∀ m : M, lam ⁅Matrix.single i j (1 : ℂ), m⁆ = 0)
    (h1 : ∀ i : Fin n, ∀ m : M,
      lam ⁅Matrix.single i.castSucc i.succ (1 : ℂ), m⁆ = c i * lam m) (x : Ug n) :
    lam ∘ₗ kirAct n M x ∈ Submodule.span ℂ {μ | ∃ y ∈ (blkU n).range,
      ∃ z ∈ Algebra.adjoin ℂ (gel n '' Set.Icc 1 (n + 1)), μ = lam ∘ₗ kirAct n M (z * y)} := by
  set T := Submodule.span ℂ {μ | ∃ y ∈ (blkU n).range,
      ∃ z ∈ Algebra.adjoin ℂ (gel n '' Set.Icc 1 (n + 1)), μ = lam ∘ₗ kirAct n M (z * y)}
  have hS : ∀ k : ℤ, Sk n lam k ≤ T := by
    intro k
    apply Submodule.span_le.mpr
    rintro m ⟨y, hy, cs, hcs, -, rfl⟩
    refine Submodule.subset_span ⟨wprod y.reverse, wprod_mem_range y.reverse fun p hp => ?_,
      Cprod n cs, Cprod_mem_adjoin cs hcs, rfl⟩
    rw [List.mem_reverse] at hp
    exact ⟨(hy p hp).1, lt_of_le_of_lt (hy p hp).2 (hy p hp).1⟩
  set Big : Submodule ℂ (Module.Dual ℂ M) := Submodule.span ℂ
    {μ | ∃ u : List (Ix n), (∀ p ∈ u, (p.2 : ℕ) ≤ p.1) ∧ μ = Psi lam u}
  have hBk : ∀ k : ℤ, Bk n lam k ≤ Big := by
    intro k
    apply Submodule.span_le.mpr
    rintro m ⟨u, hu, -, rfl⟩
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  have hBig : Big ≤ T := by
    apply Submodule.span_le.mpr
    rintro m ⟨u, hu, rfl⟩
    have h0' : (0 : ℤ) ≤ wtL u := le_trans (Nat.cast_nonneg _) (wtL_ge_length hu)
    have hk : ((wtL u).toNat : ℤ) = wtL u := Int.toNat_of_nonneg h0'
    exact hS _ (main_Q lam c h0 h1 hc (wtL u).toNat (word_mem_Bk lam hu (le_of_eq hk.symm)))
  have hletter : ∀ r : Ix n, ∀ μ ∈ Big, ract M (e r) μ ∈ Big := by
    intro r μ hμ
    induction hμ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact hBk _ (letter_mem lam c h0 h1 r (word_mem_Bk lam hu (le_refl _)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  have hstab : ∀ g : Ug n, ∀ μ ∈ Big, ract M g μ ∈ Big := by
    intro g
    induction g using uea_ind with
    | halg r =>
      intro μ hμ
      have : ract M (algebraMap ℂ (Ug n) r) μ = r • μ := by
        ext m
        simp [ract_apply, AlgHom.commutes, Module.algebraMap_end_apply]
      rw [this]
      exact Submodule.smul_mem _ r hμ
    | hι x =>
      intro μ hμ
      rw [ι_eq_sum, ract_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [ract_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [ract_smul]
      exact Submodule.smul_mem _ _ (hletter _ μ hμ)
    | hmul a b ha hb =>
      intro μ hμ
      rw [ract_mul]
      exact hb _ (ha μ hμ)
    | hadd a b ha hb =>
      intro μ hμ
      rw [ract_add]
      exact add_mem (ha μ hμ) (hb μ hμ)
  have hlam : lam ∈ Big := by
    have := Submodule.subset_span (R := ℂ) (s := {μ | ∃ u : List (Ix n),
      (∀ p ∈ u, (p.2 : ℕ) ≤ p.1) ∧ μ = Psi lam u}) ⟨[], by simp, rfl⟩
    rwa [Psi_nil] at this
  exact hBig (hstab x lam hlam)

end Selberg.Automorphic.Arch.KirLie
