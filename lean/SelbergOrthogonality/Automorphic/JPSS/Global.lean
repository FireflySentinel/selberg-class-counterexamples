module

public import SelbergOrthogonality.Automorphic.JPSS.WInt
public import SelbergOrthogonality.Automorphic.JPSS.Factor
public import SelbergOrthogonality.Automorphic.RS.Expansion
public import SelbergOrthogonality.Automorphic.Arch.IwasawaA

@[expose] public section

noncomputable section

open MeasureTheory Filter QuotientGroup
open scoped ComplexConjugate

namespace Selberg.Automorphic.JPSS

open Selberg Selberg.Automorphic Selberg.Automorphic.RS Selberg.Automorphic.Measure
open Selberg.Automorphic.Cusp Selberg.Automorphic.Arch

variable {m k n : ℕ}

section tower

open Classical in
def levP (φ : AdelicGL n → ℂ) (g : AdelicGL n) (p i : ℕ) (γ : GL (Fin n) ℚ) : ℂ :=
  if γ ∈ Hj (n := n) p then sA φ (n - 1 - i) (γ • g) else 0

theorem levP_of_mem {φ : AdelicGL n → ℂ} {g : AdelicGL n} {p i : ℕ} (hp : p + 1 ≤ n)
    {γ : GL (Fin n) ℚ} (hγ : γ ∈ Hj (n := n) p) : levP φ g p i γ = lev φ g i γ := by
  unfold levP lev
  rw [ite_eq_left hγ, ite_eq_left (Hj_mono (by omega) hγ)]

theorem levP_of_not_mem {φ : AdelicGL n → ℂ} {g : AdelicGL n} {p i : ℕ} {γ : GL (Fin n) ℚ}
    (hγ : γ ∉ Hj (n := n) p) : levP φ g p i γ = 0 := by
  unfold levP
  rw [ite_eq_right hγ]

theorem levP_inv {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (g : AdelicGL n) {p i : ℕ} (hi : i ≤ p)
    (hp : p + 1 ≤ n) : ∀ h ∈ Hj (n := n) i, ∀ γ, levP φ g p i (h * γ) = levP φ g p i γ := by
  intro h hh γ
  have hhP : h ∈ Hj (n := n) p := Hj_mono hi hh
  by_cases hγ : γ ∈ Hj (n := n) p
  · unfold levP
    rw [ite_eq_left (mul_mem hhP hγ), ite_eq_left hγ, mul_smul, sA_Hj hφ (by omega) hh]
  · have : h * γ ∉ Hj (n := n) p := fun h' => hγ (by
      have := mul_mem (inv_mem hhP) h'
      rwa [inv_mul_cancel_left] at this)
    rw [levP_of_not_mem this, levP_of_not_mem hγ]

theorem levP_top {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (g : AdelicGL n) {p : ℕ}
    (hp : p + 1 ≤ n) :
    HasSum (fun c : Quotient (rightRel (Hj (n := n) p)) => levP φ g p p c.out)
      (sA φ (n - 1 - p) g) := by
  classical
  have hc : ∀ c : Quotient (rightRel (Hj (n := n) p)),
      levP φ g p p c.out = if c = Quotient.mk _ 1 then sA φ (n - 1 - p) g else 0 := by
    intro c
    by_cases hc : c.out ∈ Hj (n := n) p
    · have hc1 : c = Quotient.mk _ 1 := by
        rw [← Quotient.out_eq c]
        refine Quotient.sound (rightRel_apply.mpr ?_)
        simpa using inv_mem hc
      unfold levP
      rw [ite_eq_left hc, ite_eq_left hc1, sA_Hj hφ (by omega) hc]
    · have hc1 : c ≠ Quotient.mk _ 1 := by
        intro h1
        apply hc
        have h2 := out_rel_mk (S := Hj (n := n) p) (1 : GL (Fin n) ℚ)
        rw [← h1] at h2
        simpa using inv_mem h2
      rw [levP_of_not_mem hc, ite_eq_right hc1]
  simp_rw [hc]
  exact hasSum_ite_eq _ _

theorem levP_fib {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) (g : AdelicGL n) {p i : ℕ} (hi : i + 1 ≤ p)
    (hp : p + 1 ≤ n) (γ : GL (Fin n) ℚ) :
    HasSum (fun c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))) =>
      levP φ g p i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ)) (levP φ g p (i + 1) γ) ∧
    Summable (fun c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))) =>
      ‖levP φ g p i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ)‖) := by
  by_cases hγ : γ ∈ Hj (n := n) p
  · have e : ∀ c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))),
        levP φ g p i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ) =
          lev φ g i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ) :=
      fun c => levP_of_mem hp (mul_mem (Hj_mono hi (c.out).2) hγ)
    simp_rw [e, levP_of_mem hp hγ]
    exact lev_fib hφ hsm hz g (by omega) γ
  · have h0 : ∀ c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))),
        levP φ g p i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ) = 0 := by
      intro c
      refine levP_of_not_mem fun h' => hγ ?_
      have := mul_mem (inv_mem (Hj_mono hi (c.out).2)) h'
      rwa [inv_mul_cancel_left] at this
    simp_rw [h0, levP_of_not_mem hγ, norm_zero]
    exact ⟨hasSum_zero, summable_zero⟩

theorem levP_summable {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) {p : ℕ} (hp : p + 1 ≤ n) (g : AdelicGL n)
    (hs : Summable fun c : Quotient (rightRel (Hj (n := n) 0)) => ‖levP φ g p 0 c.out‖) :
    ∀ i, i ≤ p → Summable fun c : Quotient (rightRel (Hj (n := n) i)) => ‖levP φ g p i c.out‖
  | 0, _ => hs
  | i + 1, hi => by
    have ih := levP_summable hφ hsm hz hp g hs i (by omega)
    refine summable_tower_base (Hj_mono (Nat.le_succ i)) (levP_inv hφ g (by omega) hp)
      (fun γ => (levP_fib hφ hsm hz g (by omega) hp γ).2) (fun γ => ?_) ih
    obtain ⟨H1, H2⟩ := levP_fib hφ hsm hz g (i := i) (by omega) hp γ
    rw [← H1.tsum_eq]
    exact norm_tsum_le_tsum_norm H2

theorem levP_hasSum {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) {p : ℕ} (hp : p + 1 ≤ n) (g : AdelicGL n)
    (hs : Summable fun c : Quotient (rightRel (Hj (n := n) 0)) => ‖levP φ g p 0 c.out‖) :
    ∀ l i, i + l = p →
      HasSum (fun c : Quotient (rightRel (Hj (n := n) i)) => levP φ g p i c.out)
        (sA φ (n - 1 - p) g)
  | 0, i, hl => by
    obtain rfl : i = p := by omega
    exact levP_top hφ g hp
  | l + 1, i, hl => by
    have ih := levP_hasSum hφ hsm hz hp g hs l (i + 1) (by omega)
    exact hasSum_tower (Hj_mono (Nat.le_succ i)) (levP_inv hφ g (by omega) hp) ih
      (fun γ => (levP_fib hφ hsm hz g (by omega) hp γ).1)
      (levP_summable hφ hsm hz hp g hs i (by omega))

theorem whit_expansionP {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) {p : ℕ} (hp : p + 1 ≤ n) (g : AdelicGL n)
    (hs : Summable fun c : {c : Cos (Hj (n := n) 0) // rep c ∈ Hj (n := n) p} =>
      ‖whit φ (rep c.1 • g)‖) :
    HasSum (fun c : {c : Cos (Hj (n := n) 0) // rep c ∈ Hj (n := n) p} =>
      whit φ (rep c.1 • g)) (sA φ (n - 1 - p) g) := by
  classical
  have hw : ∀ c : Cos (Hj (n := n) 0), levP φ g p 0 c.out =
      if rep c ∈ Hj (n := n) p then whit φ (rep c • g) else 0 := by
    intro c
    unfold levP
    show (if rep c ∈ Hj (n := n) p then sA φ (n - 1 - 0) (rep c • g) else 0) = _
    split_ifs
    · rw [whit_eq_sA hφ, sA_last (by omega), Nat.sub_zero]
    · rfl
  set s : Set (Cos (Hj (n := n) 0)) := {c | rep c ∈ Hj (n := n) p} with hsdef
  have hsupp : Function.support (fun c : Cos (Hj (n := n) 0) => levP φ g p 0 c.out) ⊆ s := by
    intro c hc
    by_contra h'
    apply hc
    show levP φ g p 0 c.out = 0
    rw [hw, ite_eq_right (show ¬ rep c ∈ Hj (n := n) p from h')]
  have hs0 : Summable fun c : Cos (Hj (n := n) 0) => ‖levP φ g p 0 c.out‖ := by
    refine ((Subtype.val_injective (p := fun c : Cos (Hj (n := n) 0) =>
      rep c ∈ Hj (n := n) p)).summable_iff (f := fun c : Cos (Hj (n := n) 0) =>
      ‖levP φ g p 0 c.out‖) (fun c hc => ?_)).mp ?_
    · have : c ∉ s := fun h' => hc ⟨⟨c, h'⟩, rfl⟩
      rw [norm_eq_zero]
      by_contra h''
      exact this (hsupp h'')
    · refine hs.congr fun c => ?_
      simp only [Function.comp_apply]
      rw [hw, ite_eq_left c.2]
  have H := levP_hasSum hφ hsm hz hp g hs0 p 0 (by omega)
  have H2 := (hasSum_subtype_iff_of_support_subset hsupp).mpr H
  refine H2.congr_fun fun c => ?_
  simp only [Function.comp_apply]
  rw [hw, ite_eq_left (show rep c.1 ∈ Hj (n := n) p from c.2)]

end tower

section blkcos

theorem natAdd_of_le {r : Fin (m + k)} (hr : m ≤ (r : ℕ)) : ∃ r' : Fin k, r = Fin.natAdd m r' :=
  ⟨⟨r - m, by have := r.isLt; omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩

theorem castAdd_of_lt {r : Fin (m + k)} (hr : (r : ℕ) < m) : ∃ r' : Fin m, r = Fin.castAdd k r' :=
  ⟨⟨r, hr⟩, Fin.ext rfl⟩

theorem blk_mem_Hj (A : GL (Fin m) ℚ) : blk ℚ m k A ∈ Hj (n := m + k) m := by
  rw [mem_Hj]
  intro r c hr _
  obtain ⟨r', rfl⟩ := natAdd_of_le hr
  rw [coe_blk]
  induction c using Fin.addCases with
  | left c' =>
    rw [blkM_nc, ite_eq_right]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := c'.isLt
    omega
  | right c' =>
    rw [blkM_nn, Matrix.one_apply]
    by_cases h : r' = c'
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right fun e => h ((Fin.natAdd_inj m).mp e)]

theorem blk_mem_Hj0 {A : GL (Fin m) ℚ} (hA : A ∈ Hj (n := m) 0) :
    blk ℚ m k A ∈ Hj (n := m + k) 0 := by
  rw [mem_Hj] at hA ⊢
  intro r c _ hc
  by_cases hr : m ≤ (r : ℕ)
  · exact (mem_Hj.mp (blk_mem_Hj (k := k) A)) r c hr hc
  · obtain ⟨r', rfl⟩ := castAdd_of_lt (k := k) (by omega : (r : ℕ) < m)
    have hcm : (c : ℕ) < m := by
      have := Fin.le_def.mp hc
      simp only [Fin.val_castAdd] at this
      have := r'.isLt
      omega
    obtain ⟨c', rfl⟩ := castAdd_of_lt (k := k) hcm
    have hc' : c' ≤ r' := by
      rw [Fin.le_def] at hc ⊢
      simpa using hc
    rw [coe_blk, blkM_cc, hA r' c' (Nat.zero_le _) hc']
    by_cases h : r' = c'
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right fun e => h (Fin.castAdd_inj.mp e)]

theorem of_blk_mem_Hj0 {A : GL (Fin m) ℚ} (hA : blk ℚ m k A ∈ Hj (n := m + k) 0) :
    A ∈ Hj (n := m) 0 := by
  rw [mem_Hj] at hA ⊢
  intro r c _ hc
  have := hA (Fin.castAdd k r) (Fin.castAdd k c) (Nat.zero_le _)
    (by rw [Fin.le_def] at hc ⊢; simpa using hc)
  rw [coe_blk, blkM_cc] at this
  rw [this]
  by_cases h : r = c
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (Fin.castAdd_inj.mp e)]

theorem rep_mk_mem {H K : Subgroup (GL (Fin n) ℚ)} (hHK : H ≤ K) {x : GL (Fin n) ℚ}
    (hx : x ∈ K) : rep (Quotient.mk (rightRel H) x : Cos H) ∈ K := by
  have h := out_rel_mk (S := H) x
  have e : rep (Quotient.mk (rightRel H) x : Cos H) =
      (x * (Quotient.mk (rightRel H) x).out⁻¹)⁻¹ * x := by
    rw [Measure.rep]
    group
  rw [e]
  exact mul_mem (inv_mem (hHK h)) hx

theorem rep_mk {H : Subgroup (GL (Fin n) ℚ)} (x : GL (Fin n) ℚ) :
    ∃ u ∈ H, rep (Quotient.mk (rightRel H) x : Cos H) = u * x :=
  ⟨_, inv_mem (out_rel_mk (S := H) x), by rw [Measure.rep]; group⟩

theorem whit_Hj0 {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ Hj (n := n) 0) (g : AdelicGL n) : whit φ (γ • g) = whit φ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : γ = 1 := Units.ext (Matrix.ext fun i _ => i.elim0)
    rw [this, one_smul]
  · rw [whit_eq_sA hφ, whit_eq_sA hφ, sA_last hn, sA_last hn, sA_Hj hφ (by omega) hγ]

theorem rationalPoint_blk (γ : GL (Fin m) ℚ) :
    rationalPoint (blk ℚ m k γ) = iota m k (rationalPoint γ) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · exact blkM_map (k := k) (algebraMap ℚ ℝ) (γ : Matrix (Fin m) (Fin m) ℚ)
  · exact blkM_map (k := k) (algebraMap ℚ FiniteAdeles) (γ : Matrix (Fin m) (Fin m) ℚ)

theorem blk_smul_iota (γ : GL (Fin m) ℚ) (h : AdelicGL m) :
    blk ℚ m k γ • iota m k h = iota m k (γ • h) := by
  rw [smul_def, smul_def, map_mul, rationalPoint_blk]

def cosBlk (k : ℕ) (c : Cos (Hj (n := m) 0)) :
    {c : Cos (Hj (n := m + k) 0) // rep c ∈ Hj (n := m + k) m} :=
  ⟨Quotient.mk _ (blk ℚ m k (rep c)), rep_mk_mem (Hj_mono (Nat.zero_le m)) (blk_mem_Hj (rep c))⟩

theorem cosBlk_injective : Function.Injective (cosBlk (m := m) k) := by
  intro c c' h
  have h1 := rightRel_apply.mp (Quotient.exact (congrArg Subtype.val h))
  rw [← map_inv, ← map_mul] at h1
  rw [← Quotient.out_eq c, ← Quotient.out_eq c']
  exact Quotient.sound (rightRel_apply.mpr (of_blk_mem_Hj0 h1))

theorem exists_blk {γ : GL (Fin (m + k)) ℚ} (hγ : γ ∈ Hj (n := m + k) m) :
    ∃ A : GL (Fin m) ℚ, γ * (blk ℚ m k A)⁻¹ ∈ Hj (n := m + k) 0 := by
  have hγ' : γ⁻¹ ∈ Hj (n := m + k) m := inv_mem hγ
  rw [mem_Hj] at hγ hγ'
  set M := (γ : Matrix (Fin (m + k)) (Fin (m + k)) ℚ) with hM
  set M' := ((γ⁻¹ : GL (Fin (m + k)) ℚ) : Matrix (Fin (m + k)) (Fin (m + k)) ℚ) with hM'
  have hlt : ∀ (l : Fin k) (j : Fin m), Fin.castAdd k j < Fin.natAdd m l := fun l j => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    have := j.isLt
    omega
  have hz : ∀ (l : Fin k) (j : Fin m), M' (Fin.natAdd m l) (Fin.castAdd k j) = 0 := fun l j =>
    hγ'.zero_of_lt (by simp) (hlt l j)
  have hz0 : ∀ (l : Fin k) (j : Fin m), M (Fin.natAdd m l) (Fin.castAdd k j) = 0 := fun l j =>
    hγ.zero_of_lt (by simp) (hlt l j)
  have hMM' : M * M' = 1 := by rw [hM, hM', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hM'M : M' * M = 1 := by rw [hM, hM', ← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨A0, hA0⟩ : ∃ A0 : Matrix (Fin m) (Fin m) ℚ,
      ∀ i j, A0 i j = M (Fin.castAdd k i) (Fin.castAdd k j) := ⟨fun i j => _, fun _ _ => rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Matrix (Fin m) (Fin m) ℚ,
      ∀ i j, A1 i j = M' (Fin.castAdd k i) (Fin.castAdd k j) := ⟨fun i j => _, fun _ _ => rfl⟩
  have hone : ∀ i j : Fin m, (1 : Matrix (Fin (m + k)) (Fin (m + k)) ℚ) (Fin.castAdd k i)
      (Fin.castAdd k j) = (1 : Matrix (Fin m) (Fin m) ℚ) i j := fun i j => by
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right fun e => h (Fin.castAdd_inj.mp e)]
  have h01 : A0 * A1 = 1 := by
    ext i j
    have e := congrFun (congrFun hMM' (Fin.castAdd k i)) (Fin.castAdd k j)
    rw [Matrix.mul_apply, Fin.sum_univ_add] at e
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at e
    rw [Matrix.mul_apply, ← hone, ← e]
    simp only [hA0, hA1]
  have h10 : A1 * A0 = 1 := by
    ext i j
    have e := congrFun (congrFun hM'M (Fin.castAdd k i)) (Fin.castAdd k j)
    rw [Matrix.mul_apply, Fin.sum_univ_add] at e
    simp only [hz0, mul_zero, Finset.sum_const_zero, add_zero] at e
    rw [Matrix.mul_apply, ← hone, ← e]
    simp only [hA0, hA1]
  refine ⟨⟨A0, A1, h01, h10⟩, ?_⟩
  rw [mem_Hj, Units.val_mul, ← map_inv, coe_blk]
  change UT 0 (M * blkM ℚ m k A1)
  intro r c _ hc
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  induction c using Fin.addCases with
  | left c' =>
    simp only [blkM_cc, blkM_nc, mul_zero, Finset.sum_const_zero, add_zero]
    induction r using Fin.addCases with
    | left r' =>
      have e := congrFun (congrFun h01 r') c'
      rw [Matrix.mul_apply] at e
      simp only [hA0] at e
      rw [e, ← hone, Matrix.one_apply]
    | right r' =>
      simp only [hz0, zero_mul, Finset.sum_const_zero]
      rw [ite_eq_right]
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      have := c'.isLt
      omega
  | right c' =>
    simp only [blkM_cn, blkM_nn, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    induction r using Fin.addCases with
    | left r' =>
      exfalso
      have := Fin.le_def.mp hc
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      have := r'.isLt
      omega
    | right r' =>
      exact hγ (Fin.natAdd m r') (Fin.natAdd m c') (by simp) hc

theorem cosBlk_surjective : Function.Surjective (cosBlk (m := m) k) := by
  rintro ⟨c, hc⟩
  obtain ⟨A, hA⟩ := exists_blk hc
  refine ⟨Quotient.mk _ A, Subtype.ext ?_⟩
  show Quotient.mk _ (blk ℚ m k (rep (Quotient.mk _ A : Cos (Hj (n := m) 0)))) = c
  obtain ⟨u, hu, e⟩ := rep_mk (H := Hj (n := m) 0) A
  rw [e, map_mul, ← Quotient.out_eq c]
  refine Quotient.sound (rightRel_apply.mpr ?_)
  rw [mul_inv_rev, ← mul_assoc]
  exact mul_mem hA (inv_mem (blk_mem_Hj0 hu))

theorem jproj_eq_sA {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hk : k - 1 ≤ n) (g : AdelicGL n) :
    jproj k φ g = sA φ (k - 1) g := by
  have hex := perR_of hφ g.2
  unfold jproj projR
  rw [dite_eq_left hex, sA, mstage_eq (Classical.choose_spec hex).1
    (Classical.choose_spec hex).2 (hφ.cont g.2) (k - 1) hk]

theorem jproj_hasSum (hk : 0 < k) {φ : AdelicGL (m + k) → ℂ} (hφ : WhitOK φ)
    (hsm : RealSmooth φ) (hcusp : IsCuspForm φ) (h : AdelicGL m)
    (hs : Summable fun c : Cos (Hj (n := m) 0) => whit φ (iota m k (rep c • h))) :
    HasSum (fun c : Cos (Hj (n := m) 0) => whit φ (iota m k (rep c • h)))
      (jproj k φ (iota m k h)) := by
  set E := Equiv.ofBijective (cosBlk (m := m) k) ⟨cosBlk_injective, cosBlk_surjective⟩
  have hval : ∀ c, whit φ (rep (E c).1 • iota m k h) = whit φ (iota m k (rep c • h)) := by
    intro c
    show whit φ (rep (Quotient.mk _ (blk ℚ m k (rep c)) : Cos (Hj (n := m + k) 0)) •
      iota m k h) = _
    obtain ⟨u, hu, e⟩ := rep_mk (H := Hj (n := m + k) 0) (blk ℚ m k (rep c))
    rw [e, mul_smul, whit_Hj0 hφ hu, blk_smul_iota]
  have hs2 : Summable fun c : {c : Cos (Hj (n := m + k) 0) // rep c ∈ Hj (n := m + k) m} =>
      ‖whit φ (rep c.1 • iota m k h)‖ := by
    refine (E.summable_iff (f := fun c : {c : Cos (Hj (n := m + k) 0) //
      rep c ∈ Hj (n := m + k) m} => ‖whit φ (rep c.1 • iota m k h)‖)).mp ?_
    refine (summable_norm_iff.mpr hs).congr fun c => ?_
    simp only [Function.comp_apply, hval]
  have H := whit_expansionP hφ hsm (fun _ g hd => fc_zero hφ hcusp hd g) (p := m) (by omega)
    (iota m k h) hs2
  have e : m + k - 1 - m = k - 1 := by omega
  rw [e] at H
  rw [jproj_eq_sA hφ (by omega)]
  convert (E.hasSum_iff (f := fun c : {c : Cos (Hj (n := m + k) 0) //
    rep c ∈ Hj (n := m + k) m} => whit φ (rep c.1 • iota m k h))).mpr H using 1
  funext c
  exact (hval c).symm

end blkcos

section iotaW

def extV {R : Type*} [Zero R] (k : ℕ) (a : Fin m → R) : Fin (m + k) → R :=
  Fin.addCases (motive := fun _ => R) a fun _ => 0

@[simp] theorem extV_castAdd {R : Type*} [Zero R] (a : Fin m → R) (i : Fin m) :
    extV k a (Fin.castAdd k i) = a i := by
  simp [extV]

@[simp] theorem extV_natAdd {R : Type*} [Zero R] (a : Fin m → R) (i : Fin k) :
    extV k a (Fin.natAdd m i) = 0 := by
  simp [extV]

theorem extV_neg (a : Fin m → ℝ) : extV k (-a) = -extV k a := by
  funext r
  induction r using Fin.addCases <;> simp

theorem castAdd_ne_natAdd (i : Fin m) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd m j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  have := i.isLt
  omega

theorem natAdd_ne_castAdd (i : Fin m) (j : Fin k) : Fin.natAdd m j ≠ Fin.castAdd k i :=
  (castAdd_ne_natAdd i j).symm

theorem blk_colGL {R : Type*} [CommRing R] {c : ℕ} (hc : c < m) (a : Fin m → R) :
    blk R m k (colGL c a) = colGL c (extV k a) := by
  refine Units.ext ?_
  rw [coe_blk, coe_colGL, coe_colGL]
  ext r s
  induction r using Fin.addCases <;> induction s using Fin.addCases <;>
    simp only [blkM_cc, blkM_cn, blkM_nc, blkM_nn, colM, colN, Matrix.add_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.val_castAdd, Fin.val_natAdd, extV_castAdd,
      extV_natAdd, Fin.castAdd_inj, Fin.natAdd_inj, castAdd_ne_natAdd, natAdd_ne_castAdd,
      ite_false] <;>
    split_ifs <;> first | omega | simp_all

theorem lin_extV {c : ℕ} (hc : c < m) (a : Fin m → ℝ) : lin c (extV k a) = lin c a := by
  unfold lin
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, extV_castAdd, extV_natAdd, ite_self,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

theorem whit_colGL {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (c : ℕ) (a : Fin n → ℝ)
    (y : GL (Fin n) ℝ) (κ : GL (Fin n) FiniteAdeles) :
    whit φ (colGL c a * y, κ) = chi c (-a) * whit φ (y, κ) := by
  rw [whit_eq_sA hφ, whit_eq_sA hφ]
  exact sA_colGL_real hφ le_rfl (by omega) a (y, κ)

theorem whit_iota_colGL {φ : AdelicGL (m + k) → ℂ} (hφ : WhitOK φ) (c : ℕ) (a : Fin m → ℝ)
    (y : GL (Fin m) ℝ) (κ : GL (Fin m) FiniteAdeles) :
    whit φ (iota m k (colGL c a * y, κ)) = chi c (-a) * whit φ (iota m k (y, κ)) := by
  by_cases hc : c < m
  · have e : iota m k (colGL c a * y, κ) =
        (colGL c (extV k a) * blk ℝ m k y, blk FiniteAdeles m k κ) := by
      show (blk ℝ m k (colGL c a * y), blk FiniteAdeles m k κ) = _
      rw [map_mul, blk_colGL hc]
    rw [e, whit_colGL hφ, ← extV_neg]
    unfold chi
    rw [lin_extV hc]
    rfl
  · rw [colGL_of_le (by omega), one_mul, chi_of_le (by omega), one_mul]

theorem adNorm_colGL (c : ℕ) (a : Fin m → ℝ) (y : GL (Fin m) ℝ) (κ : GL (Fin m) FiniteAdeles) :
    adNorm ((colGL c a * y, κ) : AdelicGL m) = adNorm ((y, κ) : AdelicGL m) := by
  have e : ((colGL c a * y, κ) : AdelicGL m) = ((colGL c a, 1) : AdelicGL m) * (y, κ) :=
    Prod.ext rfl (one_mul κ).symm
  rw [e, adNorm_mul, Reduce.adNorm_real, coe_colGL, det_colM, abs_one, one_mul]

theorem adNorm_smul (γ : GL (Fin m) ℚ) (x : AdelicGL m) : adNorm (γ • x) = adNorm x := by
  rw [smul_def, adNorm_mul, adNorm_rationalPoint, one_mul]

theorem whit_iota_loc {φ : AdelicGL (m + k) → ℂ} (hφ : WhitOK φ) :
    ∃ U : Subgroup (GL (Fin m) FiniteAdeles), IsOpen (U : Set (GL (Fin m) FiniteAdeles)) ∧
      ∀ x : AdelicGL m, ∀ u ∈ U, whit φ (iota m k (x.1, x.2 * u)) = whit φ (iota m k x) ∧
        adNorm ((x.1, x.2 * u) : AdelicGL m) = adNorm x := by
  obtain ⟨V, hV, hVφ⟩ := hφ.loc
  refine ⟨V.comap (blk FiniteAdeles m k) ⊓ Reduce.Kf m,
    (hV.preimage continuous_blk).inter Reduce.isOpen_Kf, fun x u hu => ⟨?_, ?_⟩⟩
  · have e : iota m k (x.1, x.2 * u) =
        ((iota m k x).1, (iota m k x).2 * blk FiniteAdeles m k u) := by
      show (blk ℝ m k x.1, blk FiniteAdeles m k (x.2 * u)) = _
      rw [map_mul]
      rfl
    rw [e, whit_eq_sA hφ, whit_eq_sA hφ, sA_mem hVφ _ _ hu.1]
  · have e : ((x.1, x.2 * u) : AdelicGL m) = x * ((1, u) : AdelicGL m) :=
      Prod.ext (mul_one _).symm rfl
    rw [e, adNorm_mul, adNorm_of_mem_Kf (x := ((1, u) : AdelicGL m)) hu.2]
    simp

theorem continuous_whit {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) : Continuous (whit φ) := by
  have e : whit φ = sA φ n := funext fun g => whit_eq_sA hφ g
  rw [e]
  exact continuous_sA hφ le_rfl

theorem continuous_expF (k : ℕ) (s : ℂ) : Continuous fun h : AdelicGL m =>
    Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_adNorm.log fun h => (adNorm_pos h).ne')))

theorem norm_expF (k : ℕ) (s : ℂ) (h : AdelicGL m) :
    ‖Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ))‖ =
      adNorm h ^ (s.re - k / 2) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (adNorm_pos h)]
  congr 1
  simp [Complex.mul_re, mul_comm]

theorem rpow_mul_dfac_le {t : ℝ} (ht : 0 < t) (b : ℝ) (N : ℕ) :
    t ^ b * dfac t ^ N ≤ 3 ^ N * (t ^ (b + 2 * N) + t ^ (b - 2 * N)) := by
  have hb := Real.rpow_nonneg ht.le b
  have hd0 : 0 ≤ dfac t := (zero_le_one).trans (one_le_dfac t)
  have ht2 : 0 < t ^ 2 := by positivity
  have e2 : t ^ ((2 : ℝ) * N) = (t ^ 2) ^ N := by
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  rcases le_or_gt 1 t with h1 | h1
  · have hd : dfac t ≤ 3 * t ^ 2 := by
      unfold dfac
      have h3 : 1 ≤ t ^ 2 := one_le_pow₀ h1
      have : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h3
      linarith
    have hp : 0 ≤ t ^ (b - 2 * N) := Real.rpow_nonneg ht.le _
    calc t ^ b * dfac t ^ N ≤ t ^ b * (3 * t ^ 2) ^ N := by gcongr
      _ = 3 ^ N * t ^ (b + 2 * N) := by rw [Real.rpow_add ht, e2, mul_pow]; ring
      _ ≤ _ := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) N]
  · have hd : dfac t ≤ 3 * (t ^ 2)⁻¹ := by
      unfold dfac
      have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le h1.le
      have : 1 ≤ (t ^ 2)⁻¹ := one_le_inv₀ ht2 |>.mpr h3
      linarith
    have hp : 0 ≤ t ^ (b + 2 * N) := Real.rpow_nonneg ht.le _
    calc t ^ b * dfac t ^ N ≤ t ^ b * (3 * (t ^ 2)⁻¹) ^ N := by gcongr
      _ = 3 ^ N * t ^ (b - 2 * N) := by
        rw [Real.rpow_sub ht, e2, mul_pow, inv_pow]
        field_simp
      _ ≤ _ := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) N]

end iotaW

section unipR

theorem inv_nU {F : GL (Fin m) ℝ → ℂ} (hc : ∀ c a y, F (colGL c a * y) = F y)
    (v : OffIdx m → ℝ) (Y : GL (Fin m) ℝ) : F (nU v * Y) = F Y := by
  have key : ∀ j, F (nU (loC j v) * Y) = F Y := by
    intro j
    induction j with
    | zero =>
      have : loC 0 v = 0 := by
        funext q
        simp [loC]
      rw [this, nU_zero_eq, one_mul]
    | succ j ih =>
      have e1 : loC j (loC (j + 1) v) = loC j v := by
        funext q
        unfold loC
        split_ifs <;> first | rfl | omega
      calc F (nU (loC (j + 1) v) * Y) = F (colGL j 0 * nU (loC (j + 1) v) * Y) := by
            rw [colGL_zero, one_mul]
        _ = F (colGL j (0 + pc j (loC (j + 1) v)) * nU (loC j (loC (j + 1) v)) * Y) :=
            F_nU (fun c _ => hc c) 0 _ Y
        _ = F Y := by rw [mul_assoc, hc, e1, ih]
  have hv : loC m v = v := by
    funext q
    unfold loC
    rw [ite_eq_left q.1.col.isLt]
  rw [← hv]
  exact key m

theorem whit_iota_unipSub {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') : ∀ u ∈ unipSub ℚ m, ∀ x, whit φ (iota m k (u • x)) * conj (whit φ' (u • x)) =
      whit φ (iota m k x) * conj (whit φ' x) := by
  intro u hu x
  rw [← Hj_zero_eq_unipSub] at hu
  rw [← blk_smul_iota, whit_Hj0 hφ (blk_mem_Hj0 hu), whit_Hj0 hφ' hu]

theorem whit_iota_unipU {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') : ∀ (u y : GL (Fin m) ℝ) (g : GL (Fin m) FiniteAdeles), UnipU u →
      whit φ (iota m k (u * y, g)) * conj (whit φ' (u * y, g)) =
        whit φ (iota m k (y, g)) * conj (whit φ' (y, g)) := by
  intro u y g hu
  rw [← nU_offC_of_unipU hu]
  refine inv_nU (F := fun y => whit φ (iota m k (y, g)) * conj (whit φ' (y, g)))
    (fun c a y => ?_) _ y
  show whit φ (iota m k (colGL c a * y, g)) * conj (whit φ' (colGL c a * y, g)) = _
  rw [whit_iota_colGL hφ, whit_colGL hφ', map_mul, conj_chi, neg_neg]
  have h1 : chi c (-a) * chi c a = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  linear_combination (whit φ (iota m k (y, g)) * conj (whit φ' (y, g))) * h1

end unipR

section main

theorem jpssInt_eq_jF_of (hk : 0 < k) {φ : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ}
    (hφ : RSGlobal.IsSmoothAuto φ) (hcusp : IsCuspForm φ) (hφ' : IsAutomorphicForm φ')
    {C : ℝ} {N : ℕ} (hb : ∀ h, ‖φ' h‖ ≤ C * dfac (adNorm h) ^ N) {a0 : ℝ}
    (hW : ∀ a, a0 ≤ a → IntegrableOn (fun h => ‖whit φ (iota m k h)‖ * adNorm h ^ a)
      (fundH (unipSub ℚ m)) (haarA m))
    {s : ℂ} (hs : a0 + k / 2 + 2 * N ≤ s.re) :
    IntegrableOn (jF m k (whit φ) (whit φ') s) (fundH (unipSub ℚ m)) (haarA m) ∧
      jpssInt m k φ φ' s =
        ∫ h in fundH (unipSub ℚ m), jF m k (whit φ) (whit φ') s h ∂haarA m := by
  have hw : WhitOK φ := ⟨hφ.rational, hφ.locallyConstant, hφ.realSmooth.continuous⟩
  have hw' := hφ'.whitOK
  rw [← Hj_zero_eq_unipSub] at hW ⊢
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set b : ℝ := s.re - k / 2 with hbdef
  set A : AdelicGL m → ℂ := fun x =>
    whit φ (iota m k x) * Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm x) : ℂ)) with hA
  set β : AdelicGL m → ℝ := fun x => C * dfac (adNorm x) ^ N with hβ
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hb 1)
    have h2 : 0 < dfac (adNorm (1 : AdelicGL m)) ^ N :=
      pow_pos (lt_of_lt_of_le zero_lt_one (one_le_dfac _)) N
    exact nonneg_of_mul_nonneg_left h1 h2
  have hβ0 : ∀ x, 0 ≤ β x := fun x =>
    mul_nonneg hC (pow_nonneg ((zero_le_one).trans (one_le_dfac _)) N)
  have hAcont : Continuous A :=
    ((continuous_whit hw).comp (continuous_iota m k)).mul (continuous_expF k s)
  have hβcont : Continuous β := by
    refine continuous_const.mul (Continuous.pow ?_ N)
    unfold dfac
    exact (continuous_const.add (continuous_adNorm.pow 2)).add
      ((continuous_adNorm.pow 2).inv₀ fun x => (pow_pos (adNorm_pos x) 2).ne')
  have hbound : ∀ x, ‖A x‖ * β x ≤ C * 3 ^ N *
      (‖whit φ (iota m k x)‖ * adNorm x ^ (b + 2 * N) +
        ‖whit φ (iota m k x)‖ * adNorm x ^ (b - 2 * N)) := by
    intro x
    have key := rpow_mul_dfac_le (adNorm_pos x) b N
    have hW0 := norm_nonneg (whit φ (iota m k x))
    show ‖whit φ (iota m k x) * Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm x) : ℂ))‖ *
      (C * dfac (adNorm x) ^ N) ≤ _
    rw [norm_mul, norm_expF]
    calc ‖whit φ (iota m k x)‖ * adNorm x ^ b * (C * dfac (adNorm x) ^ N) =
        C * ‖whit φ (iota m k x)‖ * (adNorm x ^ b * dfac (adNorm x) ^ N) := by ring
      _ ≤ C * ‖whit φ (iota m k x)‖ *
          (3 ^ N * (adNorm x ^ (b + 2 * N) + adNorm x ^ (b - 2 * N))) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg hC hW0)
      _ = _ := by ring
  have hint : IntegrableOn (fun x => ‖A x‖ * β x) (fundH (Hj (n := m) 0)) (haarA m) := by
    refine Integrable.mono' (((hW (b + 2 * N) (by linarith)).add (hW (b - 2 * N) (by linarith))).const_mul
      (C * 3 ^ N)) (hAcont.norm.mul hβcont).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hβ0 x))]
    exact hbound x
  have hβΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, β (γ • x) = β x := fun γ _ x => by
    show C * dfac (adNorm (γ • x)) ^ N = C * dfac (adNorm x) ^ N
    rw [adNorm_smul]
  have hβc : ∀ c a x, β (colGL c a * x.1, x.2) = β x := fun c a x => by
    obtain ⟨y, κ⟩ := x
    show C * dfac (adNorm ((colGL c a * y, κ) : AdelicGL m)) ^ N = C * dfac (adNorm (y, κ)) ^ N
    rw [adNorm_colGL]
  have hAΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, A (γ • x) = A x := fun γ hγ x => by
    show whit φ (iota m k (γ • x)) * Complex.exp ((s - (k : ℂ) / 2) *
      (Real.log (adNorm (γ • x)) : ℂ)) = _
    rw [adNorm_smul, ← blk_smul_iota, whit_Hj0 hw (blk_mem_Hj0 hγ)]
  have hAc : ∀ c a x, A (colGL c a * x.1, x.2) = chi c (-a) * A x := fun c a x => by
    obtain ⟨y, κ⟩ := x
    show whit φ (iota m k (colGL c a * y, κ)) * Complex.exp ((s - (k : ℂ) / 2) *
      (Real.log (adNorm ((colGL c a * y, κ) : AdelicGL m)) : ℂ)) = _
    rw [whit_iota_colGL hw, adNorm_colGL, mul_assoc]
  have hAU : ∃ U : Subgroup (GL (Fin m) FiniteAdeles),
      IsOpen (U : Set (GL (Fin m) FiniteAdeles)) ∧ ∀ x, ∀ u ∈ U, A (x.1, x.2 * u) = A x := by
    obtain ⟨U, hU, hUx⟩ := whit_iota_loc (k := k) hw
    refine ⟨U, hU, fun x u hu => ?_⟩
    show whit φ (iota m k (x.1, x.2 * u)) * Complex.exp ((s - (k : ℂ) / 2) *
      (Real.log (adNorm ((x.1, x.2 * u) : AdelicGL m)) : ℂ)) = _
    rw [(hUx x u hu).1, (hUx x u hu).2]
  have key := integral_whit hw' hAΓ hAc hAU hAcont hβΓ hβc hb hint
  have hφ'c := RSGlobal.continuous_of_isAutomorphicForm hφ'
  have hF1c : Continuous fun h => whit φ (iota m k h) * conj (φ' h) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)) :=
    (((continuous_whit hw).comp (continuous_iota m k)).mul
      (Complex.continuous_conj.comp hφ'c)).mul (continuous_expF k s)
  have hint1 : IntegrableOn (fun h => whit φ (iota m k h) * conj (φ' h) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)))
      (fundH (Hj (n := m) 0)) (haarA m) := by
    refine Integrable.mono' hint hF1c.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    show _ ≤ ‖A x‖ * β x
    rw [norm_mul, norm_mul, RCLike.norm_conj, hA, norm_mul]
    calc ‖whit φ (iota m k x)‖ * ‖φ' x‖ *
          ‖Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm x) : ℂ))‖ =
        ‖whit φ (iota m k x)‖ *
          ‖Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm x) : ℂ))‖ * ‖φ' x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb x) (by positivity)
  have hu := jpssInt_unfold (Hj (n := m) 0) hφ' (Wf := fun h => whit φ (iota m k h))
    (fun h hs => jproj_hasSum hk hw hφ.realSmooth hcusp h hs) s
    hF1c.stronglyMeasurable hint1
  have hjF : ∀ x, jF m k (whit φ) (whit φ') s x = A x * conj (whit φ' x) := fun x => by
    show whit φ (iota m k x) * conj (whit φ' x) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm x) : ℂ)) = _
    rw [hA]
    ring
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hint ((continuous_whit hw).comp (continuous_iota m k) |>.mul
      (Complex.continuous_conj.comp (continuous_whit hw')) |>.mul
      (continuous_expF k s)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [hjF, norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [whit_eq_sA hw']
    exact norm_sA_le hβc hb m x
  · rw [hu]
    calc ∫ h in fundH (Hj (n := m) 0), whit φ (iota m k h) * conj (φ' h) *
          Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)) ∂haarA m =
        ∫ h in fundH (Hj (n := m) 0), A h * conj (φ' h) ∂haarA m := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show _ = A x * conj (φ' x)
          rw [hA]
          ring
      _ = ∫ h in fundH (Hj (n := m) 0), A h * conj (whit φ' h) ∂haarA m := key
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => (hjF x).symm)

theorem cusp_le_dfac {V W : Submodule ℂ (Fn m)} (hVW : IsAutomorphicRep V W) (hm : 2 ≤ m)
    {φ : Fn m} (hφ : φ ∈ V) (hc : IsCuspForm φ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ h, ‖φ h‖ ≤ C * dfac (adNorm h) ^ N := by
  obtain ⟨C, N, hC0, hC⟩ := norm_pow_le_adNorm hVW hm hφ hc
  refine ⟨max C 1, N, fun h => ?_⟩
  have hd : 1 ≤ dfac (adNorm h) ^ N := one_le_pow₀ (one_le_dfac _)
  rcases le_or_gt ‖φ h‖ 1 with h1 | h1
  · calc ‖φ h‖ ≤ 1 := h1
      _ ≤ max C 1 * dfac (adNorm h) ^ N := by nlinarith [le_max_right C 1]
  · calc ‖φ h‖ ≤ ‖φ h‖ ^ (2 * m) := le_self_pow₀ h1.le (by omega)
      _ ≤ C * dfac (adNorm h) ^ N := hC h
      _ ≤ max C 1 * dfac (adNorm h) ^ N :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem jpssInt_eq_jF_of_cusp_auto (hk : 0 < k) (hm : 2 ≤ m) {V W : Submodule ℂ (Fn m)}
    (hVW : IsAutomorphicRep V W) {φ : AdelicGL (m + k) → ℂ} {φ' : Fn m}
    (hφ : RSGlobal.IsSmoothAuto φ) (hcusp : IsCuspForm φ) (hφ'V : φ' ∈ V) (hc' : IsCuspForm φ')
    {a0 : ℝ} (hW : ∀ a, a0 ≤ a → IntegrableOn (fun h => ‖whit φ (iota m k h)‖ * adNorm h ^ a)
      (fundH (unipSub ℚ m)) (haarA m)) :
    ∃ σ0 : ℝ, ∀ s : ℂ, σ0 ≤ s.re →
      IntegrableOn (jF m k (whit φ) (whit φ') s) (fundH (unipSub ℚ m)) (haarA m) ∧
        jpssInt m k φ φ' s =
          ∫ h in fundH (unipSub ℚ m), jF m k (whit φ) (whit φ') s h ∂haarA m := by
  obtain ⟨C, N, hb⟩ := cusp_le_dfac hVW hm hφ'V hc'
  exact ⟨a0 + k / 2 + 2 * N, fun s hs =>
    jpssInt_eq_jF_of hk hφ hcusp (hVW.1 φ' hφ'V) hb hW hs⟩

end main

end Selberg.Automorphic.JPSS
