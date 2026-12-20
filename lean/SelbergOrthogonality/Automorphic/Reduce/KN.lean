module

public import SelbergOrthogonality.Automorphic.Cusp.Exact
public import SelbergOrthogonality.Automorphic.Cusp.LeviBlock

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain
open scoped Topology

namespace Selberg.Automorphic.Reduce

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

def cN (N : ℕ) : FiniteAdeles := algebraMap ℚ FiniteAdeles ((N : ℚ)⁻¹)

def CongN (N : ℕ) (X : Matrix (Fin n) (Fin n) FiniteAdeles) : Prop :=
  ∀ i j, cN N * (X - 1) i j ∈ intAdeles

theorem natCast_mul_cN {N : ℕ} (hN : N ≠ 0) : (N : FiniteAdeles) * cN N = 1 := by
  rw [cN, ← map_natCast (algebraMap ℚ FiniteAdeles) N, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), map_one]

theorem one_entry_mem (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles := by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem sub_one_entry_mem {X : Matrix (Fin n) (Fin n) FiniteAdeles} (hX : ∀ i j, X i j ∈ intAdeles)
    (i j : Fin n) : (X - 1) i j ∈ intAdeles :=
  sub_mem (hX i j) (one_entry_mem i j)

theorem congN_one (N : ℕ) : CongN N (1 : Matrix (Fin n) (Fin n) FiniteAdeles) := by
  intro i j
  rw [sub_self, Matrix.zero_apply, mul_zero]
  exact zero_mem _

theorem congN_mul {N : ℕ} {A B : Matrix (Fin n) (Fin n) FiniteAdeles} (hA : CongN N A)
    (hB : CongN N B) (hBi : ∀ i j, B i j ∈ intAdeles) : CongN N (A * B) := by
  intro i j
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, mul_add, mul_add, Finset.mul_sum]
  refine add_mem (add_mem (Subring.sum_mem _ fun k _ => ?_) (hA i j)) (hB i j)
  rw [← mul_assoc]
  exact mul_mem (hA i k) (sub_one_entry_mem hBi k j)

theorem congN_conj {N : ℕ} {P X Q : Matrix (Fin n) (Fin n) FiniteAdeles} (hPQ : P * Q = 1)
    (hX : CongN N X) (hP : ∀ i j, P i j ∈ intAdeles) (hQ : ∀ i j, Q i j ∈ intAdeles) :
    CongN N (P * X * Q) := by
  intro i j
  have e : P * X * Q - 1 = P * (X - 1) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]
  rw [e, Matrix.mul_apply, Finset.mul_sum]
  refine Subring.sum_mem _ fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Subring.sum_mem _ fun a _ => ?_
  have : cN N * (P i a * (X - 1) a b * Q b j) = P i a * (cN N * (X - 1) a b) * Q b j := by ring
  rw [this]
  exact mul_mem (mul_mem (hP i a) (hX a b)) (hQ b j)

def KN (n N : ℕ) : Subgroup (GL (Fin n) FiniteAdeles) where
  carrier := {g | g ∈ Kf n ∧ CongN N (g : Matrix (Fin n) (Fin n) FiniteAdeles) ∧
    CongN N ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)}
  one_mem' := ⟨one_mem _, by simpa using congN_one N, by simpa using congN_one N⟩
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.1 hh.1, ?_, ?_⟩
    · rw [Units.val_mul]
      exact congN_mul hg.2.1 hh.2.1 fun i j => (mem_Kf_iff.mp hh.1 i j).1
    · rw [mul_inv_rev, Units.val_mul]
      exact congN_mul hh.2.2 hg.2.2 fun i j => (mem_Kf_iff.mp hg.1 i j).2
  inv_mem' {g} hg := ⟨inv_mem hg.1, hg.2.2, by rw [inv_inv]; exact hg.2.1⟩

theorem mem_KN {N : ℕ} {g : GL (Fin n) FiniteAdeles} :
    g ∈ KN n N ↔ g ∈ Kf n ∧ CongN N (g : Matrix (Fin n) (Fin n) FiniteAdeles) ∧
      CongN N ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) := Iff.rfl

theorem KN_le_Kf (n N : ℕ) : KN n N ≤ Kf n := fun _ hg => hg.1

theorem entries_of_congN {N : ℕ} (hN : N ≠ 0) {X : Matrix (Fin n) (Fin n) FiniteAdeles}
    (hX : CongN N X) (i j : Fin n) : X i j ∈ intAdeles := by
  have e : X i j = (N : FiniteAdeles) * (cN N * (X - 1) i j) + (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j := by
    rw [← mul_assoc, natCast_mul_cN hN, one_mul, Matrix.sub_apply, sub_add_cancel]
  rw [e]
  exact add_mem (mul_mem (natCast_mem _ N) (hX i j)) (one_entry_mem i j)

theorem isOpen_KN {N : ℕ} (hN : N ≠ 0) : IsOpen (KN n N : Set (GL (Fin n) FiniteAdeles)) := by
  set V : Set (GL (Fin n) FiniteAdeles) := ⋂ i, ⋂ j,
    ((fun g : GL (Fin n) FiniteAdeles => cN N * ((g : Matrix (Fin n) (Fin n) FiniteAdeles) - 1) i j) ⁻¹'
        intAdeles ∩
      (fun g : GL (Fin n) FiniteAdeles =>
        cN N * (((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) - 1) i j) ⁻¹'
        intAdeles) with hV
  have hVo : IsOpen V := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    refine IsOpen.inter (isOpen_intAdeles.preimage ?_) (isOpen_intAdeles.preimage ?_)
    · exact continuous_const.mul (((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val (M := Matrix (Fin n) (Fin n) FiniteAdeles)))).sub continuous_const)
    · exact continuous_const.mul (((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) FiniteAdeles)))).sub continuous_const)
  have hVK : V ⊆ KN n N := by
    intro g hg
    simp only [hV, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage] at hg
    have h1 : CongN N (g : Matrix (Fin n) (Fin n) FiniteAdeles) := fun i j => (hg i j).1
    have h2 : CongN N ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) :=
      fun i j => (hg i j).2
    exact ⟨mem_Kf_iff.mpr fun i j => ⟨entries_of_congN hN h1 i j, entries_of_congN hN h2 i j⟩, h1, h2⟩
  have h1V : (1 : GL (Fin n) FiniteAdeles) ∈ V := by
    simp only [hV, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    intro i j
    exact ⟨by simp, by simp⟩
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hVo.mem_nhds h1V) hVK)

theorem conj_mem_KN {N : ℕ} {k g : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) (hg : g ∈ KN n N) :
    k * g * k⁻¹ ∈ KN n N := by
  have hki := mem_Kf_iff.mp hk
  refine ⟨mul_mem (mul_mem hk hg.1) (inv_mem hk), ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact congN_conj (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hg.2.1
      (fun i j => (hki i j).1) (fun i j => (hki i j).2)
  · have e : (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ := by group
    rw [e, Units.val_mul, Units.val_mul]
    exact congN_conj (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hg.2.2
      (fun i j => (hki i j).1) (fun i j => (hki i j).2)

theorem exists_KN_le (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) : ∃ N : ℕ, N ≠ 0 ∧ KN n N ≤ U := by
  obtain ⟨t, ht, htU⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hU
  set S := {A : Matrix (Fin n) (Fin n) FiniteAdeles | ∀ i j, A i j ∈ intAdeles}
  set Ψ : FiniteAdeles → Matrix (Fin n) (Fin n) FiniteAdeles × Matrix (Fin n) (Fin n) FiniteAdeles →
      Matrix (Fin n) (Fin n) FiniteAdeles × (Matrix (Fin n) (Fin n) FiniteAdeles)ᵐᵒᵖ :=
    fun x y => (1 + x • y.1, MulOpposite.op (1 + x • y.2)) with hΨdef
  have hΨ : Continuous fun z : FiniteAdeles × (Matrix (Fin n) (Fin n) FiniteAdeles ×
      Matrix (Fin n) (Fin n) FiniteAdeles) => Ψ z.1 z.2 :=
    (continuous_const.add (continuous_fst.smul (continuous_fst.comp continuous_snd))).prodMk
      (MulOpposite.continuous_op.comp
        (continuous_const.add (continuous_fst.smul (continuous_snd.comp continuous_snd))))
  have h1 : ∀ y, Ψ 0 y ∈ t := by
    intro y
    have : (1 : GL (Fin n) FiniteAdeles) ∈ Units.embedProduct _ ⁻¹' t := htU ▸ U.one_mem
    simpa [hΨdef] using this
  have hev : ∀ᶠ x in 𝓝 (0 : FiniteAdeles), ∀ y ∈ S ×ˢ S, Ψ x y ∈ t :=
    (isCompact_intMat.prod isCompact_intMat).eventually_forall_of_forall_eventually fun y _ =>
      hΨ.continuousAt (x := ((0 : FiniteAdeles), y)) |>.preimage_mem_nhds (ht.mem_nhds (h1 y))
  obtain ⟨N, hN0, hN⟩ := exists_natCast_mul_mem_of_isCompact (K := {1}) isCompact_singleton hev
  have hNt := hN 1 rfl
  rw [mul_one] at hNt
  refine ⟨N, hN0, fun g hg => ?_⟩
  set A : Matrix (Fin n) (Fin n) FiniteAdeles := Matrix.of fun i j =>
    cN N * ((g : Matrix (Fin n) (Fin n) FiniteAdeles) - 1) i j
  set B : Matrix (Fin n) (Fin n) FiniteAdeles := Matrix.of fun i j =>
    cN N * (((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) - 1) i j
  have hA : A ∈ S := fun i j => hg.2.1 i j
  have hB : B ∈ S := fun i j => hg.2.2 i j
  have eA : 1 + (N : FiniteAdeles) • A = (g : Matrix (Fin n) (Fin n) FiniteAdeles) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc,
      natCast_mul_cN hN0, one_mul, Matrix.sub_apply]
    abel_nf
  have eB : 1 + (N : FiniteAdeles) • B = ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) := by
    ext i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc,
      natCast_mul_cN hN0, one_mul, Matrix.sub_apply]
    abel_nf
  have key := hNt (A, B) ⟨hA, hB⟩
  rw [hΨdef] at key
  simp only at key
  rw [eA, eB] at key
  have hmem : g ∈ Units.embedProduct _ ⁻¹' t := key
  rw [htU] at hmem
  exact hmem

theorem localComponent_inv_eq_one_of {w : Place} {k : GL (Fin n) FiniteAdeles}
    (hk : localComponent w k = 1) : localComponent w k⁻¹ = 1 := by
  have h := localComponent_mul w k⁻¹ k
  rw [inv_mul_cancel, hk, mul_one] at h
  rw [← h]
  simp only [localComponent, Units.val_one]
  exact Matrix.map_one (evalAt w) (map_zero _) (map_one _)

theorem cN_apply (N : ℕ) (w : Place) : cN N w = ((N : Loc w))⁻¹ := by
  rw [cN, finiteAdeles_algebraMap_apply, map_inv₀, map_natCast]

theorem congN_of_local {N : ℕ} {X : Matrix (Fin n) (Fin n) FiniteAdeles}
    (h : ∀ w : Place, ∀ i j, (X i j w - (1 : Matrix (Fin n) (Fin n) (Loc w)) i j) * ((N : Loc w))⁻¹ ∈
      w.adicCompletionIntegers ℚ) : CongN N X := by
  intro i j w
  rw [finiteAdeles_mul_apply, cN_apply, Matrix.sub_apply, finiteAdeles_sub_apply,
    one_matrix_apply_at, mul_comm]
  exact h w i j

theorem one_sub_mem_local (w : Place) (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) (Loc w)) i j ∈ w.adicCompletionIntegers ℚ := isIntMat_one w i j

theorem local_term_mem {w : Place} {N : ℕ} {x : Loc w} {i j : Fin n}
    (hx : x ∈ w.adicCompletionIntegers ℚ) (hN : ((N : ℤ)) ∉ w.asIdeal) :
    (x - (1 : Matrix (Fin n) (Fin n) (Loc w)) i j) * ((N : Loc w))⁻¹ ∈ w.adicCompletionIntegers ℚ := by
  refine mul_mem (sub_mem hx (one_sub_mem_local w i j)) ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact (valued_natCast_inv w hN).le

theorem local_term_zero {w : Place} {N : ℕ} {X : Matrix (Fin n) (Fin n) FiniteAdeles}
    (hX : loc w X = 1) (i j : Fin n) :
    (X i j w - (1 : Matrix (Fin n) (Fin n) (Loc w)) i j) * ((N : Loc w))⁻¹ ∈
      w.adicCompletionIntegers ℚ := by
  have := congrFun (congrFun hX i) j
  rw [loc_apply] at this
  rw [this, sub_self, zero_mul]
  exact zero_mem _

theorem localMaximalCompact_le_KN {N : ℕ} {v : Place} (hv : ((N : ℤ)) ∉ v.asIdeal) :
    localMaximalCompact (n := n) v ⊆ (KN n N : Set (GL (Fin n) FiniteAdeles)) := by
  intro κ hκ
  refine ⟨localMaximalCompact_le_Kf v hκ, congN_of_local fun w i j => ?_,
    congN_of_local fun w i j => ?_⟩
  · by_cases hw : w = v
    · subst hw
      exact local_term_mem (hκ.2.1 i j) hv
    · exact local_term_zero (by rw [← localComponent_eq_loc]; exact hκ.1 w hw) i j
  · by_cases hw : w = v
    · subst hw
      exact local_term_mem (hκ.2.2 i j) hv
    · exact local_term_zero (by rw [← localComponent_eq_loc]; exact localComponent_inv_eq_one hκ hw) i j

theorem mem_KN_of_trivial {N : ℕ} {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n)
    (h : ∀ v : Place, ((N : ℤ)) ∈ v.asIdeal → localComponent v k = 1) : k ∈ KN n N := by
  refine ⟨hk, congN_of_local fun w i j => ?_, congN_of_local fun w i j => ?_⟩
  · by_cases hw : ((N : ℤ)) ∈ w.asIdeal
    · exact local_term_zero (by rw [← localComponent_eq_loc]; exact h w hw) i j
    · exact local_term_mem ((hk w).1 i j) hw
  · by_cases hw : ((N : ℤ)) ∈ w.asIdeal
    · exact local_term_zero (by rw [← localComponent_eq_loc]; exact localComponent_inv_eq_one_of (h w hw)) i j
    · exact local_term_mem ((hk w).2 i j) hw

theorem blkM_forall {a b : ℕ} {R : Type*} [CommRing R] (P : R → Prop) (h0 : P 0)
    {X : Matrix (Fin a) (Fin a) R} {Y : Matrix (Fin b) (Fin b) R} (hX : ∀ i j, P (X i j))
    (hY : ∀ i j, P (Y i j)) : ∀ i j, P (blkM X Y i j) := by
  intro i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [blkM_cc]; exact hX i' j'
  · rw [blkM_cn]; exact h0
  · rw [blkM_nc]; exact h0
  · rw [blkM_nn]; exact hY i' j'

theorem blkM_sub_one {a b : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin a) (Fin a) R)
    (Y : Matrix (Fin b) (Fin b) R) : blkM X Y - 1 = blkM (X - 1) (Y - 1) := by
  rw [← blkM_one (a := a) (b := b) (R := R)]
  ext i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> simp

theorem blkG_mem_KN {a b N : ℕ} {g : GL (Fin a) FiniteAdeles} {h : GL (Fin b) FiniteAdeles}
    (hg : g ∈ KN a N) (hh : h ∈ KN b N) : blkG g h ∈ KN (a + b) N := by
  have hgi := mem_Kf_iff.mp hg.1
  have hhi := mem_Kf_iff.mp hh.1
  have hinv : ((blkG g h)⁻¹ : GL (Fin (a + b)) FiniteAdeles) =
      blkG g⁻¹ h⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right]
    refine Units.ext ?_
    rw [Units.val_mul, coe_blkG, coe_blkG, blkM_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, mul_inv_cancel, Units.val_one, Units.val_one, blkM_one, Units.val_one]
  refine ⟨mem_Kf_iff.mpr fun i j => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coe_blkG]
    exact blkM_forall (· ∈ intAdeles) (zero_mem _) (fun i j => (hgi i j).1) (fun i j => (hhi i j).1) i j
  · rw [hinv, coe_blkG]
    exact blkM_forall (· ∈ intAdeles) (zero_mem _) (fun i j => (hgi i j).2) (fun i j => (hhi i j).2) i j
  · intro i j
    rw [coe_blkG, blkM_sub_one]
    exact blkM_forall (fun x => cN N * x ∈ intAdeles) (by rw [mul_zero]; exact zero_mem _)
      hg.2.1 hh.2.1 i j
  · intro i j
    rw [hinv, coe_blkG, blkM_sub_one]
    exact blkM_forall (fun x => cN N * x ∈ intAdeles) (by rw [mul_zero]; exact zero_mem _)
      hg.2.2 hh.2.2 i j

end Selberg.Automorphic.Reduce
