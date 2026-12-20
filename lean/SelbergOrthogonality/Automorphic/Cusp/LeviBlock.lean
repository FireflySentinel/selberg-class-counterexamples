module

public import SelbergOrthogonality.Automorphic.Cusp.Levi

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Local Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

open Selberg

variable {a b : ℕ}

section Mat

variable {R : Type*} [CommRing R]

def blkM (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

@[simp] theorem blkM_cc (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i j : Fin a) :
    blkM X Y (Fin.castAdd b i) (Fin.castAdd b j) = X i j := by
  simp [blkM]

@[simp] theorem blkM_cn (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i : Fin a)
    (j : Fin b) : blkM X Y (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [blkM]

@[simp] theorem blkM_nc (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i : Fin b)
    (j : Fin a) : blkM X Y (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [blkM]

@[simp] theorem blkM_nn (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) (i j : Fin b) :
    blkM X Y (Fin.natAdd a i) (Fin.natAdd a j) = Y i j := by
  simp [blkM]

theorem blkM_mul (X X' : Matrix (Fin a) (Fin a) R) (Y Y' : Matrix (Fin b) (Fin b) R) :
    blkM X Y * blkM X' Y' = blkM (X * X') (Y * Y') := by
  rw [blkM, blkM, blkM, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem blkM_one : blkM (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  rw [blkM, Matrix.fromBlocks_one]
  simp

def blkG (g : GL (Fin a) R) (h : GL (Fin b) R) : GL (Fin (a + b)) R where
  val := blkM g h
  inv := blkM (g⁻¹ : GL (Fin a) R) (h⁻¹ : GL (Fin b) R)
  val_inv := by rw [blkM_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel,
    Units.val_one, Units.val_one, blkM_one]
  inv_val := by rw [blkM_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel,
    Units.val_one, Units.val_one, blkM_one]

theorem coe_blkG (g : GL (Fin a) R) (h : GL (Fin b) R) :
    ((blkG g h : GL (Fin (a + b)) R) : Matrix (Fin (a + b)) (Fin (a + b)) R) = blkM g h := rfl

end Mat

section Idx

variable {p : ℕ} [Fact p.Prime]

def eL1 (ε : Finset (Fin (a + b))) : Finset (Fin a) := univ.filter fun i => Fin.castAdd b i ∈ ε

def eL2 (ε : Finset (Fin (a + b))) : Finset (Fin b) := univ.filter fun i => Fin.natAdd a i ∈ ε

def repG {m : ℕ} (ε : Finset (Fin m)) (f : Pos ε → Fin p) : GL (Fin m) ℚ_[p] :=
  uGL ε f * pN (ind ε)

theorem coe_repG_apply {m : ℕ} (ε : Finset (Fin m)) (f : Pos ε → Fin p) (i j : Fin m) :
    ((repG ε f : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) i j =
      uM ε f i j * (p : ℚ_[p]) ^ ((ind ε j : ℕ) : ℤ) := by
  rw [repG, Units.val_mul, coe_uGL, pN, coe_pD, mul_diagonal]

def incl1 {ε : Finset (Fin (a + b))} (q : Pos (eL1 ε)) : {q : Pos ε // ¬ Cross a q} :=
  ⟨⟨(Fin.castAdd b q.1.1, Fin.castAdd b q.1.2), q.2.1, by
      have := q.2.2.1; simpa [eL1] using this, by
      have := q.2.2.2; simpa [eL1] using this⟩, by
    simp only [Cross, InBlk, Fin.val_castAdd]
    omega⟩

def incl2 {ε : Finset (Fin (a + b))} (q : Pos (eL2 ε)) : {q : Pos ε // ¬ Cross a q} :=
  ⟨⟨(Fin.natAdd a q.1.1, Fin.natAdd a q.1.2), by
      have := q.2.1; simp only [Fin.lt_def, Fin.val_natAdd] at this ⊢; omega, by
      have := q.2.2.1; simpa [eL2] using this, by
      have := q.2.2.2; simpa [eL2] using this⟩, by
    simp only [Cross, InBlk, Fin.val_natAdd]
    omega⟩

theorem fst_lt_of_snd_lt {ε : Finset (Fin (a + b))} (q : {q : Pos ε // ¬ Cross a q})
    (h : (q.1.1.2 : ℕ) < a) : (q.1.1.1 : ℕ) < a :=
  lt_trans (Fin.lt_def.mp q.1.2.1) h

theorem le_fst_of_not {ε : Finset (Fin (a + b))} (q : {q : Pos ε // ¬ Cross a q})
    (h : ¬ (q.1.1.2 : ℕ) < a) : a ≤ (q.1.1.1 : ℕ) := by
  have h2 := q.2
  simp only [Cross, InBlk] at h2
  omega

def proj1 {ε : Finset (Fin (a + b))} (q : {q : Pos ε // ¬ Cross a q}) (h : (q.1.1.2 : ℕ) < a) :
    Pos (eL1 ε) :=
  ⟨(⟨q.1.1.1, fst_lt_of_snd_lt q h⟩, ⟨q.1.1.2, h⟩), Fin.lt_def.mpr (Fin.lt_def.mp q.1.2.1), by
    have := q.1.2.2.1; simpa [eL1] using this, by
    have := q.1.2.2.2; simpa [eL1] using this⟩

def proj2 {ε : Finset (Fin (a + b))} (q : {q : Pos ε // ¬ Cross a q}) (h : ¬ (q.1.1.2 : ℕ) < a) :
    Pos (eL2 ε) :=
  ⟨(⟨q.1.1.1 - a, by have := le_fst_of_not q h; have := q.1.1.1.2; omega⟩,
      ⟨q.1.1.2 - a, by have := q.1.1.2.2; omega⟩), by
    have h1 := le_fst_of_not q h
    have h2 := Fin.lt_def.mp q.1.2.1
    simp only [Fin.lt_def]
    omega, by
    have h1 := le_fst_of_not q h
    have := q.1.2.2.1
    have e : Fin.natAdd a ⟨(q.1.1.1 : ℕ) - a, by have := q.1.1.1.2; omega⟩ = q.1.1.1 :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    simp only [eL2, mem_filter, mem_univ, true_and]
    rw [e]
    exact this, by
    have := q.1.2.2.2
    have e : Fin.natAdd a ⟨(q.1.1.2 : ℕ) - a, by have := q.1.1.2.2; omega⟩ = q.1.1.2 :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    simp only [eL2, mem_filter, mem_univ, true_and]
    rw [e]
    exact this⟩

theorem incl1_proj1 {ε : Finset (Fin (a + b))} (q : {q : Pos ε // ¬ Cross a q})
    (h : (q.1.1.2 : ℕ) < a) : incl1 (proj1 q h) = q :=
  Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))

theorem incl2_proj2 {ε : Finset (Fin (a + b))} (q : {q : Pos ε // ¬ Cross a q})
    (h : ¬ (q.1.1.2 : ℕ) < a) : incl2 (proj2 q h) = q := by
  have h1 := le_fst_of_not q h
  exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (by simp [incl2, proj2]; omega))
    (Fin.ext (by simp [incl2, proj2]; omega))))

def splitE (ε : Finset (Fin (a + b))) :
    ({q : Pos ε // ¬ Cross a q} → Fin p) ≃ (Pos (eL1 ε) → Fin p) × (Pos (eL2 ε) → Fin p) where
  toFun d := (fun q => d (incl1 q), fun q => d (incl2 q))
  invFun f q := if h : (q.1.1.2 : ℕ) < a then f.1 (proj1 q h) else f.2 (proj2 q h)
  left_inv d := by
    funext q
    by_cases h : (q.1.1.2 : ℕ) < a
    · simp only [h, dite_true, incl1_proj1]
    · simp only [h, dite_false, incl2_proj2]
  right_inv f := by
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · have h : ((incl1 q).1.1.2 : ℕ) < a := by simp [incl1]
      simp only [h, dite_true]
      rfl
    · have h : ¬ ((incl2 q).1.1.2 : ℕ) < a := by simp [incl2]
      simp only [h, dite_false]
      have e : proj2 (incl2 q) h = q :=
        Subtype.ext (Prod.ext (Fin.ext (show a + (q.1.1 : ℕ) - a = q.1.1 by omega))
          (Fin.ext (show a + (q.1.2 : ℕ) - a = q.1.2 by omega)))
      rw [e]

theorem uM_apply {m : ℕ} (ε : Finset (Fin m)) (f : Pos ε → Fin p) (i j : Fin m) :
    uM ε f i j = if i = j then 1 else
      if h : i < j ∧ i ∈ ε ∧ j ∉ ε then (((f ⟨(i, j), h⟩ : Fin p) : ℕ) : ℚ_[p]) else 0 := rfl

theorem ind_castAdd (ε : Finset (Fin (a + b))) (j : Fin a) :
    ind ε (Fin.castAdd b j) = ind (eL1 ε) j := by
  simp [ind, eL1]

theorem ind_natAdd (ε : Finset (Fin (a + b))) (j : Fin b) :
    ind ε (Fin.natAdd a j) = ind (eL2 ε) j := by
  simp [ind, eL2]

theorem lrep_eq (ε : Finset (Fin (a + b))) (d : {q : Pos ε // ¬ Cross a q} → Fin p) :
    lrep a ε d = blkG (repG (eL1 ε) (splitE ε d).1) (repG (eL2 ε) (splitE ε d).2) := by
  apply Units.ext
  rw [coe_blkG]
  ext i j
  have hL : ((lrep a ε d : GL (Fin (a + b)) ℚ_[p]) : Matrix (Fin (a + b)) (Fin (a + b)) ℚ_[p]) i j =
      uM ε (ext0 a d) i j * (p : ℚ_[p]) ^ ((ind ε j : ℕ) : ℤ) := coe_repG_apply ε (ext0 a d) i j
  rw [hL]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blkM_cc, coe_repG_apply, ind_castAdd]
      congr 1
      rw [uM_apply, uM_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hij' : Fin.castAdd b i ≠ Fin.castAdd b j := fun h => hij (Fin.castAdd_injective a b h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hij), ite_eq_right_of_eq_false _ _ (eq_false hij')]
        by_cases hc : i < j ∧ i ∈ eL1 ε ∧ j ∉ eL1 ε
        · have hc' : Fin.castAdd b i < Fin.castAdd b j ∧ Fin.castAdd b i ∈ ε ∧ Fin.castAdd b j ∉ ε := by
            refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hc.1), ?_, ?_⟩
            · have := hc.2.1; simpa [eL1] using this
            · have := hc.2.2; simpa [eL1] using this
          have hnc : ¬ Cross a (⟨(Fin.castAdd b i, Fin.castAdd b j), hc'⟩ : Pos ε) := by
            simp only [Cross, InBlk, Fin.val_castAdd]
            omega
          rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc'), ext0,
            dite_eq_right_of_eq_false (eq_false hnc)]
          rfl
        · have hc' : ¬ (Fin.castAdd b i < Fin.castAdd b j ∧ Fin.castAdd b i ∈ ε ∧
              Fin.castAdd b j ∉ ε) := by
            intro h
            refine hc ⟨Fin.lt_def.mpr (Fin.lt_def.mp h.1), ?_, ?_⟩
            · simpa [eL1] using h.2.1
            · simpa [eL1] using h.2.2
          rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc')]
    | right j =>
      rw [blkM_cn]
      have hz : uM ε (ext0 a d) (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
        rw [uM_apply]
        have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
        by_cases hc : Fin.castAdd b i < Fin.natAdd a j ∧ Fin.castAdd b i ∈ ε ∧ Fin.natAdd a j ∉ ε
        · have hcr : Cross a (⟨(Fin.castAdd b i, Fin.natAdd a j), hc⟩ : Pos ε) := by
            simp only [Cross, InBlk, Fin.val_castAdd, Fin.val_natAdd]
            omega
          rw [dite_eq_left_of_eq_true (eq_true hc), ext0, dite_eq_left_of_eq_true (eq_true hcr)]
          simp
        · rw [dite_eq_right_of_eq_false (eq_false hc)]
      rw [hz, zero_mul]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have hz : uM ε (ext0 a d) (Fin.natAdd a i) (Fin.castAdd b j) = 0 :=
        uM_upper ε (ext0 a d) (Fin.lt_def.mpr (show (j : ℕ) < a + i by omega))
      rw [blkM_nc, hz, zero_mul]
    | right j =>
      rw [blkM_nn, coe_repG_apply, ind_natAdd]
      congr 1
      rw [uM_apply, uM_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hij' : Fin.natAdd a i ≠ Fin.natAdd a j := fun h => hij (Fin.natAdd_injective b a h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hij), ite_eq_right_of_eq_false _ _ (eq_false hij')]
        by_cases hc : i < j ∧ i ∈ eL2 ε ∧ j ∉ eL2 ε
        · have hc' : Fin.natAdd a i < Fin.natAdd a j ∧ Fin.natAdd a i ∈ ε ∧ Fin.natAdd a j ∉ ε := by
            refine ⟨Fin.lt_def.mpr (by simp only [Fin.val_natAdd]; have := Fin.lt_def.mp hc.1; omega),
              ?_, ?_⟩
            · have := hc.2.1; simpa [eL2] using this
            · have := hc.2.2; simpa [eL2] using this
          have hnc : ¬ Cross a (⟨(Fin.natAdd a i, Fin.natAdd a j), hc'⟩ : Pos ε) := by
            simp only [Cross, InBlk, Fin.val_natAdd]
            omega
          rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc'), ext0,
            dite_eq_right_of_eq_false (eq_false hnc)]
          rfl
        · have hc' : ¬ (Fin.natAdd a i < Fin.natAdd a j ∧ Fin.natAdd a i ∈ ε ∧
              Fin.natAdd a j ∉ ε) := by
            intro h
            refine hc ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp h.1; simp only [Fin.val_natAdd] at this; omega),
              ?_, ?_⟩
            · simpa [eL2] using h.2.1
            · simpa [eL2] using h.2.2
          rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc')]

theorem mem_eL1 {ε : Finset (Fin (a + b))} {i : Fin a} : i ∈ eL1 ε ↔ Fin.castAdd b i ∈ ε := by
  simp [eL1]

theorem mem_eL2 {ε : Finset (Fin (a + b))} {i : Fin b} : i ∈ eL2 ε ↔ Fin.natAdd a i ∈ ε := by
  simp [eL2]

def crossEquiv (ε : Finset (Fin (a + b))) :
    {q : Pos ε // Cross a q} ≃ (eL1 ε ×ˢ (univ \ eL2 ε) : Finset (Fin a × Fin b)) where
  toFun q := ⟨(⟨q.1.1.1, q.2.1⟩, ⟨q.1.1.2 - a, by have := q.1.1.2.2; have := q.2.2; omega⟩), by
    have e1 : Fin.castAdd b (⟨q.1.1.1, q.2.1⟩ : Fin a) = q.1.1.1 := Fin.ext rfl
    have e2 : Fin.natAdd a (⟨q.1.1.2 - a, by have := q.1.1.2.2; have := q.2.2; omega⟩ : Fin b) =
        q.1.1.2 := Fin.ext (by simp only [Fin.val_natAdd]; have := q.2.2; omega)
    rw [mem_product, mem_sdiff, mem_eL1, mem_eL2, e1, e2]
    exact ⟨q.1.2.2.1, mem_univ _, q.1.2.2.2⟩⟩
  invFun x := ⟨⟨(Fin.castAdd b x.1.1, Fin.natAdd a x.1.2), by
      refine ⟨Fin.lt_def.mpr (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega), ?_, ?_⟩
      · exact mem_eL1.mp (mem_product.mp x.2).1
      · exact fun h => (mem_sdiff.mp (mem_product.mp x.2).2).2 (mem_eL2.mpr h)⟩, by
    simp only [Cross, InBlk, Fin.val_castAdd, Fin.val_natAdd]
    omega⟩
  left_inv q := by
    have := q.2.2
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl)
      (Fin.ext (show a + ((q.1.1.2 : ℕ) - a) = q.1.1.2 by omega))))
  right_inv x := Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (show a + (x.1.2 : ℕ) - a = x.1.2 by omega)))

theorem card_cross (ε : Finset (Fin (a + b))) :
    Fintype.card {q : Pos ε // Cross a q} = (eL1 ε).card * (b - (eL2 ε).card) := by
  rw [Fintype.card_congr (crossEquiv ε), Fintype.card_coe, card_product,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

def finsetSplit : Finset (Fin (a + b)) ≃ Finset (Fin a) × Finset (Fin b) where
  toFun ε := (eL1 ε, eL2 ε)
  invFun q := q.1.map (Fin.castAddEmb b) ∪ q.2.map (Fin.natAddEmb a)
  left_inv ε := by
    ext i
    induction i using Fin.addCases with
    | left i =>
      simp only [mem_union, mem_map, Fin.castAddEmb_apply, mem_eL1]
      constructor
      · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
        · rw [Fin.castAdd_injective a b e] at hj
          exact hj
        · have := congrArg Fin.val e
          simp only [Fin.natAddEmb_apply, Fin.val_natAdd,
            Fin.val_castAdd] at this
          omega
      · exact fun h => Or.inl ⟨i, h, rfl⟩
    | right i =>
      simp only [mem_union, mem_map, Fin.castAddEmb_apply, mem_eL2]
      constructor
      · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
        · have := congrArg Fin.val e
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        · have e' : Fin.natAdd a j = Fin.natAdd a i := e
          rw [Fin.natAdd_injective b a e'] at hj
          exact hj
      · exact fun h => Or.inr ⟨i, h, rfl⟩
  right_inv q := by
    refine Prod.ext ?_ ?_
    · ext i
      simp only [mem_eL1, mem_union, mem_map, Fin.castAddEmb_apply]
      constructor
      · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
        · rw [Fin.castAdd_injective a b e] at hj
          exact hj
        · have := congrArg Fin.val e
          simp only [Fin.natAddEmb_apply, Fin.val_natAdd,
            Fin.val_castAdd] at this
          omega
      · exact fun h => Or.inl ⟨i, h, rfl⟩
    · ext i
      simp only [mem_eL2, mem_union, mem_map, Fin.castAddEmb_apply]
      constructor
      · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
        · have := congrArg Fin.val e
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        · have e' : Fin.natAdd a j = Fin.natAdd a i := e
          rw [Fin.natAdd_injective b a e'] at hj
          exact hj
      · exact fun h => Or.inr ⟨i, h, rfl⟩

theorem card_split (ε : Finset (Fin (a + b))) : ε.card = (eL1 ε).card + (eL2 ε).card := by
  conv_lhs => rw [← finsetSplit.symm_apply_apply ε]
  show (((eL1 ε).map (Fin.castAddEmb b)) ∪ ((eL2 ε).map (Fin.natAddEmb a))).card = _
  rw [card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨i, -, rfl⟩ := mem_map.mp hx
  obtain ⟨j, -, e⟩ := mem_map.mp hx'
  have := congrArg Fin.val e
  simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.castAddEmb_apply,
    Fin.val_castAdd] at this
  omega

theorem sum_split {M : Type*} [AddCommMonoid M] (k : ℕ) (G : Finset (Fin a) → Finset (Fin b) → M) :
    ∑ ε ∈ powersetCard k (univ : Finset (Fin (a + b))), G (eL1 ε) (eL2 ε) =
      ∑ y ∈ antidiagonal k, ∑ ε₁ ∈ powersetCard y.1 (univ : Finset (Fin a)),
        ∑ ε₂ ∈ powersetCard y.2 (univ : Finset (Fin b)), G ε₁ ε₂ := by
  classical
  have hL : ∀ {m : ℕ} (j : ℕ) (f : Finset (Fin m) → M),
      ∑ ε ∈ powersetCard j (univ : Finset (Fin m)), f ε = ∑ ε, if ε.card = j then f ε else 0 := by
    intro m j f
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [hL]
  rw [← finsetSplit.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ q : Finset (Fin a) × Finset (Fin b), eL1 (finsetSplit.symm q) = q.1 := fun q =>
    congrArg Prod.fst (finsetSplit.apply_symm_apply q)
  have h2 : ∀ q : Finset (Fin a) × Finset (Fin b), eL2 (finsetSplit.symm q) = q.2 := fun q =>
    congrArg Prod.snd (finsetSplit.apply_symm_apply q)
  simp only [h1, h2]
  have hc : ∀ q : Finset (Fin a) × Finset (Fin b), (finsetSplit.symm q).card = q.1.card + q.2.card := by
    intro q
    rw [card_split, h1, h2]
  simp only [hc]
  have hR : ∀ y ∈ antidiagonal k, ∑ ε₁ ∈ powersetCard y.1 (univ : Finset (Fin a)),
      ∑ ε₂ ∈ powersetCard y.2 (univ : Finset (Fin b)), G ε₁ ε₂ =
        ∑ ε₁, ∑ ε₂, if (ε₁.card, ε₂.card) = y then G ε₁ ε₂ else 0 := by
    intro y _
    rw [hL]
    refine Finset.sum_congr rfl fun ε₁ _ => ?_
    split_ifs with h1
    · rw [hL]
      refine Finset.sum_congr rfl fun ε₂ _ => ?_
      by_cases h2 : ε₂.card = y.2
      · have h3 : (ε₁.card, ε₂.card) = y := Prod.ext h1 h2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h3)]
      · have h3 : (ε₁.card, ε₂.card) ≠ y := fun h => h2 (congrArg Prod.snd h)
        simp [h2, h3]
    · symm
      refine Finset.sum_eq_zero fun ε₂ _ => ?_
      have h3 : (ε₁.card, ε₂.card) ≠ y := fun h => h1 (congrArg Prod.fst h)
      simp [h3]
  rw [Finset.sum_congr rfl hR]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε₁ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε₂ _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [HasAntidiagonal.mem_antidiagonal]

theorem hecke_block {M : Type*} [AddCommMonoid M] {F : GL (Fin (a + b)) ℚ_[p] → M}
    (hF : LeviInv a F) (k : ℕ) :
    ∑ x : RS.Idx p (a + b) k, F (rep x) = ∑ y ∈ antidiagonal k, (p ^ (y.1 * (b - y.2))) •
      ∑ x₁ : RS.Idx p a y.1, ∑ x₂ : RS.Idx p b y.2, F (blkG (rep x₁) (rep x₂)) := by
  rw [hecke_levi a hF k]
  have inner : ∀ ε : Finset (Fin (a + b)), ∑ d : {q : Pos ε // ¬ Cross a q} → Fin p, F (lrep a ε d) =
      ∑ f₁ : Pos (eL1 ε) → Fin p, ∑ f₂ : Pos (eL2 ε) → Fin p,
        F (blkG (repG (eL1 ε) f₁) (repG (eL2 ε) f₂)) := by
    intro ε
    rw [← Fintype.sum_prod_type', ← (splitE ε).sum_comp]
    exact Fintype.sum_congr _ _ fun d => by rw [lrep_eq]
  simp only [inner, card_cross]
  rw [Finset.sum_coe_sort (powersetCard k univ) (fun ε => (p ^ ((eL1 ε).card * (b - (eL2 ε).card))) •
      ∑ f₁ : Pos (eL1 ε) → Fin p, ∑ f₂ : Pos (eL2 ε) → Fin p,
        F (blkG (repG (eL1 ε) f₁) (repG (eL2 ε) f₂))),
    sum_split k (fun ε₁ ε₂ => (p ^ (ε₁.card * (b - ε₂.card))) •
      ∑ f₁ : Pos ε₁ → Fin p, ∑ f₂ : Pos ε₂ → Fin p, F (blkG (repG ε₁ f₁) (repG ε₂ f₂)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_sigma, Finset.smul_sum, ← Finset.sum_coe_sort (powersetCard y.1 univ)]
  refine Finset.sum_congr rfl fun ε₁ _ => ?_
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_coe_sort (powersetCard y.2 univ)]
  refine Finset.sum_congr rfl fun ε₂ _ => ?_
  rw [mem_powersetCard_univ.mp ε₁.2, mem_powersetCard_univ.mp ε₂.2]
  rfl

end Idx

end Selberg.Automorphic.Cusp
