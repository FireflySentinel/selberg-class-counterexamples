module

public import SelbergOrthogonality.Automorphic.RS.Whittaker

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.RS

variable {n : ℕ} {R : Type*} [CommRing R]

def UT (j : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r c : Fin n, j ≤ (r : ℕ) → c ≤ r → M r c = if r = c then 1 else 0

theorem UT.zero_of_lt {j : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : UT j M) {r c : Fin n}
    (hr : j ≤ (r : ℕ)) (hc : c < r) : M r c = 0 := by
  rw [h r c hr hc.le, ite_eq_right (ne_of_gt hc)]

theorem UT.diag {j : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : UT j M) {r : Fin n}
    (hr : j ≤ (r : ℕ)) : M r r = 1 := by
  rw [h r r hr le_rfl, ite_eq_left rfl]

theorem UT.mono {i j : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : UT i M) (hij : i ≤ j) : UT j M :=
  fun r c hr hc => h r c (hij.trans hr) hc

theorem UT_one (j : ℕ) : UT j (1 : Matrix (Fin n) (Fin n) R) := fun _ _ _ _ => Matrix.one_apply

theorem UT_mul {j : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : UT j A) (hB : UT j B) :
    UT j (A * B) := by
  intro r c hr hc
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [hA.diag hr, one_mul, hB r c hr hc]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA.zero_of_lt hr h, zero_mul]
    · have hk' : j ≤ (k : ℕ) := hr.trans (Fin.le_def.mp h.le)
      rw [hB.zero_of_lt hk' (lt_of_le_of_lt hc h), mul_zero]
  · simp

theorem UT_inv {j : ℕ} (γ : GL (Fin n) R) (hγ : UT j (γ : Matrix (Fin n) (Fin n) R)) :
    UT j ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  set B := ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hγB : (γ : Matrix (Fin n) (Fin n) R) * B = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have key : ∀ m : ℕ, ∀ r : Fin n, n - (r : ℕ) ≤ m → j ≤ (r : ℕ) → ∀ c : Fin n, c ≤ r →
      B r c = if r = c then 1 else 0 := by
    intro m
    induction m with
    | zero => intro r hr; have := r.isLt; omega
    | succ m ih =>
      intro r hr hjr c hc
      have e := congrFun (congrFun hγB r) c
      rw [Matrix.mul_apply, Finset.sum_eq_single r] at e
      · rw [hγ.diag hjr, one_mul] at e
        rw [e, Matrix.one_apply]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [hγ.zero_of_lt hjr h, zero_mul]
        · have h' := Fin.lt_def.mp h
          rw [ih k (by omega) (by omega) c (hc.trans h.le), ite_eq_right (ne_of_gt (lt_of_le_of_lt hc h)),
            mul_zero]
      · simp
  intro r c hr hc
  exact key n r (by omega) hr c hc

def Hj (j : ℕ) : Subgroup (GL (Fin n) ℚ) where
  carrier := {γ | UT j (γ : Matrix (Fin n) (Fin n) ℚ)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul]
    exact UT_mul ha hb
  one_mem' := UT_one j
  inv_mem' {a} ha := UT_inv a ha

theorem mem_Hj {j : ℕ} {γ : GL (Fin n) ℚ} : γ ∈ Hj j ↔ UT j (γ : Matrix (Fin n) (Fin n) ℚ) :=
  Iff.rfl

theorem Hj_mono {i j : ℕ} (h : i ≤ j) : Hj (n := n) i ≤ Hj j := fun _ hγ => UT.mono hγ h

theorem UT_colM (j c : ℕ) (q : Fin n → R) : UT j (colM c q) := by
  intro r s _ hs
  simp only [colM, colN, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
  have : ¬ ((s : ℕ) = c ∧ (r : ℕ) < c) := by
    rintro ⟨h1, h2⟩
    have := Fin.le_def.mp hs
    omega
  rw [ite_eq_right this, add_zero]

theorem colGL_mem_Hj (j c : ℕ) (q : Fin n → ℚ) : colGL c q ∈ Hj (n := n) j := UT_colM j c q

def Levi (j : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r c : Fin n, (j ≤ (r : ℕ) ∨ j ≤ (c : ℕ)) → M r c = if r = c then 1 else 0

def leviM (j : ℕ) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if (r : ℕ) < j ∧ (c : ℕ) < j then M r c else if r = c then 1 else 0

theorem leviM_levi (j : ℕ) (M : Matrix (Fin n) (Fin n) R) : Levi j (leviM j M) := by
  intro r c h
  simp only [leviM, Matrix.of_apply]
  rw [ite_eq_right (by omega)]

theorem leviM_one (j : ℕ) : leviM j (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext r c
  simp only [leviM, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> rfl

theorem leviM_mul {j : ℕ} (A : Matrix (Fin n) (Fin n) R) {B : Matrix (Fin n) (Fin n) R}
    (hB : ∀ k c : Fin n, j ≤ (k : ℕ) → (c : ℕ) < j → B k c = 0) :
    leviM j (A * B) = leviM j A * leviM j B := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hr : (r : ℕ) < j
  · by_cases hc : (c : ℕ) < j
    · simp only [leviM, Matrix.of_apply, hr, hc, and_self, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : (k : ℕ) < j
      · simp [hk]
      · have hrk : r ≠ k := fun e => hk (e ▸ hr)
        simp only [hk, and_false, ↓reduceIte, ite_eq_right hrk, zero_mul, hB k c (by omega) hc,
          mul_zero]
    · rw [Finset.sum_eq_single c]
      · simp only [leviM, Matrix.of_apply, hr, hc, and_false, ↓reduceIte, mul_one]
      · intro k _ hk
        simp only [leviM, Matrix.of_apply, hc, and_false, ↓reduceIte, ite_eq_right hk, mul_zero]
      · simp
  · rw [Finset.sum_eq_single r]
    · simp only [leviM, Matrix.of_apply, hr, false_and, ↓reduceIte, one_mul]
    · intro k _ hk
      simp only [leviM, Matrix.of_apply, hr, false_and, ↓reduceIte, ite_eq_right (Ne.symm hk), zero_mul]
    · simp

theorem UT.blk {j : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : UT j M) :
    ∀ k c : Fin n, j ≤ (k : ℕ) → (c : ℕ) < j → M k c = 0 :=
  fun k c hk hc => h.zero_of_lt hk (Fin.lt_def.mpr (by omega))

def leviGL {j : ℕ} (γ : GL (Fin n) R) (hγ : UT j (γ : Matrix (Fin n) (Fin n) R)) : GL (Fin n) R where
  val := leviM j γ
  inv := leviM j ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  val_inv := by
    rw [← leviM_mul _ (UT_inv γ hγ).blk, ← Units.val_mul, mul_inv_cancel, Units.val_one, leviM_one]
  inv_val := by
    rw [← leviM_mul _ hγ.blk, ← Units.val_mul, inv_mul_cancel, Units.val_one, leviM_one]

theorem UT_decomp {j : ℕ} (γ : GL (Fin n) R) (hγ : UT j (γ : Matrix (Fin n) (Fin n) R)) :
    UT 0 ((γ * (leviGL γ hγ)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  have hi := UT_inv γ hγ
  intro r c _ hc
  show ((γ : Matrix (Fin n) (Fin n) R) * leviM j ((γ⁻¹ : GL (Fin n) R) :
    Matrix (Fin n) (Fin n) R)) r c = _
  by_cases hcj : (c : ℕ) < j
  · have hcol : ∀ k, leviM j ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k c =
        ((γ⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k c := by
      intro k
      simp only [leviM, Matrix.of_apply]
      by_cases hk : (k : ℕ) < j
      · simp [hk, hcj]
      · have hkc : k ≠ c := fun e => hk (e ▸ hcj)
        simp only [hk, false_and, ↓reduceIte, ite_eq_right hkc]
        exact (hi.blk k c (by omega) hcj).symm
    rw [Matrix.mul_apply]
    simp_rw [hcol]
    rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · simp only [leviM, Matrix.of_apply, hcj, and_false, ↓reduceIte, mul_one]
      exact hγ r c (by have := Fin.le_def.mp hc; omega) hc
    · intro k _ hk
      simp only [leviM, Matrix.of_apply, hcj, and_false, ↓reduceIte, ite_eq_right hk, mul_zero]
    · simp

theorem levi_leviGL {j : ℕ} (γ : GL (Fin n) R) (hγ : UT j (γ : Matrix (Fin n) (Fin n) R)) :
    Levi j ((leviGL γ hγ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := leviM_levi j _

theorem levi_inv {j : ℕ} (γ : GL (Fin n) R) (hγ : UT j (γ : Matrix (Fin n) (Fin n) R)) :
    Levi j (((leviGL γ hγ)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := leviM_levi j _

theorem unitri_closure : ∀ (k : ℕ) (u : GL (Fin n) R),
    UT 0 (u : Matrix (Fin n) (Fin n) R) →
    (∀ r c : Fin n, k ≤ (c : ℕ) → (u : Matrix (Fin n) (Fin n) R) r c = if r = c then 1 else 0) →
    u ∈ Subgroup.closure {g : GL (Fin n) R | ∃ c q, g = colGL c q}
  | 0, u, _, h => by
    have : u = 1 := Units.ext (by ext r c; rw [h r c (Nat.zero_le _), Units.val_one, Matrix.one_apply])
    rw [this]
    exact one_mem _
  | k + 1, u, hu, h => by
    by_cases hk : k < n
    · set a : Fin n → R := fun r => (u : Matrix (Fin n) (Fin n) R) r ⟨k, hk⟩
      have hrow : ∀ s : Fin n, (u : Matrix (Fin n) (Fin n) R) ⟨k, hk⟩ s =
          if (⟨k, hk⟩ : Fin n) = s then 1 else 0 := by
        intro s
        by_cases hs : (s : ℕ) ≤ k
        · exact hu _ _ (Nat.zero_le _) (Fin.le_def.mpr hs)
        · rw [h _ s (by omega)]
      set u' := colGL k (-a) * u
      have hu' : (u' : Matrix (Fin n) (Fin n) R) = u - colN k a := by
        show colM k (-a) * (u : Matrix (Fin n) (Fin n) R) = _
        ext r s
        rw [colM, add_mul, one_mul, Matrix.add_apply, colN_mul_apply hk, Matrix.sub_apply,
          hrow]
        simp only [colN, Matrix.of_apply, Pi.neg_apply]
        by_cases hs : (⟨k, hk⟩ : Fin n) = s
        · subst hs
          simp only [↓reduceIte, mul_one, true_and]
          split_ifs <;> ring
        · have : ¬ ((s : ℕ) = k) := fun e => hs (Fin.ext e.symm)
          simp [hs, this]
      have hmem : u' ∈ Subgroup.closure {g : GL (Fin n) R | ∃ c q, g = colGL c q} := by
        refine unitri_closure k u' ?_ ?_
        · rw [hu']
          intro r s hr hs
          rw [Matrix.sub_apply, hu r s hr hs]
          simp only [colN, Matrix.of_apply]
          have : ¬ ((s : ℕ) = k ∧ (r : ℕ) < k) := by
            rintro ⟨h1, h2⟩; have := Fin.le_def.mp hs; omega
          rw [ite_eq_right this, sub_zero]
        · intro r s hs
          rw [hu', Matrix.sub_apply]
          by_cases hsk : (s : ℕ) = k
          · have hs' : s = ⟨k, hk⟩ := Fin.ext hsk
            subst hs'
            simp only [colN, Matrix.of_apply, true_and, a]
            by_cases hr : (r : ℕ) < k
            · rw [ite_eq_left hr, sub_self, ite_eq_right (fun e => by rw [e] at hr; simp at hr)]
            · rw [ite_eq_right hr, sub_zero]
              by_cases hrk : (r : ℕ) = k
              · have : r = ⟨k, hk⟩ := Fin.ext hrk
                subst this
                exact hrow _
              · exact hu r _ (Nat.zero_le _) (Fin.le_def.mpr (by omega))
          · rw [h r s (by omega)]
            simp only [colN, Matrix.of_apply, hsk, false_and, ↓reduceIte, sub_zero]
      have e : u = colGL k a * u' := by
        rw [← mul_assoc, colGL_mul, add_neg_cancel, colGL_zero, one_mul]
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, a, rfl⟩) hmem
    · exact unitri_closure k u hu fun r c hc => h r c (by have := c.isLt; omega)

theorem mem_closure_of_UT0 (u : GL (Fin n) R) (hu : UT 0 (u : Matrix (Fin n) (Fin n) R)) :
    u ∈ Subgroup.closure {g : GL (Fin n) R | ∃ c q, g = colGL c q} :=
  unitri_closure n u hu fun r c hc => absurd c.isLt (by omega)

end Selberg.Automorphic.RS
