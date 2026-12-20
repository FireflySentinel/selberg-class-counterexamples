module

public import SelbergOrthogonality.Automorphic.Cusp.LeviCuts
public import SelbergOrthogonality.Automorphic.Cusp.Irred
public import SelbergOrthogonality.Automorphic.Reduce.AutClosure

@[expose] public section

noncomputable section

open Finset Matrix

namespace Selberg.Automorphic.Cusp

open Selberg

section Shift

variable {R : Type*} [CommRing R]

theorem unip_eq_one_of_le {n a : ℕ} (h : n ≤ a) (x : Idx n → R) : unip a x = 1 := by
  ext i j
  have hb : ¬ InBlk a i j := fun hb => by
    have := j.2
    unfold InBlk at hb
    omega
  simp [unip_coe, unipMat, nilp, hb]

def shiftW (m : ℕ) {s : ℕ} (w : Idx s → R) : Idx (m + s) → R := fun e =>
  if h : m ≤ (e.1 : ℕ) ∧ m ≤ (e.2 : ℕ) then
    w (⟨e.1 - m, by have := e.1.2; omega⟩, ⟨e.2 - m, by have := e.2.2; omega⟩) else 0

theorem blkG_one_unip (m c : ℕ) {s : ℕ} (w : Idx s → R) :
    blkG (1 : GL (Fin m) R) (unip c w) = unip (m + c) (shiftW m w) := by
  ext i j
  simp only [coe_blkG, unip_coe]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blkM_cc]
      have hb : ¬ InBlk (m + c) (Fin.castAdd s i) (Fin.castAdd s j) := fun hb => by
        have := j.2
        simp only [InBlk, Fin.val_castAdd] at hb
        omega
      simp [unipMat, nilp, hb, Matrix.one_apply]
    | right j =>
      rw [blkM_cn]
      have hne : (Fin.castAdd s i : Fin (m + s)) ≠ Fin.natAdd m j := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := i.2
        omega
      simp only [unipMat, nilp, Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add]
      split_ifs with h1
      · have hi : ¬ (m ≤ ((Fin.castAdd s i : Fin (m + s)) : ℕ) ∧
            m ≤ ((Fin.natAdd m j : Fin (m + s)) : ℕ)) := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          have := i.2
          omega
        simp only [shiftW, hi, ↓reduceDIte]
      · rfl
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blkM_nc]
      have hb : ¬ InBlk (m + c) (Fin.natAdd m i) (Fin.castAdd s j) := fun hb => by
        have := j.2
        simp only [InBlk, Fin.val_castAdd, Fin.val_natAdd] at hb
        omega
      have hne : (Fin.natAdd m i : Fin (m + s)) ≠ Fin.castAdd s j := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := j.2
        omega
      simp [unipMat, nilp, hb, hne]
    | right j =>
      rw [blkM_nn]
      have hiff : InBlk (m + c) (Fin.natAdd m i) (Fin.natAdd m j) ↔ InBlk c i j := by
        simp only [InBlk, Fin.val_natAdd]
        omega
      have hw : shiftW m w (Fin.natAdd m i, Fin.natAdd m j) = w (i, j) := by
        simp only [shiftW, Fin.val_natAdd, Nat.le_add_right, and_self, ↓reduceDIte]
        congr 1
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
      simp only [unipMat, nilp, Matrix.add_apply, Matrix.one_apply, Fin.natAdd_inj]
      by_cases h : InBlk c i j
      · simp only [h, hiff.mpr h, ↓reduceIte, hw]
      · simp only [h, mt hiff.mp h, ↓reduceIte]

end Shift

variable {n : ℕ}

def UInv (C : Finset ℕ) (ψ : Fn n) : Prop :=
  ∀ c ∈ C, ∀ (w : Idx n → FiniteAdeles) (g : AdelicGL n), ψ (g.1, unip c w * g.2) = ψ g

theorem IsParForm.uInv {C : Finset ℕ} {ψ : Fn n} (h : IsParForm C ψ) : UInv C ψ := by
  intro c hc w g
  have e := h.unip c hc 0 w g
  rw [unip_zero] at e
  have e2 : ((1 : GL (Fin n) ℝ), Cusp.unip c w) * g = (g.1, Cusp.unip c w * g.2) :=
    Prod.ext (one_mul _) rfl
  rw [← e2]
  exact e

theorem nInvL_of : ∀ (l : List ℕ) (ψ : Fn (sz l)), UInv (cutsL l) ψ → NInvL l ψ
  | [], _, _ => trivial
  | [m], ψ, _ => ⟨fun w g => by
      rw [unip_eq_one_of_le (show m + sz [] ≤ m by simp) w, one_mul], fun _ _ => trivial⟩
  | m :: m' :: l, ψ, h => ⟨fun w g => h m (by simp [cutsL]) w g, fun g₁ g =>
      nInvL_of (m' :: l) _ (fun c hc w y => by
        have e1 : blkG g₁.2 (unip c w * y.2) = unip (m + c) (shiftW m w) * blkG g₁.2 y.2 := by
          rw [← blkG_one_unip, ← blkG_mul, one_mul]
        have e : blkAd g₁ (y.1, unip c w * y.2) * g =
            ((blkAd g₁ y * g).1, unip (m + c) (shiftW m w) * (blkAd g₁ y * g).2) := by
          refine Prod.ext rfl ?_
          show blkG g₁.2 (unip c w * y.2) * g.2 = unip (m + c) (shiftW m w) * (blkG g₁.2 y.2 * g.2)
          rw [e1, mul_assoc]
        show ψ (blkAd g₁ (y.1, unip c w * y.2) * g) = ψ (blkAd g₁ y * g)
        rw [e]
        exact h (m + c) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)) _ _)⟩

def autoCusp (m : ℕ) : Submodule ℂ (Fn m) where
  carrier := {f | ∃ A : Submodule ℂ (Fn m), IsStable A ∧
    (∀ g ∈ A, IsAutomorphicForm g ∧ IsCuspForm g) ∧ f ∈ A}
  zero_mem' := ⟨⊥, stable_bot, fun g hg => by
    rw [Submodule.mem_bot] at hg
    subst hg
    exact ⟨isAutomorphicForm_zero, isCuspForm_zero⟩, Submodule.zero_mem _⟩
  add_mem' := by
    rintro f f' ⟨A, hA, hAc, hf⟩ ⟨B, hB, hBc, hf'⟩
    have hAB : ∀ g ∈ A ⊔ B, IsAutomorphicForm g ∧ IsCuspForm g := by
      intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg
      exact ⟨(hAc a ha).1.add (hBc b hb).1,
        (hAc a ha).2.add (hAc a ha).1 (hBc b hb).1 (hBc b hb).2⟩
    exact ⟨A ⊔ B, stable_sup hA hB le_sup_left le_sup_right
      (fun g hg => (hAB g hg).1.lieSmooth), hAB, Submodule.add_mem_sup hf hf'⟩
  smul_mem' := by
    rintro c _ ⟨A, hA, hAc, hf⟩
    exact ⟨A, hA, hAc, A.smul_mem c hf⟩

theorem autoCusp_stable (m : ℕ) : IsStable (autoCusp m) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro f ⟨A, hA, hAc, hf⟩ h
    exact ⟨A, hA, hAc, hA.1 f hf h⟩
  · rintro f ⟨A, hA, hAc, hf⟩ k hk
    exact ⟨A, hA, hAc, hA.2.1 f hf k hk⟩
  · rintro f ⟨A, hA, hAc, hf⟩ X
    exact ⟨A, hA, hAc, hA.2.2 f hf X⟩

theorem autoCusp_mem {m : ℕ} {f : Fn m} (hf : f ∈ autoCusp m) : IsAutomorphicForm f ∧ IsCuspForm f := by
  obtain ⟨A, -, hAc, hf⟩ := hf
  exact hAc f hf

theorem le_autoCusp {m : ℕ} {A : Submodule ℂ (Fn m)} (hA : IsStable A)
    (hAc : ∀ g ∈ A, IsAutomorphicForm g ∧ IsCuspForm g) : A ≤ autoCusp m :=
  fun _ hf => ⟨A, hA, hAc, hf⟩

end Selberg.Automorphic.Cusp
