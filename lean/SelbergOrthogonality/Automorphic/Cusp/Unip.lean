module

public import SelbergOrthogonality.Automorphic.Cusp.Calculus
public import SelbergOrthogonality.Automorphic.Reduce.Dense

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain
open scoped Topology

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

abbrev Idx (n : ℕ) := Fin n × Fin n

def InBlk (a : ℕ) (i j : Fin n) : Prop := (i : ℕ) < a ∧ a ≤ (j : ℕ)

instance (a : ℕ) (i j : Fin n) : Decidable (InBlk a i j) := by unfold InBlk; infer_instance

section Ring

variable {R : Type*} [CommRing R]

def nilp (a : ℕ) (x : Idx n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if InBlk a i j then x (i, j) else 0

theorem nilp_mul (a : ℕ) (x y : Idx n → R) : nilp a x * nilp a y = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, nilp]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : InBlk a i k
  · by_cases h2 : InBlk a k j
    · exfalso; unfold InBlk at h1 h2; omega
    · simp [h2]
  · simp [h1]

theorem nilp_add (a : ℕ) (x y : Idx n → R) : nilp a (x + y) = nilp a x + nilp a y := by
  ext i j
  simp only [nilp, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem nilp_zero (a : ℕ) : nilp a (0 : Idx n → R) = 0 := by
  ext i j
  simp [nilp]

def unipMat (a : ℕ) (x : Idx n → R) : Matrix (Fin n) (Fin n) R := 1 + nilp a x

theorem unipMat_mul (a : ℕ) (x y : Idx n → R) :
    unipMat a x * unipMat a y = unipMat a (x + y) := by
  simp only [unipMat, add_mul, mul_add, one_mul, mul_one, nilp_mul, add_zero, nilp_add]
  abel

theorem unipMat_zero (a : ℕ) : unipMat a (0 : Idx n → R) = 1 := by
  simp [unipMat, nilp_zero]

def unip (a : ℕ) (x : Idx n → R) : GL (Fin n) R where
  val := unipMat a x
  inv := unipMat a (-x)
  val_inv := by rw [unipMat_mul, add_neg_cancel, unipMat_zero]
  inv_val := by rw [unipMat_mul, neg_add_cancel, unipMat_zero]

theorem unip_coe (a : ℕ) (x : Idx n → R) : (unip a x : Matrix (Fin n) (Fin n) R) = unipMat a x :=
  rfl

theorem unip_mul (a : ℕ) (x y : Idx n → R) : unip a x * unip a y = unip a (x + y) :=
  Units.ext (unipMat_mul a x y)

theorem unip_zero (a : ℕ) : unip a (0 : Idx n → R) = 1 := Units.ext (unipMat_zero a)

theorem unip_neg (a : ℕ) (x : Idx n → R) : unip a (-x) = (unip a x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, unip_mul, neg_add_cancel, unip_zero]

theorem unip_map {S : Type*} [CommRing S] (f : R →+* S) (a : ℕ) (x : Idx n → R) :
    Matrix.GeneralLinearGroup.map f (unip a x) = unip a (f ∘ x) := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply, unip_coe, unipMat, nilp, Matrix.add_apply,
    Matrix.one_apply, Function.comp]
  split_ifs <;> simp

end Ring

theorem continuous_unip_real (a : ℕ) : Continuous fun x : Idx n → ℝ => unip (R := ℝ) a x := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun x : Idx n → ℝ => unipMat a x
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [unipMat, nilp, Matrix.add_apply]
    split_ifs
    · exact continuous_const.add (continuous_apply _)
    · exact continuous_const.add continuous_const
  · show Continuous fun x : Idx n → ℝ => unipMat a (-x)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [unipMat, nilp, Matrix.add_apply, Pi.neg_apply]
    split_ifs
    · exact continuous_const.add (continuous_apply _).neg
    · exact continuous_const.add continuous_const

theorem continuous_unip_adele (a : ℕ) :
    Continuous fun x : Idx n → FiniteAdeles => unip (R := FiniteAdeles) a x := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun x : Idx n → FiniteAdeles => unipMat a x
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [unipMat, nilp, Matrix.add_apply]
    split_ifs
    · exact continuous_const.add (continuous_apply _)
    · exact continuous_const.add continuous_const
  · show Continuous fun x : Idx n → FiniteAdeles => unipMat a (-x)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [unipMat, nilp, Matrix.add_apply, Pi.neg_apply]
    split_ifs
    · exact continuous_const.add (continuous_apply _).neg
    · exact continuous_const.add continuous_const

theorem exists_period (a : ℕ) (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) (h : GL (Fin n) FiniteAdeles) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : Idx n → ℤ,
      h⁻¹ * unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)) * h ∈ U := by
  set φ : (Idx n → FiniteAdeles) → GL (Fin n) FiniteAdeles := fun y => h⁻¹ * unip a y * h
  have hφc : Continuous φ :=
    (continuous_const.mul (continuous_unip_adele a)).mul continuous_const
  have hφadd : ∀ y z, φ (y + z) = φ y * φ z := by
    intro y z
    simp only [φ, ← unip_mul]
    group
  have hφ0 : φ 0 = 1 := by simp [φ, unip_zero]
  have hcoord : ∀ e : Idx n, ∃ N : ℕ, N ≠ 0 ∧ ∀ m : ℤ,
      φ (Pi.single e ((N : FiniteAdeles) * (m : FiniteAdeles))) ∈ U := by
    intro e
    have hopen : IsOpen ((fun c : FiniteAdeles => φ (Pi.single e c)) ⁻¹' (U : Set _)) :=
      hU.preimage (hφc.comp (continuous_single e))
    have h0 : (0 : FiniteAdeles) ∈ (fun c : FiniteAdeles => φ (Pi.single e c)) ⁻¹' (U : Set _) := by
      simp [Pi.single_zero, hφ0, U.one_mem]
    obtain ⟨N, hN, hNx⟩ := Reduce.exists_natCast_mul_mem_of_isCompact Reduce.isCompact_intAdeles
      (hopen.mem_nhds h0)
    exact ⟨N, hN, fun m => hNx _ (Reduce.intCast_mem_intAdeles m)⟩
  choose N hN hNm using hcoord
  refine ⟨∏ e, N e, Finset.prod_pos fun e _ => Nat.pos_of_ne_zero (hN e), fun k => ?_⟩
  have hsum : (fun e => (((∏ e', N e') * k e : ℤ) : FiniteAdeles)) =
      ∑ e, Pi.single e ((N e : FiniteAdeles) *
        (((∏ e' ∈ Finset.univ.erase e, N e') * k e : ℤ) : FiniteAdeles)) := by
    funext e'
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · simp only [Pi.single_eq_same]
      rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ e')]
      push_cast
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hall : ∀ (s : Finset (Idx n)) (f : Idx n → Idx n → FiniteAdeles), (∀ e, φ (f e) ∈ U) →
      φ (∑ e ∈ s, f e) ∈ U := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [hφ0]
    | insert e s he ih =>
      rw [Finset.sum_insert he, hφadd]
      exact U.mul_mem (hf e) ih
  show φ _ ∈ U
  rw [hsum]
  exact hall _ _ fun e => hNm e _

end Selberg.Automorphic.Cusp
