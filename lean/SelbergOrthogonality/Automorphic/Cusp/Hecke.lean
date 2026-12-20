module

public import SelbergOrthogonality.Automorphic.Cusp.Norm

@[expose] public section

noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Selberg.Automorphic.Cusp

open Selberg Reduce

variable {n : ℕ}

def primePlace (p : ℕ) (hp : p.Prime) : Place where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  ne_bot := by simp [hp.ne_zero]

theorem one_add_singleAt_self (v : Place) (a : Loc v) : (1 + singleAt v a) v = 1 + a := by
  show (1 : Loc v) + singleAt v a v = 1 + a
  rw [singleAt_self]

theorem one_add_singleAt_ne {v w : Place} (h : w ≠ v) (a : Loc v) : (1 + singleAt v a) w = 1 := by
  show (1 : Loc w) + singleAt v a w = 1
  rw [singleAt_of_ne h, add_zero]

def localUnit (v : Place) (c : (Loc v)ˣ) : FiniteAdelesˣ where
  val := 1 + singleAt v ((c : Loc v) - 1)
  inv := 1 + singleAt v (((c⁻¹ : (Loc v)ˣ) : Loc v) - 1)
  val_inv := by
    refine FiniteAdeleRing.ext ℚ fun w => ?_
    show (1 + singleAt v _) w * (1 + singleAt v _) w = (1 : Loc w)
    by_cases h : w = v
    · subst h
      rw [one_add_singleAt_self, one_add_singleAt_self]
      simp
    · rw [one_add_singleAt_ne h, one_add_singleAt_ne h, one_mul]
  inv_val := by
    refine FiniteAdeleRing.ext ℚ fun w => ?_
    show (1 + singleAt v _) w * (1 + singleAt v _) w = (1 : Loc w)
    by_cases h : w = v
    · subst h
      rw [one_add_singleAt_self, one_add_singleAt_self]
      simp
    · rw [one_add_singleAt_ne h, one_add_singleAt_ne h, one_mul]

theorem localUnit_self (v : Place) (c : (Loc v)ˣ) : (localUnit v c : FiniteAdeles) v = c := by
  show (1 + singleAt v _) v = _
  rw [one_add_singleAt_self]; ring

theorem localUnit_ne {v w : Place} (h : w ≠ v) (c : (Loc v)ˣ) : (localUnit v c : FiniteAdeles) w = 1 :=
  one_add_singleAt_ne h _

def pLoc (v : Place) (p : ℕ) (hp : p ≠ 0) : (Loc v)ˣ :=
  Units.mk0 ((p : ℚ) : Loc v) (by
    rw [Rat.cast_natCast, ← map_natCast (algebraMap ℚ (Loc v))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hp))

theorem localComponent_scGL (w : Place) (c : FiniteAdelesˣ) :
    localComponent w (scGL c : GL (Fin n) FiniteAdeles) =
      Matrix.scalar (Fin n) ((c : FiniteAdeles) w) := by
  ext i j
  simp only [localComponent, scGL_val, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs
  · rfl
  · rfl

def heckePt (v : Place) (p : ℕ) (hp : p ≠ 0) : GL (Fin n) FiniteAdeles :=
  scGL (localUnit v (pLoc v p hp))

theorem heckePt_mem (v : Place) (p : ℕ) (hp : p ≠ 0) :
    heckePt (n := n) v p hp ∈ heckePoint v p n := by
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [heckePt, localComponent_scGL, localUnit_ne hw, map_one]
  · rw [heckePt, localComponent_scGL, localUnit_self, Matrix.scalar_apply]
    congr 1
    funext i
    exact (ite_eq_left_iff.mpr fun h => absurd i.2 h).symm

theorem localComponent_mul (w : Place) (g h : GL (Fin n) FiniteAdeles) :
    localComponent w (g * h) = localComponent w g * localComponent w h := by
  simp only [localComponent, Units.val_mul]
  exact Matrix.map_mul (f := evalAt w)

theorem one_mem_localMaximalCompact (v : Place) :
    (1 : GL (Fin n) FiniteAdeles) ∈ localMaximalCompact v := by
  have e : ∀ w : Place, localComponent w (1 : GL (Fin n) FiniteAdeles) = 1 := fun w => by
    simp only [localComponent, Units.val_one]
    exact Matrix.map_one (evalAt w) (map_zero _) (map_one _)
  refine ⟨fun w _ => e w, fun i j => ?_, fun i j => ?_⟩
  · rw [e, Matrix.one_apply]; split_ifs <;> simp
  · rw [inv_one, e, Matrix.one_apply]; split_ifs <;> simp

theorem isInt_mul {v : Place} {A B : Matrix (Fin n) (Fin n) (Loc v)}
    (hA : ∀ i j, A i j ∈ v.adicCompletionIntegers ℚ) (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers ℚ) :
    ∀ i j, (A * B) i j ∈ v.adicCompletionIntegers ℚ := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

theorem mul_mem_localMaximalCompact {v : Place} {g h : GL (Fin n) FiniteAdeles}
    (hg : g ∈ localMaximalCompact v) (hh : h ∈ localMaximalCompact v) :
    g * h ∈ localMaximalCompact v := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  · rw [localComponent_mul, hg.1 w hw, hh.1 w hw, one_mul]
  · rw [localComponent_mul]; exact isInt_mul hg.2.1 hh.2.1
  · rw [mul_inv_rev, localComponent_mul]; exact isInt_mul hh.2.2 hg.2.2

theorem isCosetReps_heckePt (v : Place) (p : ℕ) (hp : p ≠ 0) :
    IsCosetReps (n := n) v p n {heckePt v p hp} := by
  have hc : ∀ g, heckePt (n := n) v p hp * g = g * heckePt v p hp := fun g => scGL_comm _ g
  refine ⟨fun r hr => ?_, fun h hh => ?_⟩
  · rw [Finset.mem_singleton.mp hr]
    exact ⟨1, one_mem_localMaximalCompact v, 1, one_mem_localMaximalCompact v, _,
      heckePt_mem v p hp, by group⟩
  · obtain ⟨κ₁, hκ₁, κ₂, hκ₂, t, ht, rfl⟩ := hh
    have htt : t = heckePt v p hp := by
      apply Units.ext
      apply Reduce.matrix_ext_loc
      intro w
      rw [← Reduce.localComponent_eq_loc, ← Reduce.localComponent_eq_loc]
      by_cases hw : w = v
      · subst hw
        rw [ht.2, (heckePt_mem w p hp).2]
      · rw [ht.1 w hw, (heckePt_mem v p hp).1 w hw]
    subst htt
    refine ⟨heckePt v p hp, ⟨Finset.mem_singleton_self _, ?_⟩, fun r hr => Finset.mem_singleton.mp hr.1⟩
    have e : (heckePt (n := n) v p hp)⁻¹ * (κ₁ * heckePt v p hp * κ₂) = κ₁ * κ₂ := by
      rw [← hc κ₁]; group
    rw [e]
    exact mul_mem_localMaximalCompact hκ₁ hκ₂

end Selberg.Automorphic.Cusp
