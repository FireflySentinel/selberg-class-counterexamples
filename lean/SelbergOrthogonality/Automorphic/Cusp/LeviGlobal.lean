module

public import SelbergOrthogonality.Automorphic.Cusp.LeviBlock
public import SelbergOrthogonality.Automorphic.Cusp.Exact

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

variable {a b : ℕ}

theorem blkM_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    (blkM X Y).map f = blkM (X.map f) (Y.map f) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkG_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL (Fin a) R) (h : GL (Fin b) R) :
    Matrix.GeneralLinearGroup.map f (blkG g h) =
      blkG (Matrix.GeneralLinearGroup.map f g) (Matrix.GeneralLinearGroup.map f h) := by
  ext1
  exact blkM_map f (g : Matrix (Fin a) (Fin a) R) (h : Matrix (Fin b) (Fin b) R)

theorem blkG_mul {R : Type*} [CommRing R] (g g' : GL (Fin a) R) (h h' : GL (Fin b) R) :
    blkG (g * g') (h * h') = blkG g h * blkG g' h' := by
  ext1
  rw [Units.val_mul, coe_blkG, coe_blkG, coe_blkG, blkM_mul, Units.val_mul, Units.val_mul]

theorem blkG_one {R : Type*} [CommRing R] : blkG (1 : GL (Fin a) R) (1 : GL (Fin b) R) = 1 := by
  ext1
  rw [coe_blkG, Units.val_one, Units.val_one, Units.val_one, blkM_one]

theorem loc_blkM (v : Place) (X : Matrix (Fin a) (Fin a) FiniteAdeles)
    (Y : Matrix (Fin b) (Fin b) FiniteAdeles) : loc v (blkM X Y) = blkM (loc v X) (loc v Y) :=
  blkM_map (evalAt v) X Y

theorem iota_blkG (v : Place) (g : GL (Fin a) ℚ_[pr v]) (h : GL (Fin b) ℚ_[pr v]) :
    iota v (blkG g h) = blkG (iota v g) (iota v h) := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [coe_blkG, loc_blkM, ← localComponent_eq_loc, ← localComponent_eq_loc,
    ← localComponent_eq_loc]
  by_cases hw : w = v
  · subst hw
    simp only [iota, MonoidHom.comp_apply, localComponent_eq_loc, loc_liftGL_self]
    rw [ofP, blkG_map]
    rfl
  · simp only [iota, MonoidHom.comp_apply, localComponent_liftGL_ne hw]
    rw [blkM_one]

theorem blkUp_blkM {R : Type*} [CommRing R] (X : Matrix (Fin a) (Fin a) R)
    (Y : Matrix (Fin b) (Fin b) R) : BlkUp a (blkM X Y) := by
  intro i j hi hj
  induction i using Fin.addCases with
  | left i => simp only [Fin.val_castAdd] at hi; omega
  | right i =>
    induction j using Fin.addCases with
    | left j => exact blkM_nc X Y i j
    | right j => simp only [Fin.val_natAdd] at hj; omega

def blkAd (m₁ : AdelicGL a) (m₂ : AdelicGL b) : AdelicGL (a + b) :=
  (blkG m₁.1 m₂.1, blkG m₁.2 m₂.2)

def lev (ψ : Fn (a + b)) (g : AdelicGL (a + b)) : AdelicGL a × AdelicGL b → ℂ :=
  fun m => ψ (blkAd m.1 m.2 * g)

def hk1 (R : Finset (GL (Fin a) FiniteAdeles)) (f : AdelicGL a × AdelicGL b → ℂ) :
    AdelicGL a × AdelicGL b → ℂ :=
  fun m => ∑ r ∈ R, f ((m.1.1, m.1.2 * r), m.2)

def hk2 (R : Finset (GL (Fin b) FiniteAdeles)) (f : AdelicGL a × AdelicGL b → ℂ) :
    AdelicGL a × AdelicGL b → ℂ :=
  fun m => ∑ r ∈ R, f (m.1, (m.2.1, m.2.2 * r))

theorem sum_adR {n : ℕ} {M : Type*} [AddCommMonoid M] (v : Place) (k : ℕ)
    (f : GL (Fin n) FiniteAdeles → M) :
    ∑ r ∈ adR v n k, f r = ∑ x : RS.Idx (pr v) n k, f (iota v (rep x)) := by
  rw [adR, Finset.sum_map]
  rfl

theorem lev_hecke {ψ : Fn (a + b)}
    (hψ : ∀ (w : Idx (a + b) → FiniteAdeles) (g : AdelicGL (a + b)), ψ (g.1, unip a w * g.2) = ψ g)
    (v : Place) {g : AdelicGL (a + b)} (hg : localComponent v g.2 = 1) (k : ℕ) :
    lev (heckeL (adR v (a + b) k) ψ) g = ∑ j ∈ antidiagonal k, ((pr v) ^ (j.1 * (b - j.2)) : ℕ) •
      hk1 (adR v a j.1) (hk2 (adR v b j.2) (lev ψ g)) := by
  funext m
  simp only [lev, heckeL_apply, Finset.sum_apply]
  rw [sum_adR]
  have e1 : ∀ x : RS.Idx (pr v) (a + b) k, rightFinite (iota v (rep x)) ψ (blkAd m.1 m.2 * g) =
      ψ ((blkAd m.1 m.2 * g).1, blkG m.1.2 m.2.2 * iota v (rep x) * g.2) := by
    intro x
    show ψ ((blkAd m.1 m.2 * g).1, (blkAd m.1 m.2 * g).2 * iota v (rep x)) = _
    congr 2
    show blkG m.1.2 m.2.2 * g.2 * iota v (rep x) = _
    rw [mul_assoc, mul_assoc, commute_away hg]
  simp only [e1]
  rw [hecke_block (leviInv_global hψ v _ (blkUp_blkM _ _) g.2) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply]
  congr 1
  simp only [hk1, hk2, lev]
  rw [sum_adR]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [sum_adR]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  show ψ _ = ψ (blkAd ((m.1.1, m.1.2 * iota v (rep x₁)) : AdelicGL a)
    ((m.2.1, m.2.2 * iota v (rep x₂)) : AdelicGL b) * g)
  congr 1
  refine Prod.ext rfl ?_
  show blkG m.1.2 m.2.2 * iota v (blkG (rep x₁) (rep x₂)) * g.2 =
    blkG (m.1.2 * iota v (rep x₁)) (m.2.2 * iota v (rep x₂)) * g.2
  rw [iota_blkG, blkG_mul]

end Selberg.Automorphic.Cusp
