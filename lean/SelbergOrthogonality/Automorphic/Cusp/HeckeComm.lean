module

public import SelbergOrthogonality.Automorphic.Cusp.Exact
public import SelbergOrthogonality.Automorphic.Cusp.Cartan
public import SelbergOrthogonality.Automorphic.RS.Coset

@[expose] public section

noncomputable section

open Finset IsDedekindDomain Selberg.Automorphic.Local Selberg.Automorphic.Reduce
  Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def lG (v : Place) : GL (Fin n) ℚ_[pr v] →* GL (Fin n) FiniteAdeles := (liftGL v).comp (ofP v)

def pG (v : Place) : GL (Fin n) FiniteAdeles →* GL (Fin n) ℚ_[pr v] := (toP v).comp (locG v)

theorem pG_lG (v : Place) (g : GL (Fin n) ℚ_[pr v]) : pG v (lG v g) = g := by
  simp only [pG, lG, MonoidHom.comp_apply, locG_liftGL, toP_ofP]

theorem ofP_toP (v : Place) (g : GL (Fin n) (Loc v)) : ofP v (toP v g) = g := by
  ext i j
  simp [toP, ofP]

theorem lG_pG (v : Place) {h : GL (Fin n) FiniteAdeles}
    (hh : ∀ w, w ≠ v → localComponent w h = 1) : lG v (pG v h) = h := by
  refine Units.ext (matrix_ext_loc fun w => ?_)
  by_cases hw : w = v
  · subst hw
    simp only [lG, pG, MonoidHom.comp_apply, ofP_toP]
    rw [loc_liftGL_self]
    rfl
  · rw [← localComponent_eq_loc, ← localComponent_eq_loc, hh w hw]
    exact localComponent_liftGL_ne hw _

theorem lG_mem_Kv_iff (v : Place) (κ : GL (Fin n) ℚ_[pr v]) :
    lG v κ ∈ localMaximalCompact v ↔ κ ∈ congr (p := pr v) n 0 := by
  constructor
  · intro h
    obtain ⟨-, h⟩ := (mem_Kv_iff v _).mp h
    have e := pG_lG v κ
    simp only [pG, MonoidHom.comp_apply] at e
    rwa [e] at h
  · exact liftGL_mem_Kv v

def locDC (v : Place) (p k : ℕ) : Set (GL (Fin n) ℚ_[pr v]) :=
  {y | lG v y ∈ heckeDoubleCoset v p k}

theorem biInv_locDC (v : Place) (p k : ℕ) : BiInv (congr (p := pr v) n 0) (locDC v p k) := by
  rintro y ⟨κ₁, h1, κ₂, h2, t, ht, e⟩ κ hκ κ' hκ'
  refine ⟨lG v κ * κ₁, mul_mem_localMaximalCompact ((lG_mem_Kv_iff v κ).mpr hκ) h1,
    κ₂ * lG v κ', mul_mem_localMaximalCompact h2 ((lG_mem_Kv_iff v κ').mpr hκ'), t, ht, ?_⟩
  rw [map_mul, map_mul, e]
  group

theorem comp_of_reps {v : Place} {p k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) : ∀ r ∈ R, ∀ w, w ≠ v → localComponent w r = 1 :=
  fun r hr _ hw => localComponent_eq_one_of_mem (hR.1 r hr) hw

open Classical in
theorem isReps_loc {v : Place} {p k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) :
    IsReps (congr (p := pr v) n 0) (locDC v p k) (R.image (pG v)) := by
  have hc := comp_of_reps hR
  refine ⟨fun y hy => ?_, fun a ha => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    show lG v (pG v r) ∈ heckeDoubleCoset v p k
    rw [lG_pG v (hc r hr)]
    exact hR.1 r hr
  · obtain ⟨r, ⟨hr, hra⟩, hu⟩ := hR.2 (lG v a) ha
    refine ⟨pG v r, ⟨Finset.mem_image_of_mem _ hr, ?_⟩, ?_⟩
    · rw [← lG_mem_Kv_iff, map_mul, map_inv, lG_pG v (hc r hr)]
      exact hra
    · rintro y ⟨hy, hya⟩
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy
      rw [← lG_mem_Kv_iff, map_mul, map_inv, lG_pG v (hc r' hr')] at hya
      rw [hu r' ⟨hr', hya⟩]

open Classical in
theorem sum_pG {M : Type*} [AddCommMonoid M] {v : Place} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : ∀ r ∈ R, ∀ w, w ≠ v → localComponent w r = 1) (f : GL (Fin n) FiniteAdeles → M) :
    ∑ r ∈ R, f r = ∑ y ∈ R.image (pG v), f (lG v y) := by
  rw [Finset.sum_image fun r hr r' hr' h => by
    rw [← lG_pG v (hR r hr), h, lG_pG v (hR r' hr')]]
  exact Finset.sum_congr rfl fun r hr => by rw [lG_pG v (hR r hr)]

theorem localHeckeComm : LocalHeckeComm n := by
  intro v p k k' R R' _ _ _ _ _ _ hR hR' φ hφ
  classical
  funext x
  simp only [heckeL_apply, Finset.sum_apply, rightFinite]
  let Φ : GL (Fin n) ℚ_[pr v] → ℂ := fun y => φ (x.1, x.2 * lG v y)
  have hΦ : ∀ g, ∀ κ ∈ congr (p := pr v) n 0, Φ (g * κ) = Φ g := fun g κ hκ => by
    have := congrFun (hφ (lG v κ) ((lG_mem_Kv_iff v κ).mpr hκ)) (x.1, x.2 * lG v g)
    simp only [rightFinite] at this
    simp only [Φ, map_mul, ← mul_assoc]
    exact this
  have e : ∀ (S S' : Finset (GL (Fin n) FiniteAdeles)),
      (∀ r ∈ S, ∀ w, w ≠ v → localComponent w r = 1) →
      (∀ r ∈ S', ∀ w, w ≠ v → localComponent w r = 1) →
      ∑ r ∈ S, ∑ r' ∈ S', φ (x.1, x.2 * r * r') =
        ∑ a ∈ S.image (pG v), ∑ b ∈ S'.image (pG v), Φ (a * b) := by
    intro S S' hS hS'
    rw [sum_pG hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_pG hS']
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Φ, map_mul, mul_assoc]
  rw [e R R' (comp_of_reps hR) (comp_of_reps hR'), e R' R (comp_of_reps hR') (comp_of_reps hR)]
  exact hecke_comm_padic (biInv_locDC v p k) (biInv_locDC v p k') (isReps_loc hR) (isReps_loc hR')
    Φ hΦ

end Selberg.Automorphic.Cusp
