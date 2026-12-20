module

public import SelbergDefinitions.Automorphic.RS.Coset
public import SelbergOrthogonality.Automorphic.RS.Hermite
public import SelbergOrthogonality.Automorphic.Reduce.Local

@[expose] public section

noncomputable section

open Finset Matrix IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem mem_integers_iff (v : Place) (x : Loc v) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖eL v x‖ ≤ 1 := by
  constructor
  · intro hx
    exact (PadicInt.mem_subring_iff _).mp ((adicCompletion.padicEquiv_bijOn v).mapsTo hx)
  · intro hx
    obtain ⟨y, hy, hxy⟩ :=
      (adicCompletion.padicEquiv_bijOn v).surjOn ((PadicInt.mem_subring_iff _).mpr hx)
    rwa [(adicCompletion.padicEquiv v).injective hxy] at hy

theorem pr_eq {v : Place} {p : ℕ} (hv : v.asIdeal = Ideal.span {(p : ℤ)}) : pr v = p := by
  have key : ∀ m : ℕ, pr v ∣ m ↔ p ∣ m := by
    intro m
    change natGenerator v ∣ m ↔ _
    rw [natGenerator_dvd_iff, Ideal.mem_map_of_equiv]
    simp only [eq_intCast, Int.cast_id, exists_eq_right, hv, Ideal.mem_span_singleton]
    exact Int.natCast_dvd_natCast
  exact Nat.dvd_antisymm ((key p).mpr dvd_rfl) ((key (pr v)).mp dvd_rfl)

def toP (v : Place) : GL (Fin n) (Loc v) →* GL (Fin n) ℚ_[pr v] :=
  Matrix.GeneralLinearGroup.map (eL v).toRingHom

theorem toP_ofP (v : Place) (g : GL (Fin n) ℚ_[pr v]) : toP v (ofP v g) = g := by
  ext i j
  simp [toP, ofP]

def locG (v : Place) : GL (Fin n) FiniteAdeles →* GL (Fin n) (Loc v) :=
  Matrix.GeneralLinearGroup.map (evalAt v)

theorem mem_Kv_iff (v : Place) (h : GL (Fin n) FiniteAdeles) :
    h ∈ localMaximalCompact v ↔ (∀ w, w ≠ v → localComponent w h = 1) ∧
      toP v (locG v h) ∈ congr (p := pr v) n 0 := by
  rw [mem_K_iff, ← map_inv, ← map_inv]
  simp only [localMaximalCompact, Set.mem_ofPred]
  refine and_congr_right' (and_congr ?_ ?_)
  · exact forall_congr' fun i => forall_congr' fun j => mem_integers_iff v _
  · exact forall_congr' fun i => forall_congr' fun j => mem_integers_iff v _

theorem localComponent_mul' (w : Place) (a b : GL (Fin n) FiniteAdeles) :
    localComponent w (a * b) = localComponent w a * localComponent w b := by
  rw [localComponent_eq_loc, localComponent_eq_loc, localComponent_eq_loc, Units.val_mul, loc_mul]

theorem localComponent_liftGL_ne {v w : Place} (hw : w ≠ v) (g : GL (Fin n) (Loc v)) :
    localComponent w (liftGL v g) = 1 := by
  rw [localComponent_eq_loc]
  exact loc_liftMat_of_ne hw _

theorem locG_liftGL (v : Place) (g : GL (Fin n) (Loc v)) : locG v (liftGL v g) = g :=
  Units.ext (loc_liftGL_self v g)

theorem liftGL_mem_Kv (v : Place) {κ : GL (Fin n) ℚ_[pr v]} (hκ : κ ∈ congr (p := pr v) n 0) :
    liftGL v (ofP v κ) ∈ localMaximalCompact v := by
  rw [mem_Kv_iff, locG_liftGL, toP_ofP]
  exact ⟨fun w hw => localComponent_liftGL_ne hw _, hκ⟩

theorem diag_eq (v : Place) (k : ℕ) (i : Fin n) :
    eL v (if (i : ℕ) < k then (((pr v : ℕ) : ℚ) : Loc v) else 1) =
      (pr v : ℚ_[pr v]) ^ ind (tS n k) i := by
  by_cases hi : (i : ℕ) < k
  · simp [ind, tS, hi, Rat.cast_natCast]
  · simp [ind, tS, hi]

theorem heckeT_mem (v : Place) (k : ℕ) :
    liftGL v (ofP v (pN (p := pr v) (ind (tS n k)))) ∈ heckePoint v (pr v) k := by
  refine ⟨fun w hw => localComponent_liftGL_ne hw _, ?_⟩
  rw [localComponent_eq_loc, loc_liftGL_self]
  refine Matrix.ext fun i j => ?_
  change (eL v).symm (((pN (p := pr v) (ind (tS n k)) : GL (Fin n) ℚ_[pr v]) :
    Matrix (Fin n) (Fin n) ℚ_[pr v]) i j) = _
  rw [coe_pN_ind]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq, ← diag_eq v k i, RingEquiv.symm_apply_apply]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h, map_zero]

theorem locT (v : Place) {k : ℕ} {t : GL (Fin n) FiniteAdeles} (ht : t ∈ heckePoint v (pr v) k) :
    toP v (locG v t) = pN (ind (tS n k)) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  change eL v (localComponent v t i j) = _
  rw [ht.2, coe_pN_ind]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq, diag_eq v k i]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h, map_zero]

def adRep (v : Place) {k : ℕ} (x : Idx (pr v) n k) : GL (Fin n) FiniteAdeles :=
  liftGL v (ofP v (rep x))

theorem toP_locG_adRep (v : Place) {k : ℕ} (x : Idx (pr v) n k) :
    toP v (locG v (adRep v x)) = rep x := by
  rw [adRep, locG_liftGL, toP_ofP]

theorem adRep_injective (v : Place) (k : ℕ) :
    Function.Injective (adRep (n := n) v (k := k)) := by
  intro x y hxy
  have e := congrArg (fun g => toP v (locG v g)) hxy
  simp only [toP_locG_adRep] at e
  apply rep_eq_of_K
  rw [e, inv_mul_cancel]
  exact one_mem _

def adR (v : Place) (n k : ℕ) : Finset (GL (Fin n) FiniteAdeles) :=
  univ.map ⟨adRep (n := n) v (k := k), adRep_injective v k⟩

theorem isCosetReps_adR (v : Place) {k : ℕ} (hk : k ≤ n) :
    IsCosetReps v (pr v) k (adR v n k) := by
  refine ⟨fun r hr => ?_, fun h hh => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_map.mp hr
    obtain ⟨κ₁, h1, κ₂, h2, hx⟩ := rep_KtK x
    refine ⟨liftGL v (ofP v κ₁), liftGL_mem_Kv v h1, liftGL v (ofP v κ₂), liftGL_mem_Kv v h2,
      liftGL v (ofP v (pN (ind (tS n k)))), heckeT_mem v k, ?_⟩
    change liftGL v (ofP v (rep x)) = _
    rw [hx, map_mul, map_mul, map_mul, map_mul]
  · obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hh
    have h1' := ((mem_Kv_iff v κ₁).mp h1)
    have h2' := ((mem_Kv_iff v κ₂).mp h2)
    obtain ⟨x, hx, huniq⟩ := cosetReps_KtK (h := toP v (locG v (κ₁ * t * κ₂))) hk h1'.2 h2'.2
      (by rw [map_mul, map_mul, map_mul, map_mul, locT v ht])
    refine ⟨adRep v x, ⟨mem_map_of_mem _ (mem_univ x), ?_⟩, ?_⟩
    · rw [mem_Kv_iff, map_mul, map_mul, map_inv, map_inv, toP_locG_adRep]
      refine ⟨fun w hw => ?_, hx⟩
      rw [localComponent_mul', localComponent_mul', localComponent_mul', h1'.1 w hw, ht.1 w hw,
        h2'.1 w hw, adRep, ← map_inv, localComponent_liftGL_ne hw, one_mul, one_mul, one_mul]
    · rintro r ⟨hr, hrK⟩
      obtain ⟨y, -, rfl⟩ := mem_map.mp hr
      simp only [Function.Embedding.coeFn_mk] at hrK ⊢
      congr 1
      apply huniq
      have := ((mem_Kv_iff v _).mp hrK).2
      rwa [map_mul, map_mul, map_inv, map_inv, toP_locG_adRep] at this

end Selberg.Automorphic.RS
