module

public import SelbergOrthogonality.Automorphic.Cusp.LeviCuts
public import SelbergOrthogonality.Automorphic.Cusp.SliceGen
public import SelbergOrthogonality.Automorphic.Reduce.IwasawaFin

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Reduce
open Selberg.Automorphic.RS (pr)

namespace Selberg.Automorphic.Cusp

open Selberg

theorem lc_one {n : ℕ} (v : Place) : localComponent v (1 : GL (Fin n) FiniteAdeles) = 1 := by
  rw [localComponent_eq_loc, Units.val_one, loc_one]

theorem lc_inv {n : ℕ} {w : Place} {k : GL (Fin n) FiniteAdeles}
    (hk : localComponent w k = 1) : localComponent w k⁻¹ = 1 := by
  have h := localComponent_mul w k⁻¹ k
  rw [inv_mul_cancel, hk, Matrix.mul_one, lc_one] at h
  exact h.symm

theorem kf_split_finset {n : ℕ} (S : Finset Place) : ∀ k ∈ Kf n, ∃ k₁ ∈ Kf n, ∃ k₂ ∈ Kf n,
    (∀ w, w ∉ S → localComponent w k₁ = 1) ∧ (∀ v ∈ S, localComponent v k₂ = 1) ∧ k = k₁ * k₂ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    exact ⟨1, one_mem _, k, hk, fun w _ => lc_one w, fun v hv => absurd hv (notMem_empty v),
      by rw [one_mul]⟩
  | insert v S hvS ih =>
    intro k hk
    obtain ⟨k₁, hk₁, k₂, hk₂, h₁, h₂, rfl⟩ := ih k hk
    let U : Subgroup (GL (Fin n) FiniteAdeles) :=
      { carrier := {u | ∀ w ∈ S, localComponent w u = 1}
        mul_mem' := fun {x y} hx hy w hw => by
          rw [localComponent_mul, hx w hw, hy w hw, Matrix.one_mul]
        one_mem' := fun w _ => lc_one w
        inv_mem' := fun {x} hx w hw => lc_inv (hx w hw) }
    have hKU : localMaximalCompact v ⊆ (U : Set (GL (Fin n) FiniteAdeles)) :=
      fun κ hκ w hw => hκ.1 w (fun h => hvS (h ▸ hw))
    obtain ⟨κ, hκ, u', hu', hu'v, he⟩ := split_Kf hKU k₂ ⟨h₂, hk₂⟩
    refine ⟨k₁ * κ, mul_mem hk₁ (localMaximalCompact_le_Kf v hκ), u', hu'.2, ?_, ?_, ?_⟩
    · intro w hw
      rw [localComponent_mul, h₁ w (fun h => hw (mem_insert_of_mem h)),
        hκ.1 w (fun h => hw (h ▸ mem_insert_self v S)), Matrix.one_mul]
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hu'v
      · exact hu'.1 w hw
    · rw [he, mul_assoc]

theorem exists_small_places (P : ℕ) : ∃ S : Finset Place, ∀ v, v ∈ S ↔ pr v < P := by
  have hfin : {v : Place | pr v < P}.Finite := by
    refine Set.Finite.of_finite_image (f := fun v : Place => pr v)
      ((Set.finite_lt_nat P).subset ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hv
    · intro v _ w _ h
      exact (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).injective (Subtype.ext h)
  exact ⟨hfin.toFinset, fun v => by simp⟩

section dec

variable {R : Type*} [CommRing R]

def UpT {n : ℕ} (B : GL (Fin n) R) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < i → (B : Matrix (Fin n) (Fin n) R) i j = 0

def uBlk {m s : ℕ} (Y : Matrix (Fin m) (Fin s) R) : Idx (m + s) → R := fun e =>
  if h : (e.1 : ℕ) < m ∧ m ≤ (e.2 : ℕ) then
    Y ⟨e.1, h.1⟩ ⟨e.2 - m, by have := e.2.isLt; omega⟩ else 0

theorem unipMat_uBlk {m s : ℕ} (Y : Matrix (Fin m) (Fin s) R) :
    unipMat m (uBlk Y) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 Y 0 1) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      have : ¬ m ≤ (j : ℕ) := by omega
      simp [unipMat, nilp, InBlk, this, Matrix.one_apply]
    | right j =>
      have h1 : Fin.castAdd s i ≠ Fin.natAdd m j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [unipMat, nilp, InBlk, uBlk, h1]
  | right i =>
    have : ¬ (m + (i : ℕ) < m) := by omega
    induction j using Fin.addCases with
    | left j =>
      have h1 : Fin.natAdd m i ≠ Fin.castAdd s j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [unipMat, nilp, InBlk, this, h1]
    | right j => simp [unipMat, nilp, InBlk, this, Matrix.one_apply]

theorem blk_decomp {m s : ℕ} (B : GL (Fin (m + s)) R) (hB : UpT B) :
    ∃ (u : Idx (m + s) → R) (A : GL (Fin m) R) (D : GL (Fin s) R),
      UpT A ∧ UpT D ∧ B = unip m u * blkG A D := by
  set M := (B : Matrix (Fin (m + s)) (Fin (m + s)) R) with hMdef
  let A₀ : Matrix (Fin m) (Fin m) R := fun i j => M (Fin.castAdd s i) (Fin.castAdd s j)
  let X₀ : Matrix (Fin m) (Fin s) R := fun i j => M (Fin.castAdd s i) (Fin.natAdd m j)
  let D₀ : Matrix (Fin s) (Fin s) R := fun i j => M (Fin.natAdd m i) (Fin.natAdd m j)
  have hM : M = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₀ X₀ 0 D₀) := by
    ext i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
          Matrix.fromBlocks_apply₁₁]
        rfl
      | right j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₂]
        rfl
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hB _ _ (by simp; omega)
      | right j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₂₂]
        rfl
  have hdet : IsUnit (A₀.det * D₀.det) := by
    rw [← Matrix.det_fromBlocks_zero₂₁ A₀ X₀ D₀]
    have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp B.isUnit
    rw [hM, Matrix.det_reindex_self] at hu
    exact hu
  obtain ⟨hA, hD⟩ := IsUnit.mul_iff.mp hdet
  have hA' : IsUnit A₀ := (Matrix.isUnit_iff_isUnit_det A₀).mpr hA
  have hD' : IsUnit D₀ := (Matrix.isUnit_iff_isUnit_det D₀).mpr hD
  refine ⟨uBlk (X₀ * ((hD'.unit⁻¹ : GL (Fin s) R) : Matrix (Fin s) (Fin s) R)), hA'.unit, hD'.unit,
    ?_, ?_, ?_⟩
  · intro i j hij
    rw [IsUnit.unit_spec]
    exact hB _ _ (by simpa using hij)
  · intro i j hij
    rw [IsUnit.unit_spec]
    exact hB _ _ (by simp; omega)
  · apply Units.ext
    rw [Units.val_mul, unip_coe, unipMat_uBlk, coe_blkG, IsUnit.unit_spec, IsUnit.unit_spec, ← hMdef,
      hM]
    have hY : X₀ * ((hD'.unit⁻¹ : GL (Fin s) R) : Matrix (Fin s) (Fin s) R) * D₀ = X₀ := by
      calc X₀ * ((hD'.unit⁻¹ : GL (Fin s) R) : Matrix (Fin s) (Fin s) R) * D₀ =
          X₀ * ((hD'.unit⁻¹ : GL (Fin s) R) : Matrix (Fin s) (Fin s) R) *
            ((hD'.unit : GL (Fin s) R) : Matrix (Fin s) (Fin s) R) := by rw [IsUnit.unit_spec]
        _ = X₀ := by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [blkM, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hY]

theorem unip_top {m : ℕ} (u : Idx (m + 0) → R) : unip m u = 1 := by
  apply Units.ext
  show unipMat m u = 1
  have h : nilp m u = 0 := by
    ext i j
    simp only [nilp, Matrix.zero_apply, InBlk]
    rw [ite_eq_right_iff]
    intro h
    omega
  simp [unipMat, h]

end dec

def gensL (l : List ℕ) : Set (AdelicGL (sz l)) :=
  {U | ∃ c ∈ cutsL l, ∃ (x : Idx (sz l) → ℝ) (w : Idx (sz l) → FiniteAdeles),
    U = (unip c x, unip c w)}

def blkAdHom (m n : ℕ) : AdelicGL n →* AdelicGL (m + n) where
  toFun U := blkAd 1 U
  map_one' := Prod.ext blkG_one blkG_one
  map_mul' U V := by
    refine Prod.ext ?_ ?_
    · show blkG 1 (U.1 * V.1) = blkG 1 U.1 * blkG 1 V.1
      rw [← blkG_mul, one_mul]
    · show blkG 1 (U.2 * V.2) = blkG 1 U.2 * blkG 1 V.2
      rw [← blkG_mul, one_mul]

theorem blkAd_closure (m : ℕ) (L : List ℕ) {U : AdelicGL (sz L)}
    (hU : U ∈ Subgroup.closure (gensL L)) :
    blkAd 1 U ∈ Subgroup.closure (gensL (m :: L)) := by
  have h1 : blkAdHom m (sz L) U ∈ (Subgroup.closure (gensL L)).map (blkAdHom m (sz L)) :=
    Subgroup.mem_map_of_mem _ hU
  rw [MonoidHom.map_closure] at h1
  refine Subgroup.closure_mono ?_ h1
  rintro _ ⟨V, ⟨c, hc, x, w, rfl⟩, rfl⟩
  cases L with
  | nil => exact absurd hc (by simp [cutsL])
  | cons m' L' =>
    refine ⟨m + c, mem_insert_of_mem (mem_image_of_mem _ hc), extD (a := m) x, extD (a := m) w, ?_⟩
    refine Prod.ext ?_ ?_
    · exact blkG_unip_right c x
    · exact blkG_unip_right c w

theorem upper_decomp : ∀ (l : List ℕ) (B : AdelicGL (sz l)), UpT B.1 → UpT B.2 →
    ∃ y : LP l, ∃ U ∈ Subgroup.closure (gensL l), B = U * emb l y
  | [], B, _, _ => ⟨(), 1, one_mem _, Subsingleton.elim _ _⟩
  | m :: L, B, h1, h2 => by
    obtain ⟨u₁, A₁, D₁, hA₁, hD₁, e₁⟩ := blk_decomp (m := m) (s := sz L) B.1 h1
    obtain ⟨u₂, A₂, D₂, hA₂, hD₂, e₂⟩ := blk_decomp (m := m) (s := sz L) B.2 h2
    obtain ⟨y, U, hU, hy⟩ := upper_decomp L (D₁, D₂) hD₁ hD₂
    refine ⟨((A₁, A₂), y), (unip m u₁, unip m u₂) * blkAd 1 U, mul_mem ?_ (blkAd_closure m L hU), ?_⟩
    · cases L with
      | nil =>
        rw [unip_top u₁, unip_top u₂]
        exact one_mem _
      | cons m' L' =>
        exact Subgroup.subset_closure ⟨m, mem_insert_self _ _, u₁, u₂, rfl⟩
    · have e3 : blkAd 1 U * emb (m :: L) ((A₁, A₂), y) = blkAd (A₁, A₂) (D₁, D₂) := by
        show blkAd 1 U * blkAd (A₁, A₂) (emb L y) = blkAd (A₁, A₂) (D₁, D₂)
        rw [hy]
        refine Prod.ext ?_ ?_
        · show blkG 1 U.1 * blkG A₁ (emb L y).1 = blkG A₁ (U.1 * (emb L y).1)
          rw [← blkG_mul, one_mul]
        · show blkG 1 U.2 * blkG A₂ (emb L y).2 = blkG A₂ (U.2 * (emb L y).2)
          rw [← blkG_mul, one_mul]
      rw [mul_assoc, e3]
      exact Prod.ext e₁ e₂

theorem levL_inj {l : List ℕ} {P : ℕ} {ψ : Fn (sz l)}
    (hU : ∀ k ∈ Kf (sz l), (∀ v : Place, pr v < P → localComponent v k = 1) →
      rightFinite k ψ = ψ)
    (hN : ∀ c ∈ cutsL l, ∀ (x : Idx (sz l) → ℝ) (w : Idx (sz l) → FiniteAdeles)
      (g : AdelicGL (sz l)), ψ ((unip c x, unip c w) * g) = ψ g)
    (h0 : ∀ x ∈ XiSet (sz l) P, levL l ψ x = 0) : ψ = 0 := by
  funext g
  let H : Subgroup (AdelicGL (sz l)) :=
    { carrier := {U | ∀ g, ψ (U * g) = ψ g}
      mul_mem' := fun {U V} hU hV g => by rw [mul_assoc, hU, hV]
      one_mem' := fun g => by rw [one_mul]
      inv_mem' := fun {U} hU g => by rw [← hU (U⁻¹ * g), mul_inv_cancel_left] }
  have hcl : Subgroup.closure (gensL l) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨c, hc, x, w, rfl⟩ g
    exact hN c hc x w g
  obtain ⟨b₁, k₁, hb₁, hk₁, e₁⟩ := exists_iwasawa_real g.1
  obtain ⟨b₂, k₂, hb₂, hk₂, e₂⟩ := exists_iwasawa_fin g.2
  obtain ⟨S, hS⟩ := exists_small_places P
  obtain ⟨κs, hκs, κl, hκl, hs1, hl1, e3⟩ := kf_split_finset S k₂ hk₂
  obtain ⟨y, U, hUc, hBU⟩ := upper_decomp l (b₁, b₂) hb₁ hb₂
  have hUH : ∀ g, ψ (U * g) = ψ g := hcl hUc
  have hg : g = U * emb l y * (k₁, κs) * (1, κl) := by
    rw [← hBU]
    refine Prod.ext ?_ ?_
    · show g.1 = b₁ * k₁ * 1
      rw [mul_one, e₁]
    · show g.2 = b₂ * κs * κl
      rw [e₂, e3, mul_assoc]
  have hx : ((k₁, κs) : AdelicGL (sz l)) ∈ XiSet (sz l) P :=
    ⟨hk₁, hκs, fun v hv => hs1 v (fun hvS => by have := (hS v).mp hvS; omega)⟩
  have e4 : U * emb l y * (k₁, κs) * (1, κl) =
      ((U * emb l y * (k₁, κs)).1, (U * emb l y * (k₁, κs)).2 * κl) :=
    Prod.ext (mul_one _) rfl
  rw [hg, e4]
  have h5 := congrFun (hU κl hκl (fun v hv => hl1 v ((hS v).mpr hv))) (U * emb l y * (k₁, κs))
  rw [show rightFinite κl ψ (U * emb l y * (k₁, κs)) =
    ψ ((U * emb l y * (k₁, κs)).1, (U * emb l y * (k₁, κs)).2 * κl) from rfl] at h5
  rw [h5, mul_assoc, hUH]
  exact congrFun (h0 _ hx) y

end Selberg.Automorphic.Cusp
