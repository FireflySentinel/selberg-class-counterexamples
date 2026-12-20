module

public import Lib.LinearAlgebra.MatrixOnTuples
public import Lib.ValuedLattice.Basic

@[expose] public section

structure Premodule (R : Type) [CommRing R] where
  Obj : ∀ (ι : Type) [Fintype ι], Type 1
  hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Obj κ → Submodule R (Matrix κ ι R)
  mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj κ
  infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj ι
  val : ∀ {ι : Type} [Fintype ι], Obj ι → ℝ
  nonempty : ∀ ι [Fintype ι], Nonempty (Obj ι)
  one_mem : ∀ {ι} [Fintype ι] [DecidableEq ι] (A : Obj ι), 1 ∈ hom A A
  mul_mem : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {C : Obj μ} {s t},
    s ∈ hom B C → t ∈ hom A B → s * t ∈ hom A C
  mem_mapSup : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s t}, s ∈ hom (mapSup A t B) Y ↔ s * t ∈ hom A Y ∧ s ∈ hom B Y
  mem_infComap : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s t}, s ∈ hom X (infComap A t B) ↔ s ∈ hom X A ∧ t * s ∈ hom X B
  val_mono : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B → val A ≤ val B
  modular : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : Obj ι) (t) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B

structure ValuedModule (R : Type) [CommRing R] extends Premodule R where
  eq_of_val_le : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B →
    val B ≤ val A → A = B
  val_mono := fun le => not_lt.1 fun lt => lt.ne' (congrArg val (eq_of_val_le le lt.le))

noncomputable section

namespace Premodule

variable {R : Type} [CommRing R] {C : Premodule R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A A' : C.Obj ι} {B B' : C.Obj κ} {t : Matrix κ ι R}

theorem mem_mapSup_self [DecidableEq κ] (A : C.Obj ι) (t) (B : C.Obj κ) :
    t ∈ C.hom A (C.mapSup A t B) ∧ 1 ∈ C.hom B (C.mapSup A t B) := by
  simpa using C.mem_mapSup.1 (C.one_mem (C.mapSup A t B))

theorem mem_infComap_self [DecidableEq ι] (A : C.Obj ι) (t) (B : C.Obj κ) :
    1 ∈ C.hom (C.infComap A t B) A ∧ t ∈ C.hom (C.infComap A t B) B := by
  simpa using C.mem_infComap.1 (C.one_mem (C.infComap A t B))

open Matrix in

theorem exists_pi [DecidableEq ι] {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, C.Obj (μ j)) :
    ∃ S, ∀ j, (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ C.hom (A j) S ∧
      selectionMatrix R (e ∘ .mk j) ∈ C.hom S (A j) := by
  classical
  let i j := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
  let p j := selectionMatrix R (e ∘ .mk j)
  have blocks j k : p k * i j ∈ C.hom (A j) (A k) := by
    rw [selectionMatrix_mul, submatrix_submatrix]
    obtain rfl | ne := eq_or_ne k j
    · simpa [submatrix_one _ (e.injective.comp sigma_mk_injective)] using C.one_mem _
    · have zero : (1 : Matrix ι ι R).submatrix (e ∘ .mk k) (e ∘ .mk j) = 0 := by
        simp [← Matrix.ext_iff, ne]
      simp [zero]
  have large (s : Finset κ) : ∃ S, ∀ j ∈ s, i j ∈ C.hom (A j) S := by
    induction s using Finset.cons_induction with
    | empty => simpa using C.nonempty ι
    | cons j s _ ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨includes, add⟩ := mem_mapSup_self (A j) (i j) S
      exact ⟨_, (Finset.forall_mem_cons ..).2
        ⟨includes, fun k hk => by simpa using C.mul_mem add (hS k hk)⟩⟩
  have small (s : Finset κ) : ∃ S, (∀ j, i j ∈ C.hom (A j) S) ∧ ∀ j ∈ s, p j ∈ C.hom S (A j) := by
    induction s using Finset.cons_induction with
    | empty => simpa using large .univ
    | cons j s _ ih =>
      obtain ⟨S, includes, hS⟩ := ih
      obtain ⟨cut, projects⟩ := mem_infComap_self S (p j) (A j)
      exact ⟨_, fun k => C.mem_infComap.2 ⟨includes k, blocks k j⟩, (Finset.forall_mem_cons ..).2
        ⟨projects, fun k hk => by simpa using C.mul_mem (hS k hk) cut⟩⟩
  simpa only [Finset.mem_univ, forall_const, forall_and] using small .univ

instance (b : Bool) : Fintype (bif b then κ else ι) := b.rec ‹Fintype ι› ‹Fintype κ›

open Classical

@[reducible] def preorder : Preorder (C.Obj ι) where
  le A A' := 1 ∈ C.hom A A'
  le_refl := C.one_mem
  le_trans _ _ _ h h' := by simpa using C.mul_mem h' h

attribute [local instance] preorder

theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : C.mapSup A t B ≤ C.mapSup A' t B' :=
  C.mem_mapSup.2
    ⟨by simpa using C.mul_mem (mem_mapSup_self ..).1 hA, hB.trans (mem_mapSup_self ..).2⟩

theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') : C.infComap A t B ≤ C.infComap A' t B' :=
  C.mem_infComap.2 ⟨le_trans (mem_infComap_self ..).1 hA,
    by simpa using C.mul_mem hB (mem_infComap_self ..).2⟩

theorem val_mapSup_le {D : C.Obj ι} (h : A ≤ D) (h' : A' ≤ D) : C.val (C.mapSup A 1 A') ≤ C.val D :=
  C.val_mono (C.mem_mapSup.2 ⟨by simpa, h'⟩)

@[reducible] def pseudoMetricSpace : PseudoMetricSpace (C.Obj ι) where
  dist A A' := 2 * C.val (C.mapSup A 1 A') - C.val A - C.val A'
  dist_self A := by
    linarith [val_mapSup_le (le_refl A) le_rfl, C.val_mono (mem_mapSup_self A 1 A).1]
  dist_comm A A' := by
    have le (A A' : C.Obj ι) : C.val (C.mapSup A' 1 A) ≤ C.val (C.mapSup A 1 A') :=
      val_mapSup_le (mem_mapSup_self ..).2 (mem_mapSup_self ..).1
    linarith [le A A', le A' A]
  dist_triangle A B D := by
    obtain ⟨hA, hB⟩ := mem_mapSup_self A 1 B
    obtain ⟨hB', hD⟩ := mem_mapSup_self B 1 D
    have meet : B ≤ C.infComap (C.mapSup A 1 B) 1 (C.mapSup B 1 D) :=
      C.mem_infComap.2 ⟨hB, by simpa⟩
    have sum : C.mapSup A 1 D ≤ C.mapSup (C.mapSup A 1 B) 1 (C.mapSup B 1 D) := mapSup_mono hA hD
    linarith [C.val_mono meet, C.val_mono sum, C.modular (C.mapSup A 1 B) 1 (C.mapSup B 1 D)]

attribute [local instance] pseudoMetricSpace

theorem dist_def (A A' : C.Obj ι) : dist A A' =
    2 * C.val (C.mapSup A 1 A') - C.val A - C.val A' := rfl

theorem dist_mapSup_add_dist_infComap_le : dist (C.mapSup A t B) (C.mapSup A' t B') +
    dist (C.infComap A t B) (C.infComap A' t B') ≤ dist A A' + dist B B' := by
  obtain ⟨hA, hA'⟩ := mem_mapSup_self A 1 A'
  obtain ⟨hB, hB'⟩ := mem_mapSup_self B 1 B'
  have image := val_mapSup_le (mapSup_mono (t := t) hA hB) (mapSup_mono hA' hB')
  have preimage := val_mapSup_le (infComap_mono (t := t) hA hB) (infComap_mono hA' hB')
  simp only [dist_def]
  linarith [C.modular A t B, C.modular A' t B', C.modular (C.mapSup A 1 A') t (C.mapSup B 1 B')]

theorem uniformContinuous_mapSup : UniformContinuous₂ (C.mapSup · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_left dist_mapSup_add_dist_infComap_le dist_nonneg

theorem uniformContinuous_infComap : UniformContinuous₂ (C.infComap · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_right dist_mapSup_add_dist_infComap_le dist_nonneg

theorem uniformContinuous_val : UniformContinuous (C.val (ι := ι)) :=
  (LipschitzWith.of_le_add fun A A' => by
    linarith [C.val_mono (mem_mapSup_self A 1 A').1, dist_def A A']).uniformContinuous

end Premodule
