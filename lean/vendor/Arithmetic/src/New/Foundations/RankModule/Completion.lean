module

public import New.Foundations.RankModule.Continuity

@[expose] public section

open ValuedModule MetricLattice UniformSpace

variable {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

local notation "closed" => isClosed_eq (by fun_prop) (by fun_prop)

namespace Premodule

variable {C : Premodule R} {A : C.Obj ι} {B : C.Obj κ} {t : Matrix κ ι R}

open Classical

attribute [local instance] preorder pseudoMetricSpace

open Completion

variable {X X' : Completion (C.Obj ι)} {Y : Completion (C.Obj κ)} {Z : Completion (C.Obj μ)}

local notation "sup" X:max t:max Y:max => Completion.map₂ (mapSup C · t ·) X Y
local notation "inf" X:max t:max Y:max => Completion.map₂ (infComap C · t ·) X Y
local notation "v" => Completion.extension (val C)

attribute [local fun_prop] continuous_map₂ continuous_extension
attribute [local simp] map₂_coe_coe extension_coe uniformContinuous_mapSup
  uniformContinuous_infComap uniformContinuous_val

theorem coe_eq_of_forall_ge_iff {A' : C.Obj ι}
    (h : ∀ D : C.Obj ι, 1 ∈ C.hom A D ↔ 1 ∈ C.hom A' D) : (A : Completion (C.Obj ι)) = A' := by
  rw [← dist_le_zero, Completion.dist_eq, dist_def]
  linarith [val_mapSup_le ((h A').2 (le_refl A')) le_rfl,
    val_mapSup_le le_rfl ((h A).1 (le_refl A))]

@[local simp] theorem coe_mapSup (ht : t ∈ C.hom A B) :
    (C.mapSup A t B : Completion (C.Obj κ)) = B :=
  coe_eq_of_forall_ge_iff fun _ => C.mem_mapSup.trans (and_iff_right_of_imp (C.mul_mem · ht))

theorem completion_dist : dist X X' = 2 * v (sup X 1 X') - v X - v X' :=
  induction_on₂ X X' closed (by simp [dist_def])

theorem mapSup_assoc (s : Matrix μ κ R) : sup (sup X t Y) s Z = sup X (s * t) (sup Y s Z) := by
  refine induction_on₃ X Y Z closed fun A B D => ?_
  simp only [map₂_coe_coe, uniformContinuous_mapSup]
  exact coe_eq_of_forall_ge_iff (by simp [C.mem_mapSup, and_assoc])

variable (X Y) in

def completionHom : Submodule R (Matrix κ ι R) := by
  refine .ofLinearComb {t | sup X t Y = Y} ⟨0, induction_on₂ X Y closed (by simp)⟩
    fun s hs t ht a b => ?_
  have absorbs : sup X (a • s + b • t) (sup X s (sup X t Y)) = sup X s (sup X t Y) := by
    refine induction_on₂ X Y closed fun A B => ?_
    simp only [map₂_coe_coe, uniformContinuous_mapSup]
    exact coe_eq_of_forall_ge_iff (by simp +contextual [C.mem_mapSup, add_mem, Submodule.smul_mem])
  rwa [ht.out, hs.out] at absorbs

@[local simp] theorem mem_completionHom : t ∈ completionHom X Y ↔ sup X t Y = Y := .rfl

theorem mul_mem_completionHom {s : Matrix μ κ R} (hs : s ∈ completionHom Y Z)
    (ht : t ∈ completionHom X Y) : s * t ∈ completionHom X Z :=
  calc sup X (s * t) Z = sup (sup X t Y) s Z := by rw [mapSup_assoc, hs.out]
    _ = Z := by rw [ht.out, hs.out]

theorem mem_completionHom_mapSup {s : Matrix μ κ R} :
    s ∈ completionHom (sup X t Y) Z ↔ s * t ∈ completionHom X Z ∧ s ∈ completionHom Y Z := by
  refine ⟨fun hs => ?_, fun ⟨from_X, from_Y⟩ => ?_⟩
  ·
    have into : sup X t (sup X t Y) = sup X t Y ∧ sup Y 1 (sup X t Y) = sup X t Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_mapSup_self])
    simpa using into.imp (mul_mem_completionHom hs) (mul_mem_completionHom hs)
  ·
    rw [mem_completionHom, mapSup_assoc, from_Y.out, from_X.out]

theorem mem_completionHom_infComap {s : Matrix ι μ R} :
    s ∈ completionHom Z (inf X t Y) ↔ s ∈ completionHom Z X ∧ t * s ∈ completionHom Z Y := by
  refine ⟨fun hs => ?_, fun ⟨to_X, to_Y⟩ => ?_⟩
  ·
    have out : sup (inf X t Y) 1 X = X ∧ sup (inf X t Y) t Y = Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_infComap_self])
    simpa using out.imp (mul_mem_completionHom · hs) (mul_mem_completionHom · hs)
  ·
    have maps : s ∈ completionHom Z (inf (sup Z s X) t (sup Z (t * s) Y)) :=
      induction_on₃ X Y Z closed (by simp [C.mem_infComap, mem_mapSup_self])
    rwa [to_X.out, to_Y.out] at maps

variable (C) in

noncomputable def completion : ValuedModule R where
  Obj ι _ := Completion (C.Obj ι)
  hom := completionHom
  mapSup X t Y := sup X t Y
  infComap X t Y := inf X t Y
  val := v
  nonempty ι _ := (C.nonempty ι).map (↑)
  one_mem X := induction_on X closed (by simp [C.one_mem])
  mul_mem := mul_mem_completionHom
  mem_mapSup := mem_completionHom_mapSup
  mem_infComap := mem_completionHom_infComap
  modular X t Y := induction_on₂ X Y closed (by simp [C.modular])
  eq_of_val_le {_ _ _ X X'} le ge := dist_le_zero.1 <| by
    rw [completion_dist, show sup X _ X' = X' by convert mem_completionHom.1 le]
    linarith

variable (ι) in

noncomputable def completionEquiv : Completion (C.Obj ι) ≃ᵢ C.completion.Sub ι :=
  ⟨.refl _, .of_dist_eq fun _ _ => completion_dist.symm⟩

instance : CompleteSpace (C.completion.Sub ι) := (completionEquiv ι).symm.completeSpace

variable (C) in

noncomputable def toSub (A : C.Obj ι) : C.completion.Sub ι := completionEquiv ι A

variable (C ι) in

theorem denseRange_toSub : DenseRange (C.toSub (ι := ι)) :=
  (completionEquiv ι).surjective.denseRange.comp denseRange_coe (completionEquiv ι).continuous

theorem mem_toSub_hom (ht : t ∈ C.hom A B) : t ∈ (C.toSub A).hom (C.toSub B) :=
  show sup ↑A t ↑B = B by simp [ht]

variable (A t B)

theorem toSub_mapSup : C.toSub (C.mapSup A t B) = (C.toSub A).mapSup t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_mapSup).symm

theorem toSub_infComap : C.toSub (C.infComap A t B) = (C.toSub A).infComap t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_infComap).symm

theorem val_toSub : MetricLattice.val (C.toSub A) = C.val A := extension_coe uniformContinuous_val A

attribute [irreducible] completion

end Premodule

theorem ValuedModule.exists_extension_of_denseRange {O K T : Type} [CommRing O] [CommRing K]
    [Algebra O K] (σ : O →+* R) {M : ValuedModule K} {N : ValuedModule R}
    [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)]
    {φ : ∀ {ι} [Fintype ι], PPFormula O T ι → M.Sub ι}
    {ψ : ∀ {ι} [Fintype ι], PPFormula O T ι → N.Sub ι}
    (dense : ∀ ι [Fintype ι], DenseRange (φ (ι := ι)))
    (φ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      φ (w.infComap t w') = (φ w).infComap (t.mapAlgebraMap K) (φ w'))
    (ψ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      ψ (w.infComap t w') = (ψ w).infComap (t.map σ) (ψ w'))
    (val_sub : ∀ {ι} [Fintype ι] (w w' : PPFormula O T ι),
      val (ψ w) - val (ψ w') = val (φ w) - val (φ w')) :
    ∃ r : M.Reduction σ N, (∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
      r.app (A.infComap (t.mapAlgebraMap K) B) = (r.app A).infComap (t.map σ) (r.app B)) ∧
      ∀ {ι} [Fintype ι] (w : PPFormula O T ι), r.app (φ w) = ψ w := by
  classical
  have dist_le (ι : Type) [Fintype ι] (w w' : PPFormula O T ι) :
      dist (ψ w) (ψ w') ≤ dist (φ w) (φ w') := by
    let meet := w.infComap 1 w'
    obtain ⟨hφ, hψ⟩ : φ meet = φ w ⊓ φ w' ∧ ψ meet = ψ w ⊓ ψ w' := by
      simp [meet, φ_infComap, ψ_infComap]
    simp only [dist_eq_val_add_sub, ← hφ, ← hψ]
    linarith [val_sub w meet, val_sub w' meet]
  choose f continuous agree using fun ι [Fintype ι] =>
    (dense ι).exists_continuous_extension (dist_le ι)
  have val_f {ι : Type} [Fintype ι] (X Y) : val (f ι X) - val (f ι Y) = val X - val Y :=
    (dense ι).induction_on₂ closed (by simp [agree, val_sub]) X Y
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] (X) (t : Matrix κ ι O) (Y) :
      f ι (X.infComap (t.mapAlgebraMap K) Y) = (f ι X).infComap (t.map σ) (f κ Y) := by
    refine (dense ι).induction_on X closed fun w => ?_
    refine (dense κ).induction_on Y closed fun w' => ?_
    simp only [← φ_infComap, ← ψ_infComap, agree]
  exact ⟨⟨f _, .of_le_infComap fun X t Y => (exact X t Y).le, val_f⟩, exact, agree _⟩
