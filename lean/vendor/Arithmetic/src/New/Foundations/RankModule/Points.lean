module

public import New.Foundations.RankModule.Premodule

@[expose] public section

open Matrix Filter

noncomputable section

def Filter.generic (α : Type*) [Preorder α] : Filter α where
  sets := {S | ∀ a, ∃ b ≥ a, Set.Ici b ⊆ S}
  univ_sets a := ⟨a, by simp⟩
  sets_of_superset hS le a := (hS a).imp fun _ => .imp_right (·.trans le)
  inter_sets hS hT a := by
    obtain ⟨b, _, _⟩ := hS a
    obtain ⟨c, _, _⟩ := hT b
    exact ⟨c, by grind⟩

instance {α : Type*} [Preorder α] [Nonempty α] : (generic α).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ h => (h (Classical.arbitrary α)).imp fun _ h => h.2 le_rfl

namespace ValuedModule

open Premodule

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {A : M.Obj ι} {B : M.Obj κ} {X : M.Obj μ} {t : Matrix κ ι R}

variable (X) in

structure Cover where
  {ν : Type}
  [fintype : Fintype ν]
  obj : M.Obj ν
  map : Matrix μ ν R
  onto : ∀ {ι} [Fintype ι] {u : Matrix ι μ R} {D}, u * map ∈ M.hom obj D ↔ u ∈ M.hom X D

attribute [instance] Cover.fintype

variable (X A) in

theorem exists_cover_directSum [DecidableEq ι] :
    ∃ S : Cover X, ∃ a ∈ M.hom S.obj A, ∃ j ∈ M.hom A S.obj, a * j = 1 ∧ S.map * j = 0 := by
  classical
  obtain ⟨S, hS⟩ := M.exists_pi (Equiv.sumEquivSigmaBool μ ι).symm (Bool.rec X A)
  obtain ⟨hi, hp⟩ : submatrix 1 id Sum.inl ∈ M.hom X S ∧ selectionMatrix R .inl ∈ M.hom S X :=
    hS false
  obtain ⟨hj, ha⟩ : submatrix 1 id Sum.inr ∈ M.hom A S ∧ selectionMatrix R .inr ∈ M.hom S A :=
    hS true
  refine ⟨⟨S, _, fun hu => ?_, (M.mul_mem · hp)⟩, _, ha, _, hj, ?_⟩
  · simpa [Matrix.mul_assoc, selectionMatrix_mul, submatrix_one _ Sum.inl_injective] using
      M.mul_mem hu hi
  · simp [selectionMatrix_mul, ← Matrix.ext_iff, Matrix.one_apply]

theorem exists_cover_sub_mem {s : Matrix κ μ R} (hs : s ∈ M.hom X (M.mapSup A t B)) :
    ∃ Y : Cover X, ∃ a ∈ M.hom Y.obj A, s * Y.map - t * a ∈ M.hom Y.obj B := by
  classical
  obtain ⟨⟨S, p, onto⟩, a, ha, j, hj, aj, pj⟩ := exists_cover_directSum A X
  let d := s * p - t * a
  let Y := M.infComap S d B
  obtain ⟨le, maps⟩ : 1 ∈ M.hom Y S ∧ d ∈ M.hom Y B := mem_infComap_self ..
  have image : 1 ∈ M.hom (M.mapSup S d B) (M.mapSup A t B) := by
    simpa [M.mem_mapSup, mem_mapSup_self] using
      sub_mem (onto.2 hs) (M.mul_mem (mem_mapSup_self ..).1 ha)
  have kernel : 1 ∈ M.hom (M.infComap A j Y) (M.infComap A t B) := by
    simpa [M.mem_infComap, mem_infComap_self, d, Matrix.sub_mul, Matrix.mul_assoc, aj, pj] using
      M.mul_mem maps (mem_infComap_self A j Y).2
  have all : M.mapSup A j Y = S := M.eq_of_val_le (by simp [M.mem_mapSup, hj, le]) <| by
    linarith [M.modular A j Y, M.modular S d B, M.modular A t B, M.val_mono image,
      M.val_mono kernel]
  refine ⟨⟨Y, p, ?_⟩, a, by simpa using M.mul_mem ha le, maps⟩
  intros
  rw [← onto, ← all, M.mem_mapSup, Matrix.mul_assoc, pj]
  simp

inductive ChainTo : ∀ {ν : Type} [Fintype ν], M.Obj ν → Type 1
  | nil {ν : Type} [Fintype ν] (Y : M.Obj ν) : ChainTo Y
  | cons {ν : Type} [Fintype ν] {Y : M.Obj ν} : ChainTo Y → (c : Cover Y) → ChainTo c.obj

variable (M) in

structure Chain where
  {ν : Type}
  [fintype : Fintype ν]
  {obj : M.Obj ν}
  links : ChainTo obj

attribute [instance] Chain.fintype

abbrev Chain.extend (σ : M.Chain) (c : Cover σ.obj) : M.Chain := ⟨σ.links.cons c⟩

instance : Preorder M.Chain where
  le := Relation.ReflTransGen fun σ τ => ∃ c, σ.extend c = τ
  le_refl _ := .refl
  le_trans _ _ _ := .trans

instance : Nonempty M.Chain := ⟨⟨.nil (M.nonempty Unit).some⟩⟩

local notation "generic" => generic (Chain M)

theorem eventually_of_extend {P : M.Chain → Prop}
    (h : ∀ᶠ σ in generic, (P σ → ∀ c, P (σ.extend c)) ∧ ∃ c, P (σ.extend c)) :
    ∀ᶠ σ in generic, P σ := by
  show ∀ σ, ∃ τ ≥ σ, ∀ υ ≥ τ, P υ
  intro σ
  obtain ⟨τ, above, beyond⟩ := h σ
  obtain ⟨c, holds⟩ := (beyond Set.self_mem_Ici).2
  refine ⟨τ.extend c, above.tail ⟨c, rfl⟩, fun υ later => ?_⟩
  induction later with
  | refl => exact holds
  | tail earlier extend ih =>
    obtain ⟨c', rfl⟩ := extend
    exact (beyond (earlier.head ⟨c, rfl⟩)).1 ih c'

attribute [irreducible] Filter.generic

variable (M) in

def CompatibleRows : Submodule R (∀ σ : M.Chain, σ.ν → R) where
  carrier := {w | ∀ᶠ σ in generic, ∀ c, w (σ.extend c) = w σ ᵥ* c.map}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_vecMul]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, smul_vecMul]

def Chain.eval (σ : M.Chain) : (ι → M.CompatibleRows) →ₗ[R] Matrix ι σ.ν R :=
  (ofLinearEquiv R).toLinearMap ∘ₗ (LinearMap.proj σ ∘ₗ M.CompatibleRows.subtype).compLeft ι

omit [Fintype κ] in

theorem Chain.eval_onTuples (σ : M.Chain) (t : Matrix κ ι R) (x) :
    σ.eval (t.onTuples x) = t * σ.eval x := by
  ext
  simp [eval, onTuples_apply, Matrix.mul_apply]

omit [Fintype ι] in

theorem exists_eventually_eval {Q : ∀ σ : M.Chain, Matrix ι σ.ν R → Prop}
    (h : ∀ᶠ σ in generic,
      (∀ a c, Q σ a → Q (σ.extend c) (a * c.map)) ∧ ∃ c a, Q (σ.extend c) a) :
    ∃ x, ∀ᶠ σ in generic, Q σ (σ.eval x) := by
  classical
  obtain ⟨a, a_extend⟩ : ∃ a : ∀ σ : M.Chain, Matrix ι σ.ν R, ∀ (σ : M.Chain) c, a (σ.extend c) =
      if Q σ (a σ) then a σ * c.map else Classical.epsilon (Q (σ.extend c)) :=
    ⟨fun σ => σ.links.rec (motive := fun {ν} _ _ _ => Matrix ι ν R) 0 fun σ c a =>
      if Q ⟨σ⟩ a then a * c.map else Classical.epsilon (Q ⟨σ.cons c⟩), fun _ _ => rfl⟩
  have solved : ∀ᶠ σ in generic, Q σ (a σ) := by
    refine eventually_of_extend (h.mono fun σ ⟨persists, c, solvable⟩ => ⟨?kept, c, ?found⟩)
    case kept => simp +contextual [a_extend, persists]
    case found =>
      rw [a_extend]
      exact iteInduction (persists _ c) fun _ => Classical.epsilon_spec solvable
  have compatible (i) : (a · i) ∈ M.CompatibleRows :=
    solved.mono fun σ h c => by simp [a_extend, h, mul_apply_eq_vecMul]
  exact ⟨fun i => ⟨_, compatible i⟩, solved⟩

variable (A) in

def tuplesInto : Submodule R (ι → M.CompatibleRows) where
  carrier := {x | ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_mem]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, Submodule.smul_mem]

theorem mem_hom_iff_mapsTo : t ∈ M.hom A B ↔ ∀ x ∈ tuplesInto A, t.onTuples x ∈ tuplesInto B := by
  refine ⟨fun ht x hx => hx.mono fun σ mem => ?_, fun maps => by_contra fun fails => ?_⟩
  · simpa only [Chain.eval_onTuples] using M.mul_mem ht mem
  classical
  let Witness (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ t * a ∉ M.hom σ.obj B
  obtain ⟨x, witness⟩ : ∃ x, ∀ᶠ σ in generic, Witness σ (σ.eval x) := by
    refine exists_eventually_eval (.of_forall fun σ => ⟨?persists, ?solvable⟩)
    case persists => simp [Witness, ← Matrix.mul_assoc, Cover.onto]
    obtain ⟨S, a, ha, j, hj, aj, -⟩ := exists_cover_directSum A σ.obj
    exact ⟨S, a, ha, fun mem => fails (by simpa [Matrix.mul_assoc, aj] using M.mul_mem mem hj)⟩
  obtain ⟨σ, ⟨-, notMem⟩, mem⟩ := (witness.and (maps x (witness.mono fun _ => And.left))).exists
  exact notMem (by rwa [← σ.eval_onTuples])

variable (M) in

def Carrier := M.CompatibleRows ⧸ ⨅ U : M.Obj Unit, (tuplesInto U).comap (.pi fun _ => .id)
deriving AddCommGroup, Module R

def toCarrier : M.CompatibleRows →ₗ[R] M.Carrier := Submodule.mkQ _

omit [Fintype ι] in
theorem surjective_toCarrier :
    Function.Surjective fun x : ι → M.CompatibleRows => toCarrier ∘ x :=
  (Submodule.mkQ_surjective _).comp_left

theorem toCarrier_eq_zero_iff {w} :
    toCarrier w = 0 ↔ ∀ U : M.Obj Unit, (fun _ => w) ∈ tuplesInto U :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_iInf _)

@[irreducible] def points (A : M.Obj ι) : Submodule R (ι → M.Carrier) :=
  (tuplesInto A).map (toCarrier.compLeft ι)

theorem comap_points : (points A).comap (toCarrier.compLeft ι) = tuplesInto A := by
  classical
  rw [points]
  refine Submodule.comap_map_eq_self fun z zero => ?_
  let e (i) := (1 : Matrix ι ι R).submatrix id fun _ : Unit => i
  let U (i) := M.infComap (M.nonempty Unit).some (e i) A
  have term (i) : (e i).onTuples (fun _ => z i) ∈ tuplesInto A :=
    mem_hom_iff_mapsTo.1 (mem_infComap_self ..).2 _
      (toCarrier_eq_zero_iff.1 (congrFun zero i) (U i))
  rw [← onTuples_one (R := R) z, onTuples_eq_sum_onTuples_submatrix (.sigmaPUnit ι)]
  exact sum_mem fun i _ => term i

variable (M) in

@[implicit_reducible] def Sub (ι : Type) [Fintype ι] : Type 1 := M.Obj ι

theorem points_injective : Function.Injective (α := M.Sub ι) points := fun A B eq => by
  classical
  have le {A B : M.Sub ι} (eq : points A = points B) : 1 ∈ M.hom A B :=
    mem_hom_iff_mapsTo.2 (by simp [← comap_points, eq])
  exact M.eq_of_val_le (le eq) (M.val_mono (le eq.symm))

instance : SetLike (M.Sub ι) (ι → M.Carrier) where
  coe A := points A
  coe_injective := SetLike.coe_injective.comp points_injective

instance : AddSubgroupClass (M.Sub ι) (ι → M.Carrier) where
  add_mem {A} := (points A).add_mem
  zero_mem A := (points A).zero_mem
  neg_mem {A} := (points A).neg_mem

namespace Sub

abbrev mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub κ := M.mapSup A t B

abbrev infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := M.infComap A t B

abbrev hom (A : M.Sub ι) (B : M.Sub κ) : Submodule R (Matrix κ ι R) := M.hom A B

variable {A : M.Sub ι} {B : M.Sub κ}

theorem toCarrier_comp_mem {x} :
    toCarrier ∘ x ∈ A ↔ ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A :=
  SetLike.ext_iff.1 comap_points x

theorem mem_hom : t ∈ A.hom B ↔ ∀ x ∈ A, t.onTuples x ∈ B := by
  simpa only [surjective_toCarrier.forall, onTuples_comp, toCarrier_comp_mem]
    using! mem_hom_iff_mapsTo

@[simp] theorem mem_infComap {x} : x ∈ A.infComap t B ↔ x ∈ A ∧ t.onTuples x ∈ B := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  simp only [onTuples_comp, toCarrier_comp_mem, Chain.eval_onTuples, M.mem_infComap, eventually_and]

theorem mem_mapSup {y} : y ∈ A.mapSup t B ↔ ∃ x ∈ A, ∃ z ∈ B, t.onTuples x + z = y := by
  classical
  refine ⟨fun hy => ?_, ?sums⟩
  case sums =>
    rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨left, right⟩ := mem_mapSup_self A t B
    exact add_mem (mem_hom.1 left x hx) (by simpa using mem_hom.1 right z hz)
  obtain ⟨y, rfl⟩ := surjective_toCarrier y
  let Splits (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ σ.eval y - t * a ∈ M.hom σ.obj B
  obtain ⟨x, splits⟩ : ∃ x, ∀ᶠ σ in generic, Splits σ (σ.eval x) := by
    apply exists_eventually_eval
    filter_upwards [eventually_all.2 fun k => (y k).2, toCarrier_comp_mem.1 hy] with σ rows mem
    have compatible (c) : (σ.extend c).eval y = σ.eval y * c.map := funext (rows · c)
    have persists (a c) : Splits σ a → Splits (σ.extend c) (a * c.map) := by
      simp [Splits, compatible, ← Matrix.mul_assoc, ← Matrix.sub_mul, Cover.onto]
    have solvable : ∃ c a, Splits (σ.extend c) a := by
      simpa only [Splits, compatible] using exists_cover_sub_mem mem
    exact ⟨persists, solvable⟩
  obtain ⟨hx, hz⟩ : toCarrier ∘ x ∈ A ∧ toCarrier ∘ (y - t.onTuples x) ∈ B := by
    simpa only [toCarrier_comp_mem, map_sub, Chain.eval_onTuples, ← eventually_and] using splits
  exact ⟨_, hx, _, hz, by simp [onTuples_comp]⟩

end Sub

end ValuedModule
