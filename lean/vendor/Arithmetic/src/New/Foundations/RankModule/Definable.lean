module

public import New.Foundations.RankModule.Hom

@[expose] public section

namespace ValuedModule

variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Matrix in

structure PPFormula (R : Type) [CommRing R] (T : Type*) (ι : Type) where
  {Var : Type}
  {Eqn : Type}
  [fintypeVar : Fintype Var]
  [fintypeEqn : Fintype Eqn]
  label : Var → T
  eqn : Matrix Eqn Var R
  out : Matrix ι Var R
  onto : (eqn.fromRows out).mulVec.Surjective

attribute [instance] PPFormula.fintypeVar PPFormula.fintypeEqn

namespace PPFormula

open Matrix

variable {T : Type*} (w : PPFormula R T ι) (t : Matrix κ ι R) (w' : PPFormula R T κ)

abbrev box [DecidableEq ι] (a : ι → T) : PPFormula R T ι where
  Eqn := Empty
  label := a
  eqn := 0
  out := 1
  onto y := ⟨y ∘ .inr, by simp [funext_iff]⟩

omit [Fintype ι] in

abbrev relabel {T'} (f : T → T') : PPFormula R T' ι := { w with label := f ∘ w.label }

abbrev rows : Matrix (w.Eqn ⊕ ι) w.Var R := w.eqn.fromRows w.out

omit [Fintype ι] in
variable {w} in

theorem surjective_eqn : w.eqn.mulVec.Surjective :=
  Sum.inl_injective.surjective_comp_right.comp w.onto

abbrev infComap : PPFormula R T ι where
  label := Sum.elim w.label w'.label
  eqn := (fromBlocks w.eqn 0 0 w'.eqn).fromRows (fromCols (t * w.out) w'.out)
  out := fromCols w.out 0
  onto := by
    simp only [Function.Surjective, Sum.forall_fun_iff_forall_elim]
    intro e e' z y
    obtain ⟨x, eq⟩ := w.onto (Sum.elim e y)
    obtain ⟨x', eq'⟩ := w'.onto (Sum.elim e' (z - (t * w.out) *ᵥ x))
    exact ⟨Sum.elim x x', by simp_all [Sum.elim_eq_iff, fromBlocks_mulVec]⟩

abbrev mapSup : PPFormula R T κ where
  label := Sum.elim w.label w'.label
  eqn := fromBlocks w.eqn 0 0 w'.eqn
  out := fromCols (t * w.out) w'.out
  onto := (w.infComap t w').surjective_eqn

variable {S : Type} [CommRing S] (σ : R →+* S) {N : RankModule S} (U : T → N.Sub Unit)

noncomputable def eval : N.Sub ι :=
  ((Sub.box fun j => U (w.label j)).infKer (w.eqn.map σ)).map (w.out.map σ)

theorem eval_box [DecidableEq ι] (a : ι → T) : (box a).eval σ U = Sub.box fun i => U (a i) := by
  simp [eval, Sub.infKer]

theorem eval_mapSup : (w.mapSup t w').eval σ U = (w.eval σ U).mapSup (t.map σ) (w'.eval σ U) := by
  unfold eval
  rw [← Sub.map_directSum_mul_fromCols, ← Sub.infKer_directSum_fromBlocks]
  simp [Sub.box_sum, Function.comp_def, fromBlocks_map, fromCols_map, Matrix.map_mul]

theorem eval_infComap :
    (w.infComap t w').eval σ U = (w.eval σ U).infComap (t.map σ) (w'.eval σ U) := by
  unfold eval
  rw [← Sub.map_infKer_directSum, ← Sub.infKer_directSum_fromBlocks, ← Sub.infKer_fromRows]
  simp [Sub.box_sum, Function.comp_def, fromRows_map, fromBlocks_map, fromCols_map, Matrix.map_mul]

end PPFormula

inductive IsDefinableFrom (𝒰 : Set (M.Sub Unit)) : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  | of_mem {U} : U ∈ 𝒰 → IsDefinableFrom 𝒰 U
  | bot {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊥ : M.Sub ι)
  | top {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊤ : M.Sub ι)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.mapSup t B)
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.infComap t B)

namespace IsDefinableFrom

variable {𝒰 : Set (M.Sub Unit)} {A B : M.Sub ι}

theorem map (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.map t) :=
  hA.mapSup t bot

theorem infKer (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.infKer t) :=
  hA.infComap t bot

theorem comap (hA : IsDefinableFrom 𝒰 A) (t : Matrix ι κ R) : IsDefinableFrom 𝒰 (A.comap t) :=
  top.infComap t hA

theorem inf (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊓ B) :=
  hA.infComap _ hB

theorem iInf {J : Type*} [Finite J] {A : J → M.Sub ι} (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) :
    IsDefinableFrom 𝒰 (⨅ j, A j) :=
  InfClosed.iInf_mem (s := {B | IsDefinableFrom 𝒰 B}) (fun _ hB _ => inf hB) top hA

theorem pi {μ : κ → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι} {A : ∀ j, M.Sub (μ j)}
    (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) : IsDefinableFrom 𝒰 (Sub.pi e A) := by
  convert iInf fun j => (hA j).comap (.selectionMatrix R (e ∘ .mk j))
  simp [Sub.ext_iff, RankModule.mem_iInf]

theorem directSum {B : M.Sub κ} (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) :
    IsDefinableFrom 𝒰 (A.directSum B) := pi (Bool.rec hA hB)

theorem box {U : ι → M.Sub Unit} (hU : ∀ i, IsDefinableFrom 𝒰 (U i)) :
    IsDefinableFrom 𝒰 (Sub.box U) := pi hU

end IsDefinableFrom

theorem PPFormula.exists_eval_eq {K : Type} {T : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {N : RankModule K} {U : T → N.Sub Unit} {𝒰}
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) {A : N.Sub ι} (definable : IsDefinableFrom 𝒰 A) :
    ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = A := by
  classical
  have pow {ι : Type} [Fintype ι] {V} (mem : V ∈ 𝒰 ∪ {⊥, ⊤}) :
      ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = V.pow ι := by
    obtain ⟨a, rfl⟩ := among mem
    exact ⟨box fun _ => a, eval_box ..⟩
  induction definable with
  | of_mem mem => simpa using pow (ι := Unit) (.inl mem)
  | bot => simpa using pow (V := ⊥) (by simp)
  | top => simpa using pow (V := ⊤) (by simp)
  | mapSup _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.mapSup t' w', by rw [eval_mapSup, eq, Sub.mapSup_smul_of_isUnit unit]⟩
  | infComap _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.infComap t' w', by rw [eval_infComap, eq, Sub.infComap_smul_of_isUnit unit]⟩

end ValuedModule
