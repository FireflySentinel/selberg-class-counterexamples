module

public import Lib.Analysis.Normed.MarkovKakutani
public import New.Model.Adelic.Defs

@[expose] public section

open NumberField ValuedModule RankModule Matrix Discrete GaussianModel.Definable

noncomputable section

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K} {L : GlobalLattices G}
  {A : G.Definable}

namespace GlobalLattices

attribute [local simp] Sub.ext_iff Sum.exists_fun_iff_exists_elim Sub.mem_map_selectionMatrix

theorem builds_right {B : G.Definable} : L.Builds (A.directSum B) B 0 :=
  .map Sum.inr (by simpa using fun _ _ => ⟨0, zero_mem _⟩)

theorem exists_builds (A S : G.Definable) : ∃ c, L.Builds A S c := by
  classical
  obtain @⟨κ, _, S, definable⟩ := S
  obtain ⟨w, rfl⟩ : ∃ w : PPFormula (𝓞 K) G.steps κ, w.eval (algebraMap ..) (↑) = S :=
    PPFormula.exists_eval_eq (by rw [G.steps_union_bot_top, Subtype.range_coe]) definable
  let whole (_ : κ) : G.steps := ⟨⊤, G.steps_union_bot_top.le (by simp)⟩
  let Z := (box w.label).infKer w.eqn
  let graph := (Z.directSum (box whole)).infKer (w.out.fromCols (-1))
  have value : w.eval (algebraMap ..) (↑) = graph.sub.map (selectionMatrix K .inr) := by
    simp [graph, Z, whole, PPFormula.eval, Sub.mem_map, fromCols_map, onTuples_fromCols,
      Matrix.map_neg, add_neg_eq_zero]
  have kernel : L.Builds A Z _ := ((Builds.box _).trans builds_right).trans (.infKer _ ∅ 0)
  have both : L.Builds Z graph _ := (Builds.box whole).trans (.infKer _ ∅ 0)
  exact ⟨_, (kernel.trans both).trans (.map Sum.inr value)⟩

local instance : Zero G.Definable := ⟨zero⟩

local instance : Add G.Definable := ⟨directSum⟩

theorem isPriceList_builds (hadamard : ∀ x, L.Builds zero zero x → 0 ≤ x) :
    IsPriceList L.Builds where
  trans := .trans
  add_right built E := built.directSum E
  add_right_comm _ _ _ := .swap
  zero_add B := ⟨.map _ (zero_directSum_eq_map B), builds_right⟩
  exists_price := exists_builds
  bddBelow := ⟨0, hadamard⟩

theorem exists_invariant_height (hadamard : ∀ x, L.Builds zero zero x → 0 ≤ x) :
    ∃ η : G.Definable → ℝ, (∀ A B x, L.Builds A B x → η B ≤ η A + x) ∧
      (∀ A B, η (A.directSum B) = η A + η B) ∧ ∀ (g : LocalPerm) A, η (g • A) = η A := by
  have translate_mem (g : LocalPerm) φ (hφ : φ ∈ additiveValues L.Builds) :
      φ ∘ (g • ·) ∈ additiveValues L.Builds :=
    comp_mem_additiveValues hφ (zero := mk_congr (Reduction.app_bot _))
      (add := fun _ _ => smul_directSum ..) (keeps := fun _ _ _ built => built.smul g)
  have locallyFinite (s : Finset LocalPerm) :
      ∃ H : Subgroup LocalPerm, Finite H ∧ ∀ g ∈ s, g ∈ H := by
    obtain ⟨I, mem⟩ : ∃ I, ∀ g ∈ s, g.1 ∈ localPermsOn I :=
      (s.eventually_all.2 fun g _ => g.eventually_mem_localPermsOn).exists
    exact ⟨(localPermsOn I).subgroupOf localPerms, inferInstance, mem⟩
  have list := isPriceList_builds hadamard
  obtain ⟨η, ⟨⟨-, price⟩, additive⟩, invariant⟩ :
      ∃ η ∈ additiveValues L.Builds, ∀ g : LocalPerm, η ∘ (g • ·) = η :=
    list.isCompact_additiveValues.exists_forall_comp_smul_eq convex_additiveValues
      list.additiveValues_nonempty translate_mem locallyFinite
  exact ⟨η, price, additive, fun g => congrFun (invariant g)⟩

end GlobalLattices
