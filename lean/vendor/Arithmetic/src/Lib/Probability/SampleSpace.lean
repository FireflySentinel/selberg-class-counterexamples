module

public import Mathlib

@[expose] public section

open Function Filter

namespace Discrete

abbrev Site : Type := ℕ+ × ℕ

abbrev Symbol (n : Site) : Type := ZMod n.1

abbrev SampleSpace : Type := ∀ n : Site, Symbol n

abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n

def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n

variable {α β : Type*}

def DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)

abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}

theorem pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w

theorem pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩

theorem _root_.Function.FactorsThrough.pattern_mono (hX : X.FactorsThrough (pattern I))
    (le : I ⊆ J) : X.FactorsThrough (pattern J) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨n, le n.2⟩)

def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I

theorem comp_ofPattern_comp_pattern (hX : X.FactorsThrough (pattern I)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX (pattern_updateFinset ..)

theorem DependsOnFinite.eventually_factorsThrough (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, X.FactorsThrough (pattern I) :=
  hX.elim fun I hI => (eventually_ge_atTop I).mono fun _ => hI.pattern_mono

protected theorem DependsOnFinite.exists_eq_comp_pattern (hX : DependsOnFinite X) :
    ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ h => ⟨_, (comp_ofPattern_comp_pattern h).symm⟩

theorem DependsOnFinite.eventually_comp_pattern (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  hX.eventually_factorsThrough.mono fun _ => comp_ofPattern_comp_pattern

theorem dependsOnFinite_pattern (I : Finset Site) : DependsOnFinite (pattern I) := ⟨I, .rfl⟩

theorem dependsOnFinite_apply (n : Site) : DependsOnFinite (· n) :=
  ⟨{n}, fun _ _ agree => congrFun agree ⟨n, by simp⟩⟩

theorem DependsOnFinite.const (a : α) : DependsOnFinite fun _ => a := ⟨∅, fun _ _ _ => rfl⟩

theorem DependsOnFinite.of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    DependsOnFinite Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩

theorem DependsOnFinite.comp (hX : DependsOnFinite X) (f : α → β) : DependsOnFinite (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f

theorem DependsOnFinite.exists_eq_comp_pattern_and (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    ∃ I f g, X = f ∘ pattern I ∧ Y = g ∘ pattern I :=
  have ⟨I, left, right⟩ := (hX.eventually_comp_pattern.and hY.eventually_comp_pattern).exists
  ⟨I, _, _, left.symm, right.symm⟩

theorem DependsOnFinite.prodMk (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    DependsOnFinite (pair X Y) := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  exact (dependsOnFinite_pattern I).comp (pair f g)

theorem DependsOnFinite.add [Add α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2

theorem DependsOnFinite.sub [Sub α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X - X') :=
  (hX.prodMk hX').comp fun p => p.1 - p.2

theorem DependsOnFinite.finite_range (hX : DependsOnFinite X) : (Set.range X).Finite := by
  obtain ⟨I, f, rfl⟩ := hX.exists_eq_comp_pattern
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)

def extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl

theorem extendPerm_apply (e ω) : extendPerm I e ω = updateFinset ω I (e (pattern I ω)) := rfl

theorem pattern_extendPerm (e ω) : pattern I (extendPerm I e ω) = e (pattern I ω) :=
  pattern_updateFinset ..

def localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range

theorem apply_eq_of_mem_localPermsOn {g} (hg : g ∈ localPermsOn I) (ω) : ∀ n ∉ I, g ω n = ω n := by
  obtain ⟨e, rfl⟩ := hg
  simp +contextual [extendPerm_apply, updateFinset]

theorem exists_pattern_apply {g} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨e, pattern_extendPerm e⟩

def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := .of_forall fun _ => one_mem _
  mul_mem' hg hk := hg.mp (hk.mono fun _ hk hg => mul_mem hg hk)
  inv_mem' hg := hg.mono fun _ => inv_mem

theorem mem_localPerms {g : Equiv.Perm SampleSpace} (outside : ∀ ω, ∀ n ∉ I, g ω n = ω n)
    (inside : ∀ n ∈ I, DependsOnFinite (g · n)) : g ∈ localPerms := by
  filter_upwards [eventually_ge_atTop I,
    (eventually_all_finset I).2 (inside · · |>.eventually_factorsThrough)] with J le known
  obtain ⟨e, he⟩ : ∃ e, pattern J ∘ g = e ∘ pattern J :=
    (factorsThrough_iff _).1 fun ω ω' agree => funext fun n => by
      by_cases hn : n.1 ∈ I
      · exact known n hn agree
      · simpa [pattern, outside _ n hn] using congrFun agree n
  have onto : Surjective (e ∘ pattern J) := he ▸ (pattern_surjective J).comp g.surjective
  have bijective : Bijective e := onto.of_comp.bijective_of_finite
  refine ⟨.ofBijective e bijective, Equiv.ext fun ω => funext fun n => ?_⟩
  have moved : e (pattern J ω) = pattern J (g ω) := (congrFun he ω).symm
  by_cases hn : n ∈ J
  · simp [extendPerm_apply, moved, updateFinset, pattern, hn]
  · simp [extendPerm_apply, updateFinset, hn, outside ω n (mt (le ·) hn)]

abbrev LocalPerm : Type := localPerms

theorem LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) :
    ∀ᶠ I in atTop, g.1 ∈ localPermsOn I := g.2

theorem exists_localPerm_pattern_eq (e : Equiv.Perm (Pattern I)) :
    ∃ g : LocalPerm, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) :=
  have mem : extendPerm I e ∈ localPerms := mem_localPerms (apply_eq_of_mem_localPermsOn ⟨e, rfl⟩)
    fun n hn => ⟨I, fun _ _ agree => by simp [extendPerm_apply, updateFinset, hn, agree]⟩
  ⟨⟨_, mem⟩, pattern_extendPerm e⟩

instance (I : Finset Site) : Finite ((localPermsOn I).subgroupOf localPerms) :=
  Set.Finite.preimage (f := (Subtype.val : localPerms → _)) Subtype.val_injective.injOn
    (Set.finite_range (extendPerm I))

variable {g : LocalPerm}

instance : MulAction LocalPerm (SampleSpace → α) := arrowAction

theorem smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)

theorem smul_eq_self_of_disjoint (hX : X.FactorsThrough (pattern J)) (hIJ : Disjoint I J)
    (hg : g.1 ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX <| funext fun n =>
    apply_eq_of_mem_localPermsOn (inv_mem hg) ω n (Finset.disjoint_right.1 hIJ n.2)

theorem factorsThrough_smul (hg : g.1 ∈ localPermsOn I) (hX : X.FactorsThrough (pattern I)) :
    (g • X).FactorsThrough (pattern I) := by
  obtain ⟨e, he⟩ := exists_pattern_apply (inv_mem hg)
  intro ω ω' agree
  have same : pattern I (g.1⁻¹ ω) = pattern I (g.1⁻¹ ω') := by rw [he, he, agree]
  exact hX same

theorem DependsOnFinite.smul (hX : DependsOnFinite X) (g : LocalPerm) :
    DependsOnFinite (g • X) := by
  obtain ⟨I, hI, hg⟩ := (hX.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  exact ⟨I, factorsThrough_smul hg hI⟩

end Discrete
