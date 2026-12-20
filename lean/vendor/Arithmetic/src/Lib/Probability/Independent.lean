module

public import Lib.Probability.SampleSpace
public import Lib.Probability.Balanced

@[expose] public section

open Function Filter

namespace Discrete

variable {α β γ δ σ τ : Type} {I J : Finset Site}

theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h

theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h

def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I

variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}

theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩

namespace Uniform

theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩

section

variable (h : Uniform E)
include h

theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩

theorem comp_equiv {F : Type} [EquivLike F α β] (e : F) : Uniform (e ∘ E) :=
  h.comp (.of_bijective (EquivLike.bijective e))

theorem dependsOnFinite : DependsOnFinite E :=
  h.elim fun I ⟨π, _, eq⟩ => eq ▸ (dependsOnFinite_pattern I).comp π

theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)

theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective

theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩

theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ

theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg, π, hπ, rfl⟩ :=
    (g⁻¹.eventually_mem_localPermsOn.and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  exact ⟨I, π ∘ e, hπ.comp (.of_bijective e.bijective), funext fun ω => congrArg π (he ω)⟩

end

theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, acts⟩ := exists_localPerm_pattern_eq e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (acts ω)⟩

theorem exists_smul_eq_and {D' : SampleSpace → β} (h₁ : Uniform (pair E₁ E'))
    (h₂ : Uniform (pair E₂ D')) : ∃ g : LocalPerm, g • E₁ = E₂ ∧ g • E' = D' :=
  (h₁.exists_smul_eq h₂).imp fun _ eq => ⟨congrArg (Prod.fst ∘ ·) eq, congrArg (Prod.snd ∘ ·) eq⟩

theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst

theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd

theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) :=
  h.comp (.of_bijective Prod.swap_bijective)

theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (bijective_shear κ))

variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h

theorem apply (i : σ) : Uniform (E · i) := h.comp (isBalanced_eval i)

theorem splitAt (i : σ) : Uniform (pair (E · i) fun ω (j : {j // j ≠ i}) => E ω j) := by
  classical exact h.comp_equiv (Equiv.piSplitAt i α)

end Uniform

variable (α) in

theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = .ker (pattern J) := by
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  let J : Finset Site := {(⟨Nat.card α, Nat.card_pos⟩, l)}
  obtain ⟨e⟩ : Nonempty (Pattern J ≃ α) := Finite.card_eq.1 (by simp [J])
  exact ⟨J, by grind [Finset.disjoint_left], _, (uniform_pattern J).comp_equiv e,
    Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'

theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', id, id, h, rfl, rfl⟩

theorem Independent.uniform_pair (h : Independent E E') (hE : Uniform E) (hE' : Uniform E') :
    Uniform (pair E E') := by
  obtain ⟨_, _, A, A', f, f', both, rfl, rfl⟩ := h
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))

theorem Independent.comp (h : Independent Z Z') (g : α → γ) (g' : β → δ) :
    Independent (g ∘ Z) (g' ∘ Z') := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  exact ⟨_, _, E, E', g ∘ f, g' ∘ f', both, rfl, rfl⟩

theorem Independent.mono (h : Independent Z Z') (hY : Y.FactorsThrough Z)
    (hY' : Y'.FactorsThrough Z') : Independent Y Y' := by
  rw [← hY.extend_comp fun _ => Y 0, ← hY'.extend_comp fun _ => Y' 0]
  exact h.comp _ _

theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  Uniform.independent <| (uniform_pattern _).comp_equiv (Equiv.piFinsetUnion Symbol disjoint).symm

theorem DependsOnFinite.independent_unit (hZ : DependsOnFinite Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI =>
    (independent_pattern (Finset.disjoint_empty_right I)).mono hI fun _ _ _ => rfl

variable (α) in

theorem DependsOnFinite.exists_uniform_independent [Finite α] [Nonempty α]
    (hY : DependsOnFinite Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, (independent_pattern fresh).mono reads.ge hI⟩

variable (α) in

theorem Uniform.exists_uniform_pair [Finite α] [Nonempty α] (h : Uniform E') :
    ∃ E : SampleSpace → α, Uniform (pair E E') :=
  have ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent α
  ⟨E, fresh.uniform_pair hE h⟩

namespace Independent

theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, _, _, both, left, right⟩ => ⟨_, _, _, _, _, _, both.swap, right, left⟩

theorem left : Independent Z Z' → DependsOnFinite Z :=
  fun ⟨_, _, _, _, f, _, both, left, _⟩ => left ▸ both.fst.dependsOnFinite.comp f

theorem right (h : Independent Z Z') : DependsOnFinite Z' := h.symm.left

theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id

theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y := h.comp id Prod.fst

theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' := h.comp id Prod.snd

theorem exists_fixing_factorsThrough (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J, Disjoint I J ∧ (g • Z').FactorsThrough (pattern J) := by
  obtain ⟨_, γ, E, E', f, f', both, rfl, rfl⟩ := h
  obtain ⟨K, hK⟩ := both.fst.dependsOnFinite
  obtain ⟨_, _⟩ := And.intro both.snd.finite both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern γ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have target : Uniform (pair E W) :=
    ((independent_pattern hJK.symm).mono hK reads.ge).uniform_pair both.fst hW
  obtain ⟨g, fixes, rfl⟩ := both.exists_smul_eq_and target
  exact ⟨g, congrArg (f ∘ ·) fixes, J, hJI.symm, fun _ _ agree => congrArg f' (reads.ge agree)⟩

end Independent

theorem DependsOnFinite.exists_smul_smul_eq (hZ : DependsOnFinite Z) :
    ∃ g : LocalPerm, Independent (g • Z) Z ∧ g • g • Z = Z := by
  obtain ⟨I, f, rfl⟩ := hZ.exists_eq_comp_pattern
  obtain ⟨E, joint⟩ := (uniform_pattern I).exists_uniform_pair (Pattern I)
  obtain ⟨g, rfl, back⟩ := joint.swap.exists_smul_eq_and joint
  exact ⟨g, joint.independent.comp f f, congrArg (f ∘ ·) back⟩

namespace Uniform

theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (δ : Type) (T : SampleSpace → δ) (f : δ → γ), Uniform (pair E T) ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, T, _, f, both, rfl, eq⟩ := hY
  exact ⟨δ, T, f, (both.independent.comp_left _).uniform_pair h both.snd, eq⟩

theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩

theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regrouped : Uniform (pair E (pair E' T)) := joint.comp_equiv (Equiv.prodAssoc ..)
  exact regrouped.independent.comp id fun p => (f p.2, p.1)

section Tuple

variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h

theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E · i) fun ω (j : s) => E ω j :=
  (h.splitAt i).independent.comp id fun x (j : s) => x ⟨j, ne_of_mem_of_not_mem j.2 hi⟩

end Tuple

open QuotientAddGroup

variable [AddCommGroup α]

theorem add_of_uniform_mk {H : AddSubgroup α} {U : SampleSpace → H} {T : SampleSpace → α}
    (h : Uniform U) (hT : Independent U T) (low : Uniform (mk' H ∘ T)) :
    Uniform (T + Subtype.val ∘ U) := by
  let high (a : α) : H := ⟨-(a : α ⧸ H).out + a, QuotientAddGroup.eq.1 (out_eq' _)⟩
  have digits : Bijective fun p : H × α ⧸ H => p.2.out + p.1 :=
    bijective_iff_has_inverse.2
      ⟨fun a => (high a, a), fun p => by simp [high], fun a => by simp [high]⟩
  obtain ⟨uniform, indep⟩ := h.add_comp_and_independent hT high
  have joint : Uniform (pair (U + high ∘ T) (mk' H ∘ T)) :=
    (indep.comp id _).uniform_pair uniform low
  convert joint.comp (.of_bijective digits) using 1
  funext ω
  simp [high]
  abel

theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  let p := map Λ (Λ ⊔ Λ') (.id α) le_sup_left
  obtain ⟨τ, r, bijective⟩ : ∃ (τ : Type) (r : α ⧸ Λ → τ), Bijective fun c => (p c, r c) :=
    IsBalanced.of_surjective_addMonoidHom p (.of_comp (g := mk) mk_surjective)
  have eq_iff (x y : α) : (x : α ⧸ Λ) = y ↔ (x : α ⧸ Λ ⊔ Λ') = y ∧ r x = r y :=
    bijective.1.eq_iff.symm.trans Prod.ext_iff
  let ψ (c : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left c), map _ Λ' (.id α) inf_le_right c)
  have ψ_eq (x : α) : ψ x = (r x, ↑x) := rfl
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    rw [ψ_eq, ψ_eq, Prod.mk.injEq, QuotientAddGroup.eq] at same
    obtain ⟨same_r, mem : -x + y ∈ Λ'⟩ := same
    have left : (x : α ⧸ Λ) = y :=
      (eq_iff x y).2 ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right mem), same_r⟩
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, mem⟩
  have onto : Surjective ψ := fun (u, y) => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum : v + v' = -x + y⟩ :=
      AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    have right : (↑(x + v) : α ⧸ Λ') = y :=
      QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv')
    exact ⟨↑(x + v), by rw [ψ_eq, mk_add_of_mem x hv, right]⟩
  refine ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩), Setoid.ext fun _ _ => ?_⟩
  exact Prod.ext_iff.trans (eq_iff ..).symm

end Uniform

end Discrete
