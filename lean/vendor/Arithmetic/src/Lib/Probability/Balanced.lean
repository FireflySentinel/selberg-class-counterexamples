module

public import Mathlib

@[expose] public section

open Function

namespace Discrete

variable {α β γ δ : Type} {f f' : α → β}

def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)

theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩

theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩

namespace IsBalanced

theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩

theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩

theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩

theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩

theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2

theorem of_fibre_equiv (e : ∀ b, {a // f a = b} ≃ γ) : IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e)).bijective⟩

theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  of_fibre_equiv (f.fiberEquivKerOfSurjective hf)

variable [Finite α] [Nonempty α]

theorem card_preimage (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} = Nat.card {b // p b} * (Nat.card α / Nat.card β) := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.map f ‹_›
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  simp [Nat.card_congr part, Nat.card_congr e, Nat.card_pos]

theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  have same (b) : Nat.card {a // f' a = b} = Nat.card {a // f a = b} :=
    (hf'.card_preimage (· = b)).trans (hf.card_preimage (· = b)).symm
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (same b)).some)⟩

theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  have := Finite.of_surjective f hf.surjective
  let k := Nat.card α / Nat.card β
  have ne : k ≠ 0 := fun zero => by simpa [k, zero, Nat.card_pos.ne'] using hf.card_preimage ⊤
  have fibre (c) : Nat.card {b // g b = c} * k = Nat.card α / Nat.card γ := by
    simpa [k, ← hf.card_preimage] using h.card_preimage (· = c)
  exact of_fibre_equiv fun c => Finite.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left ne (fibre c))

end IsBalanced

theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id

theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩

theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩

theorem bijective_shear [AddGroup α] (κ : β → α) : Bijective fun q : α × β => (q.1 + κ q.2, q.2) :=
  (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective

end Discrete
