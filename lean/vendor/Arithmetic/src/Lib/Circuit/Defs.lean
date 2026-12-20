module

public import Mathlib

@[expose] public section

open Finset

namespace Circuit

section ShortList
open Fintype (card)
variable {α β : Type} {Q : ℕ}

abbrev ShortList (α : Type) (Q := 4) := {l : List α // l.length ≤ Q}

variable (Q) in

abbrev places (l : List α) (i : Fin Q) : Option α := l[i.1]?

theorem places_injective : (fun l : ShortList α Q => places Q l.1).Injective :=
  fun l l' eq => Subtype.ext <|
    List.ext_getElem?' fun i hi => congrFun eq ⟨i, hi.trans_le (max_le l.2 l'.2)⟩

noncomputable instance [Fintype α] : Fintype (ShortList α Q) := .ofInjective _ places_injective

theorem card_subtype_length_le [Fintype α] : card (ShortList α Q) ≤ (card α + 1) ^ Q := by
  simpa using Fintype.card_le_of_injective _ (places_injective (α := α))

theorem ShortList.length_le (x : ShortList α Q) : x.1.length ≤ Q := x.2

def ShortList.map (f : α → β) (l : ShortList α) : ShortList β := ⟨l.1.map f, by simpa using l.2⟩

end ShortList

end Circuit
