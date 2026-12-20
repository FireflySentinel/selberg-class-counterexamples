module

public import Lib.Circuit.Arithmetic

@[expose] public section

open Finset
open Fintype (card)

namespace Circuit

variable {α β γ J K : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] [Fintype K]
  {ℓ : ℕ} {σ : GrowthScale} {s Q : ℕ}

variable (ℓ σ s Q) in

@[fun_prop] def IsListed (m : γ → Multiset α) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : γ → J → Option α),
    card J ≤ Q ∧ HasCircuitOfLevel ℓ σ s g ∧ m = fun x => items (g x)

theorem IsListed.card_le {m : γ → Multiset α} (listed : IsListed ℓ σ s Q m) (x) :
    (m x).card ≤ Q := by
  obtain ⟨_, _, g, places, -, rfl⟩ := listed
  exact (card_items_le (g x)).trans places

namespace HasCircuitOfLevel

omit [Fintype J] [Fintype K] in

@[fun_prop] theorem sumElim {f : γ → J → α} {g : γ → K → α}
    (hf : ∀ j, HasCircuitOfLevel ℓ σ s (f · j)) (hg : ∀ k, HasCircuitOfLevel ℓ σ s (g · k))
    (p : J ⊕ K) : HasCircuitOfLevel ℓ σ s fun x => Sum.elim (f x) (g x) p :=
  p.rec hf hg

variable {g : γ → J → Option α}

@[fun_prop] theorem isListed (easy : HasCircuitOfLevel ℓ σ s g) (places : card J ≤ Q) :
    IsListed ℓ σ s Q fun x => items (g x) := ⟨J, _, g, places, easy, rfl⟩

@[fun_prop] theorem finsetSum [AddCommMonoid α] (few : card J ≤ σ s)
    (add : HasCircuitOfLevel ℓ σ s fun z : α × α => z.1 + z.2) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => ∑ j, r j := by
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => univ.toList.foldr (r · + ·) 0 :=
    foldr (fun j => by first_order [add]) _ _ (by rw [length_toList]; level)
  exact loop.congr fun r => by rw [← sum_map_toList, List.sum_eq_foldr, List.foldr_map]

open scoped Fin.CommRing in

@[fun_prop] theorem card_le_card {g' : γ → K → Option β} (easy : HasCircuitOfLevel ℓ σ s g)
    (few : card J ≤ σ s) (easy' : HasCircuitOfLevel ℓ σ s g') (few' : card K ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ (items (g' x)).card := by
  have count {δ : Type} {m : Multiset δ} (le : m.card ≤ σ s) :
      m.card = (m.map fun _ => (1 : Fin (2 ^ σ s))).sum := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt (le.trans_lt Nat.lt_two_pow_self)]
  suffices HasCircuitOfLevel ℓ σ (s + 70) fun x =>
      ¬((items (g' x)).map fun _ => (1 : Fin (2 ^ σ s))).sum <
        ((items (g x)).map fun _ => 1).sum by
    simpa only [count ((card_items_le _).trans few), count ((card_items_le _).trans few'),
      ← not_lt, ← Fin.lt_def]
  first_order [easy, easy']

@[fun_prop] theorem card_le (easy : HasCircuitOfLevel ℓ σ s g) (few : card J ≤ σ s) {n : ℕ}
    (small : n ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ n := by
  simpa [← map_univ_eq_items] using
    easy.card_le_card few (const fun _ : Fin n => Option.some true) (by simpa)

end HasCircuitOfLevel

theorem IsListed.pack {m : γ → Multiset α} {b : ℕ} (listed : IsListed ℓ σ s (σ s) m)
    (lines : b ≤ σ s) (short : size α ≤ σ s) :
    ∃ p : γ → Fin b → Option α, HasCircuitOfLevel ℓ σ (s + 30) p ∧
      ∀ x, (m x).card ≤ b → items (p x) = m x := by
  obtain ⟨J, _, g, few, easy, rfl⟩ := listed
  let step (x j) (y : Fin b → Option α) (i : Fin b) : Option α :=
    (g x j).elim (y i) fun a => if i.1 = 0 then some a else y ⟨i - 1, by omega⟩
  have value (x) (js : List J) :
      js.foldr (step x) (places b []) = places b (js.filterMap (g x)) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      ext1 i
      cases entry : g x j <;> simp [step, ih, entry, List.getElem?_cons]
  refine ⟨_, .foldr (f := step) (fun j => by first_order [easy]) (places b []) univ.toList
    (by rw [length_toList]; level), fun x fits => ?_⟩
  have entries : items (g x) = univ.toList.filterMap (g x) := by
    rw [items, ← coe_toList, Multiset.filterMap_coe]
  simp only [value, entries] at fits ⊢
  exact items_places fits

end Circuit
