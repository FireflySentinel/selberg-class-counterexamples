module

public import Lib.Circuit.Defs

@[expose] public section

open Finset
open Fintype (card)

theorem Multiset.map_finsetSum {α β J : Type} (f : α → β) (m : J → Multiset α) (s : Finset J) :
    (∑ j ∈ s, m j).map f = ∑ j ∈ s, (m j).map f :=
  map_sum (mapAddMonoidHom f) ..

namespace Circuit

variable {α β J K : Type} [Fintype J] [Fintype K] {n Q : ℕ}

section Items
variable (x : J → Option α)

def items : Multiset α := univ.1.filterMap x

@[simp] theorem mem_items {a} : a ∈ items x ↔ ∃ j, x j = some a := by
  simp [items]

theorem sum_map_items {M : Type} [AddCommMonoid M] (f : α → M) :
    ((items x).map f).sum = ∑ j, (x j).elim 0 f := by
  rw [items, Multiset.filterMap_eq_bind, Multiset.map_bind, Multiset.sum_bind]
  refine sum_congr rfl fun j _ => ?_
  cases x j <;> simp

theorem items_eq_sum : items x = ∑ j, (x j).elim 0 ({·}) := by
  rw [← sum_map_items, Multiset.sum_map_singleton]

theorem card_items_le : (items x).card ≤ card J := by
  grw [items, ← coe_toList, Multiset.filterMap_coe, Multiset.coe_card, List.length_filterMap_le]
  simp

theorem singleton_eq_items (a : α) : {a} = items fun _ : Fin 1 => some a := by
  simp [items_eq_sum]

theorem map_univ_eq_items (f : J → α) : univ.1.map f = items fun j => some (f j) :=
  (congrFun (Multiset.filterMap_eq_map f) _).symm

theorem sum_items [AddCommMonoid α] : (items x).sum = ∑ j, (x j).elim 0 id := by
  rw [← sum_map_items, Multiset.map_id]

theorem map_items (f : α → β) : (items x).map f = items fun j => (x j).map f :=
  Multiset.map_filterMap ..

theorem filter_items (r : α → Prop) {_ : DecidablePred r} :
    (items x).filter r = items fun j => (x j).elim none fun a => if r a then some a else none := by
  rw [items, items, Multiset.filter_filterMap]
  congr with j : 1
  cases x j <;> simp [Option.filter]

theorem items_add_items (y : K → Option α) : items x + items y = items (Sum.elim x y) := by
  simp [items_eq_sum]

theorem nsmul_items (n : ℕ) : n • items x = items fun p : Fin n × J => x p.2 := by
  simp [items_eq_sum, Fintype.sum_prod_type]

theorem optionElim_items (o : Option β) (y : β → K → Option α) :
    o.elim (items x) (items <| y ·) =
      items (Sum.elim (fun j => o.elim (x j) fun _ => none) fun k => o.elim none (y · k)) := by
  cases o <;> simp [items_eq_sum]

theorem bind_items (f : α → K → Option β) :
    (items x).bind (items <| f ·) = items fun p : J × K => (x p.1).elim none (f · p.2) := by
  rw [Multiset.bind, Multiset.join, sum_map_items, items_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  cases h : x j <;> simp [h, items_eq_sum]

end Items

theorem items_places {l : List α} (le : l.length ≤ Q) : items (places Q l) = l := by
  induction l generalizing Q with
  | nil => simp [items_eq_sum]
  | cons a l ih =>
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    rw [← Multiset.cons_coe, ← ih (Nat.le_of_succ_le_succ le)]
    simp [items_eq_sum, Fin.sum_univ_succ, places]

theorem ShortList.coe_eq_items (l : ShortList α Q) : l.1 = items fun i : Fin Q => l.1[i.1]? :=
  (items_places l.length_le).symm

theorem ShortList.pairwise_iff (l : ShortList α Q) {r : α → α → Prop} :
    l.1.Pairwise r ↔ ∀ p q : Fin Q, p < q → ∀ u ∈ l.1[p.1]?, ∀ v ∈ l.1[q.1]?, r u v := by
  simp +contextual [List.pairwise_iff_getElem, Fin.forall_iff, List.getElem?_eq_some_iff]
  grind [l.length_le]

theorem exists_places_eq {y : Fin Q → Option α}
    (last : ∀ p q, q ≤ p → (y p).isSome → (y q).isSome) :
    ∃ l : ShortList α Q, places Q l.1 = y := by
  let n := #{j | (y j).isSome}
  have filled {j : Fin Q} : j < n ↔ (y j).isSome := Fin.lt_card_filter_univ_iff_apply_of_imp _ last
  have le : n ≤ Q := by simpa using card_le_univ {j | (y j).isSome}
  refine ⟨⟨.ofFn fun i => (y (i.castLE le)).get (filled.1 i.2), by simpa⟩, funext fun j => ?_⟩
  simp +contextual [List.getElem?_ofFn, filled]

def IsCheckedOnPairs {ι Y D : Type} (var : ι → Y → D) : Prop :=
  ∀ η : ι → D, (∀ u v, ∃ y, η u = var u y ∧ η v = var v y) →
    ∃ y, ∀ u, η u = var u y

class HasCode (α : Type) where
  BitIndex : Type
  [fintypeBitIndex : Fintype BitIndex]
  [nonempty : Nonempty α]
  code : α → BitIndex → Bool
  code_injective : code.Injective
  isCheckedOnPairs_code : IsCheckedOnPairs fun p a => code a p

attribute [instance_reducible, instance] HasCode.fintypeBitIndex
attribute [instance low] HasCode.nonempty
export HasCode (BitIndex code code_injective isCheckedOnPairs_code)

def size (α : Type) [HasCode α] : ℕ := card (BitIndex α)

abbrev HasCode.comap [HasCode β] [Nonempty α] (f : α → β) (injective : f.Injective)
    (onto : ∀ b, (∀ p q, ∃ a, code b p = code (f a) p ∧ code b q = code (f a) q) → ∃ a, f a = b) :
    HasCode α where
  BitIndex := BitIndex β
  code := code ∘ f
  code_injective := code_injective.comp injective
  isCheckedOnPairs_code u pairs := by
    obtain ⟨b, hb⟩ := isCheckedOnPairs_code u fun p q => (pairs p q).imp' f fun _ => id
    obtain ⟨a, rfl⟩ := onto b (by simpa [hb] using pairs)
    exact ⟨a, hb⟩

instance : HasCode Bool where
  BitIndex := Unit
  code w _ := w
  code_injective _ _ eq := congrFun eq ()
  isCheckedOnPairs_code u _ := ⟨u (), fun _ => rfl⟩

noncomputable instance : HasCode Prop :=
  .comap _ Equiv.propEquivBool.injective fun b _ => Equiv.surjective _ b

variable [HasCode α] [HasCode β]

instance : HasCode (α × β) where
  BitIndex := BitIndex α ⊕ BitIndex β
  code x := Sum.elim (code x.1) (code x.2)
  code_injective := by simp [Function.Injective, Sum.elim_eq_iff, code_injective.eq_iff]
  isCheckedOnPairs_code u pairs := by
    obtain ⟨a, ha⟩ : ∃ a, ∀ p, u (.inl p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inl p) (.inl q)).imp' Prod.fst fun _ => id
    obtain ⟨b, hb⟩ : ∃ b, ∀ p, u (.inr p) = code b p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inr p) (.inr q)).imp' Prod.snd fun _ => id
    exact ⟨(a, b), Sum.rec ha hb⟩

instance : HasCode (J → α) where
  BitIndex := J × BitIndex α
  code x p := code (x p.1) p.2
  code_injective _ _ eq := funext fun j => code_injective (funext (congrFun eq ⟨j, ·⟩))
  isCheckedOnPairs_code u pairs := by
    have part (j) : ∃ a, ∀ p, u (j, p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (j, p) (j, q)).elim fun x bits => ⟨x j, bits⟩
    choose x hx using part
    exact ⟨x, fun p => hx p.1 p.2⟩

@[simp] theorem card_bitIndex : card (BitIndex α) = size α := rfl
@[simp] theorem size_bool : size Bool = 1 := rfl
@[simp] theorem size_prop : size Prop = 1 := rfl
@[simp] theorem size_prod : size (α × β) = size α + size β := Fintype.card_sum
@[simp] theorem size_pi : size (J → α) = card J * size α := Fintype.card_prod ..

noncomputable instance (priority := low) : Fintype α :=
  @Fintype.ofFinite α (.of_injective code code_injective)

noncomputable instance : HasCode (Option α) :=
  .comap (fun o => (o.isSome, o.getD (Classical.arbitrary α)))
    (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨_ | _, a⟩ pairs
    ·
      refine ⟨none, Prod.ext rfl (code_injective (funext fun p => ?_))⟩
      obtain ⟨_ | _, ⟨⟩, bit⟩ := pairs (.inl ()) (.inr p)
      exact bit.symm
    · exact ⟨a, rfl⟩

noncomputable instance : HasCode (α ⊕ β) :=
  .comap (fun x => (x.getLeft?, x.getRight?)) (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨a, b⟩ pairs
    obtain ⟨e, left : a.isSome = e.getLeft?.isSome, right : b.isSome = e.getRight?.isSome⟩ :=
      pairs (.inl (.inl ())) (.inr (.inl ()))
    cases a <;> cases b <;> cases e <;> simp_all

instance : HasCode (Fin (2 ^ n)) where
  BitIndex := Fin n
  code a i := a.1.testBit i
  code_injective a b eq := by
    simpa [Nat.ofBits_testBit, Nat.mod_eq_of_lt, Fin.val_inj] using congrArg Nat.ofBits eq
  isCheckedOnPairs_code u _ := ⟨Fin.ofBits u, by simp⟩

instance {α : Type} : Nonempty (ShortList α Q) := ⟨[], by simp⟩

noncomputable instance : HasCode (ShortList α Q) :=
  .comap _ places_injective fun y pairs => exists_places_eq fun i j _ => by
    obtain ⟨l, hi, hj⟩ : ∃ l : ShortList α Q,
        (y i).isSome = l.1[i.1]?.isSome ∧ (y j).isSome = l.1[j.1]?.isSome :=
      pairs (i, .inl ()) (j, .inl ())
    simp only [hi, hj, isSome_getElem?]
    omega

abbrev Bits (n : ℕ) := Fin n → Bool

variable (n) in

noncomputable def paddedCode (a : α) : Bits n := fun i =>
  if h : i < size α then code a ((Fintype.equivFinOfCardEq card_bitIndex).symm ⟨i, h⟩) else false

theorem paddedCode_injective (fits : size α ≤ n) : (paddedCode n : α → _).Injective :=
  fun a b eq => code_injective <| funext fun p => by
    simpa [paddedCode] using congrFun eq ((Fintype.equivFinOfCardEq card_bitIndex p).castLE fits)

variable (α) in

noncomputable abbrev codeOrder : LinearOrder α :=
  .lift' (fun a => Fin.ofBits (paddedCode (size α) a)) fun _ _ eq =>
    paddedCode_injective le_rfl (funext fun i => by simpa using congr(($eq).1.testBit i))

@[simp] theorem size_option : size (Option α) = 1 + size α := size_prod (α := Bool)
@[simp] theorem size_sum : size (α ⊕ β) = size (Option α) + size (Option β) := size_prod
@[simp] theorem size_fin_two_pow : size (Fin (2 ^ n)) = n := Fintype.card_fin n

@[simp] theorem size_shortList : size (ShortList α Q) = Q * size (Option α) :=
  size_pi.trans (by rw [Fintype.card_fin])

attribute [irreducible] size

end Circuit
