module

public import Lib.AsymptoticSpectrum.Tensor.Classes
public import New.Seed.Uncrossing.Grid

@[expose] public section

open Finset Classical Tensor TensorClass
open Fintype (card)

namespace PlaneNet

open Circuit (IsCheckedOnPairs)

variable {K V V' D E X X' S : Type} [CommRing K] {w : ℕ} {m m' : Multiset (Sym2 V)}

abbrev mapEnds (f : V → V') : Multiset (Sym2 V) →+ Multiset (Sym2 V') :=
  Multiset.mapAddMonoidHom (.map f)

variable [DecidableEq V] {ends : E → Sym2 V}

def endsOf (m : Multiset (Sym2 V)) (e : m) : Sym2 V := e

theorem sum_endsOf (m : Multiset (Sym2 V)) : ∑ e, {endsOf m e} = m :=
  (congrArg Multiset.sum (m.map_univ ({·}))).trans m.sum_map_singleton

theorem sum_map_endsOf (f : V → V') (m : Multiset (Sym2 V)) :
    ∑ e, {(endsOf m e).map f} = mapEnds f m := by
  simpa using congr(mapEnds f $(sum_endsOf m))

def degree (v : V) : Multiset (Sym2 V) →+ ℕ := Multiset.countPAddMonoidHom (v ∈ ·)

@[simp] theorem degree_singleton (v : V) (e) : degree v {e} = if v ∈ e then 1 else 0 := by
  simp [degree, ← Multiset.cons_zero, Multiset.countP_cons]

def bitsAt (ends : E → Sym2 V) (v : V) (z : E → Bool) (e : E) : Bool := v ∈ ends e && z e

abbrev CodesBits (ends : E → Sym2 V) (see : V → (E → Bool) → S) : Prop :=
  ∀ v z z', see v z = see v z' ↔ ∀ e, v ∈ ends e → z e = z' e

theorem codesBits_bitsAt : CodesBits ends (bitsAt ends) := by
  simp only [CodesBits, funext_iff, bitsAt]
  grind

omit [DecidableEq V] in

theorem CodesBits.injective {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    Function.Injective fun z v => see v z :=
  fun _ _ eq => funext fun e => (codes ..).1 (congrFun eq _) e (Sym2.out_fst_mem _)

omit [DecidableEq V] in

theorem CodesBits.isCheckedOnPairs {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    IsCheckedOnPairs see := by
  intro view pairs
  choose z (own : ∀ v, view v = see v (z v)) _ using fun v => pairs v v
  simp only [own, codes] at pairs ⊢
  refine ⟨fun e => z (ends e).out.1 e, fun v e mem => ?_⟩
  obtain ⟨y, first, other⟩ := pairs (ends e).out.1 v
  exact (other e mem).trans (first e (Sym2.out_fst_mem _)).symm

theorem exists_state [Fintype S] (hS : 2 ^ w ≤ card S) {v : V} (few : degree v m ≤ w) :
    ∃ state : (m → Bool) → S, ∀ z z', state z = state z' ↔ ∀ e, v ∈ endsOf m e → z e = z' e := by
  obtain ⟨code⟩ : Nonempty (({e // v ∈ endsOf m e} → Bool) ↪ S) :=
    Function.Embedding.nonempty_of_card_le <| by
      grw [← hS, ← few, ← congrArg (degree v) (sum_endsOf m)]
      simp [Fintype.card_subtype]
  exact ⟨fun z => code (z ·), by simp [funext_iff]⟩

variable [Fintype V] [Fintype E] {Z : Type} [Fintype Z] {see : V → Z → S} {T : (V → X) → ℤ}

noncomputable def acceptedCount (see : V → Z → S) (test : V → X → S → Prop) (x : V → X) : ℤ :=
  #{z | ∀ v, test v (x v) (see v z)}

variable (m T) in

def IsNetwork : Prop := ∃ test, acceptedCount (bitsAt (endsOf m)) test = T

theorem IsNetwork.abs_le (h : IsNetwork m T) (x) : |T x| ≤ 2 ^ m.card := by
  obtain ⟨test, rfl⟩ := h
  simpa [acceptedCount] using mod_cast (card_le_univ _).trans_eq (by simp)

theorem IsNetwork.comp (h : IsNetwork m T) (f : V → X' → X) :
    IsNetwork m fun x => T fun v => f v (x v) := by
  obtain ⟨test, rfl⟩ := h
  exact ⟨fun v a => test v (f v a), rfl⟩

theorem isNetwork_ite (p : V → X → Prop) :
    IsNetwork m fun x => if ∀ v, p v (x v) then 1 else 0 := by
  refine ⟨fun v a y => p v a ∧ y = bitsAt (endsOf m) v ⊥, funext fun x => ?_⟩
  have only_false (z) : (∀ v, bitsAt (endsOf m) v z = bitsAt (endsOf m) v ⊥) ↔ z = ⊥ :=
    funext_iff.symm.trans codesBits_bitsAt.injective.eq_iff
  split_ifs with accepted <;> simp [acceptedCount, forall_and, only_false, filter_eq', accepted]

abbrev knowing {Y : V → Type} (view : ∀ v, S → Y v) : Partitions V S := fun v => .ker (view v)

variable (K) in

noncomputable def wires : Multiset (Sym2 V) →+ TensorClass K V :=
  Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom (Sym2.lift ⟨(wire K · ·), wire_comm⟩))

omit [DecidableEq V] [Fintype V] in
@[simp] theorem wires_singleton (u v : V) : wires K {s(u, v)} = wire K u v := by simp [wires]

omit [DecidableEq V] in

theorem CodesBits.wires_eq [DecidableEq E] {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : wires K m = classOf (knowing see) 1 := by
  let bit (e : Sym2 V) : Partitions V Bool := .push ⊥ ((↑) : {v // v ∈ e} → V)
  have chord : ∀ e, wires K {e} = classOf (bit e) 1 := Sym2.ind fun u v =>
    (wires_singleton u v).trans (classOf_congr (.refl _) (by simp) (by simp [bit]))
  have knows (e v b b') : bit e v b b' ↔ (v ∈ e → b = b') := Partitions.push_val_apply
  have all : knowing see = .pi fun e => bit (ends e) :=
    Partitions.ext (by simp only [Setoid.ker_def, codes, Partitions.pi_apply, knows, implies_true])
  calc wires K m = ∑ e, classOf (bit (ends e)) 1 := by simp [← hm, chord]
    _ = classOf (knowing see) 1 := by simp [← classOf_pi, all, Pi.one_def]

theorem push_ghz_le_wires {n : ℕ} (c : Fin (n + 1) → V) :
    push c (ghz Bool) ≤ wires K (∑ i, {s(c i, c (i + 1))}) := by
  rw [codesBits_bitsAt.wires_eq rfl]
  refine IsSimulatedBy.of_injective (h := fun b _ => b) Function.const_injective (by simp)
    (fun z _ near => ?onto) fun _ b _ b' _ same => ?known
  case known =>
    exact Partitions.push_apply.2 fun i eq => (codesBits_bitsAt ..).1 same i (by simp [eq])
  have next (i : Fin n) : z i.castSucc = z i.succ := by
    obtain ⟨_, ⟨b, -, rfl⟩, seen⟩ := near (c i.succ)
    calc z i.castSucc = b := (codesBits_bitsAt ..).1 seen _ (by simp)
      _ = z i.succ := ((codesBits_bitsAt ..).1 seen _ (by simp)).symm
  exact ⟨z 0, funext (Fin.induction rfl fun i same => same.trans (next i))⟩

omit [DecidableEq V] in

theorem mem_images_iff_exists_test {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (classOf (knowing see) 1).images (knowing row) ↔
      ∃ test, (fun a => ↑(acceptedCount see test (row · a))) = R := by
  have boxes (B) : ((knowing row).prod (knowing see)).IsBox B ↔
      ∃ test : V → X → S → Prop, {p | ∀ v, test v (row v p.1) (see v p.2)} = B := by
    constructor
    · exact fun box => ⟨fun v a s => ∃ p ∈ B, a = row v p.1 ∧ s = see v p.2,
        Set.Subset.antisymm box fun p mem _ => ⟨p, mem, rfl, rfl⟩⟩
    · rintro ⟨test, rfl⟩ p near v
      obtain ⟨p', accepted, input, view⟩ := near v
      convert accepted v using 1
  have count (test : V → X → S → Prop) :
      fibreSum {p : A × Z | ∀ v, test v (row v p.1) (see v p.2)} (1 : Z → K) =
        fun a => ↑(acceptedCount see test (row · a)) := by
    simp [funext_iff, acceptedCount]
  simp [images_classOf, Tensor.images, boxes, count]

theorem mem_images_wires_iff {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (wires K m).images (knowing row) ↔
      ∃ T, IsNetwork m T ∧ (fun a => ↑(T (row · a))) = R := by
  simp [codesBits_bitsAt.wires_eq (sum_endsOf m), mem_images_iff_exists_test, IsNetwork]

theorem isNetwork_iff_mem_images :
    IsNetwork m T ↔ T ∈ (wires ℤ m).images (knowing Function.eval) := by
  simp [mem_images_wires_iff]

theorem isNetwork_iff {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : IsNetwork m T ↔ ∃ test, acceptedCount see test = T := by
  simp [isNetwork_iff_mem_images, codes.wires_eq hm, mem_images_iff_exists_test]

theorem isNetwork_acceptedCount (le : classOf (knowing see) 1 ≤ wires ℤ m) (test) :
    IsNetwork m (acceptedCount see test : (V → X) → ℤ) := by
  let τ : Partitions V (V → X) := knowing Function.eval
  have subset : (classOf (knowing see) 1).images τ ⊆ (wires ℤ m).images τ := by simpa using le id τ
  exact isNetwork_iff_mem_images.2 (subset (mem_images_iff_exists_test.2 ⟨test, rfl⟩))

theorem isNetwork_add_iff {see : V → _ → S} (codes : CodesBits (endsOf m') see) :
    IsNetwork (m + m') T ↔ ∃ U, IsNetwork m U ∧
      (fun x => ∑ z, U fun v => (x v, see v z)) = T := by
  have pairs : (knowing Function.eval).prod (knowing see) =
      knowing fun v (p : (V → X) × _) => (p.1 v, see v p.2) :=
    Partitions.ext (by simp [Setoid.ker_def])
  rw [isNetwork_iff_mem_images, map_add, codes.wires_eq (sum_endsOf m'), images_add, pairs]
  simp [mem_images_wires_iff]

variable [Fintype V'] [DecidableEq V'] {c : V' → V} {m₀ : Multiset (Sym2 V')}

theorem isNetwork_mapEnds_iff (hc : c.Injective) : IsNetwork (mapEnds c m₀) T ↔
    ∃ (outer : V → X → Prop) (U : _), IsNetwork m₀ U ∧
      (fun x => if ∀ v ∉ Set.range c, outer v (x v) then U (x ∘ c) else 0) = T := by
  let ends (e) := (endsOf m₀ e).map c
  have inside (i z) : bitsAt ends (c i) z = bitsAt (endsOf m₀) i z := by
    simp [funext_iff, bitsAt, ends, hc.eq_iff]
  have outside (v) (hv : v ∉ Set.range c) (z) : bitsAt ends v z = ⊥ := by
    simp_all [funext_iff, bitsAt, ends]
  have factor (test : V → X → _ → Prop) : acceptedCount (bitsAt ends) test = fun x =>
      if ∀ v ∉ Set.range c, test v (x v) ⊥ then
        acceptedCount (bitsAt (endsOf m₀)) (test ∘ c) (x ∘ c) else 0 := by
    ext x
    split_ifs with accepted
    · exact congrArg Nat.cast (congrArg card (filter_congr fun z _ => by grind))
    · simpa [acceptedCount] using by grind
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf c m₀)]
  constructor
  · rintro ⟨test, rfl⟩
    exact ⟨(test · · ⊥), _, ⟨_, rfl⟩, (factor test).symm⟩
  · rintro ⟨outer, _, ⟨inner, rfl⟩, rfl⟩
    refine ⟨Function.extend c inner fun v a _ => outer v a, ?_⟩
    simp +contextual [factor, Function.extend_comp hc, Function.extend_apply']

theorem IsNetwork.exists_exchange (few : ∀ v, degree v m ≤ w) (hc : c.Injective)
    (h : IsNetwork (mapEnds c m₀ + m) T) :
    ∃ (Φ : ((V' → X × Fin (2 ^ w)) → ℤ) →+ (V → X) → ℤ) (U : _), IsNetwork m₀ U ∧ T = Φ U ∧
      ∀ m₁ Y, IsNetwork m₁ Y → IsNetwork (mapEnds c m₁ + m) (Φ Y) := by
  choose state (coded : CodesBits (endsOf m) state) using
    fun v => exists_state (Fintype.card_fin _).ge (few v)
  obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
  obtain ⟨outer, U, network, rfl⟩ := (isNetwork_mapEnds_iff hc).1 placed
  let Φ (Y : (V' → X × Fin (2 ^ w)) → ℤ) (x : V → X) := ∑ z,
    if ∀ v ∉ Set.range c, outer v (x v, state v z) then Y fun i => (x (c i), state (c i) z) else 0
  have additive (Y Y') : Φ (Y + Y') = Φ Y + Φ Y' := by
    simp [Φ, funext_iff, ite_add_zero, sum_add_distrib]
  exact ⟨.mk' Φ additive, U, network, rfl, fun m₁ Y other => (isNetwork_add_iff coded).2
    ⟨_, (isNetwork_mapEnds_iff hc).2 ⟨outer, Y, other, rfl⟩, rfl⟩⟩

abbrev legInputs (P : ℕ) {q : ℕ} (x : Fin q → D) (v : Fin P) : Option D := (List.ofFn x)[v.1]?

def IsSmallNetwork (P n q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  q ∈ Set.Ioc 0 P ∧ ∃ m, (∀ v, degree v m ≤ n) ∧ ∃ T, IsNetwork m T ∧ F = T ∘ legInputs P

theorem IsSmallNetwork.isPlanarCount [Fintype D] {P n q : ℕ}
    {F : (Fin q → D) → ℤ} (h : IsSmallNetwork P n q F) (hD : 2 ^ n ≤ card D) :
    IsPlanarCount ((2 * P + 1) ^ 2) q F := by
  obtain ⟨⟨hq, q_le⟩, m, few, _, network, rfl⟩ := h
  choose var (codes : CodesBits (endsOf m) var) using fun v => exists_state hD (few v)
  obtain ⟨test, rfl⟩ := (isNetwork_iff codes (sum_endsOf m)).1 network
  let test' (i : Fin q) (v : Fin P) (a d : D) :=
    if leg : v < q then i = ⟨v, leg⟩ → test v a d else test v none d
  have passes (x z v) : test v (legInputs P x v) (var v z) ↔ ∀ i, test' i v (x i) (var v z) := by
    have := Fin.pos_iff_nonempty.1 hq
    by_cases leg : v < q <;> simp [test', leg]
  simp only [acceptedCount, Function.comp_def, passes, forall_comm (α := Fin P)]
  convert (isPlanarCount_of_pairs hq codes.injective codes.isCheckedOnPairs test').mono ?_
  grw [Fintype.card_fin, q_le, two_mul]

end PlaneNet
