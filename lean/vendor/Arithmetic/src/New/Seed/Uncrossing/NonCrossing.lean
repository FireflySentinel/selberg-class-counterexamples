module

public import New.Seed.Uncrossing.Network

@[expose] public section

open Finset Function Classical
open Fintype (card)

theorem Fin.val_predAbove {P : ℕ} (j : Fin P) (v : Fin (P + 1)) :
    (j.predAbove v).1 = if v.1 ≤ j then v.1 else v - 1 := by
  grind [Fin.predAbove, Fin.coe_castPred]

namespace PlaneNet

section Merge
variable {V V' X X' S : Type} [DecidableEq V] {m : Multiset (Sym2 V)} {w : ℕ}
  {T : (V → X) → ℤ}

theorem IsNetwork.merge [Fintype V] [Fintype V'] [DecidableEq V'] (h : IsNetwork m T)
    (f : V → V') (g : V → X' → X) : IsNetwork (mapEnds f m) fun x => T fun v => g v (x (f v)) := by
  obtain ⟨test, rfl⟩ := h
  let ends (e) := (endsOf m e).map f
  have sees (v z) : bitsAt (endsOf m) v (bitsAt ends (f v) z) = bitsAt (endsOf m) v z :=
    (codesBits_bitsAt ..).2 fun e mem => by grind [bitsAt, Sym2.mem_map]
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf f m)]
  refine ⟨fun u a z => ∀ v, f v = u → test v (g v a) (bitsAt (endsOf m) v z), funext fun x => ?_⟩
  simp [acceptedCount, forall_comm (α := V'), sees]

noncomputable def cutSize (S : Set V) : Multiset (Sym2 V) →+ ℕ :=
  Multiset.countPAddMonoidHom fun e => ¬(e.map (· ∈ S)).IsDiag

omit [DecidableEq V] in
@[simp] theorem cutSize_singleton (S : Set V) (u v : V) :
    cutSize S {s(u, v)} = if u ∈ S ↔ v ∈ S then 0 else 1 := by
  simp [cutSize, ← Multiset.cons_zero, Multiset.countP_cons]

omit [DecidableEq V] in

theorem cutSize_mapEnds (f : V → V') (S : Set V') :
    cutSize S (mapEnds f m) = cutSize (f ⁻¹' S) m := by
  simp [cutSize, Sym2.map_map, Multiset.countP_eq_card_filter, Multiset.filter_map]

omit [DecidableEq V] in

theorem apply_le_of_chords {Φ Ψ : Multiset (Sym2 V) →+ ℕ}
    (le : ∀ u v, s(u, v) ∈ m → Φ {s(u, v)} ≤ Ψ {s(u, v)}) : Φ m ≤ Ψ m := by
  rw [← m.sum_map_singleton, map_multiset_sum, map_multiset_sum, m.map_map, m.map_map]
  exact Multiset.sum_map_le_sum_map _ _ (Sym2.ind le)

theorem cutSize_le_degree (v : V) : cutSize {v} m ≤ degree v m :=
  apply_le_of_chords (by simp; grind)

theorem IsNetwork.exists_eq_sum_mul [Fintype V] [Fintype S] {T : (V → List S) → ℤ}
    (h : IsNetwork m T) (hS : 2 ^ w ≤ card S) {v : V} (few : cutSize {v} m ≤ w) :
    ∃ (N : List S → S → ℤ) (U : _), IsNetwork m U ∧
      ∀ x, T x = ∑ s, N (x v) s * U (update x v [s]) := by
  obtain ⟨m', m₀, rfl, narrow⟩ :
      ∃ m' m₀, m = mapEnds (fun _ : Unit => v) m₀ + m' ∧ degree v m' ≤ w := by
    let m' := m.filter (· ≠ s(v, v))
    have loopless : cutSize {v} m = degree v m' :=
      (Multiset.countP_congr rfl (Sym2.ind (by simp; grind))).trans (m.countP_filter ..).symm
    refine ⟨m', .replicate (m.count s(v, v)) s((), ()), ?_, loopless.ge.trans few⟩
    simpa [Multiset.filter_eq'] using (m.filter_add_not (· = s(v, v))).symm
  obtain ⟨state, knows⟩ := exists_state hS narrow
  let see (u z) := if u = v then Sum.inl (state z) else .inr (bitsAt (endsOf m') u z)
  have coded : CodesBits (endsOf m') see := by grind [codesBits_bitsAt]
  have alone : Injective fun _ : Unit => v := injective_of_subsingleton _
  let View := S ⊕ (m' → Bool)
  obtain ⟨outer, N, T_eq⟩ : ∃ (outer : V → List S × View → Prop) (N : List S → S → ℤ), ∀ x, T x =
      ∑ z, if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0 := by
    obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
    obtain ⟨outer, N, -, rfl⟩ := (isNetwork_mapEnds_iff alone).1 placed
    exact ⟨outer, fun a s => N fun _ => (a, .inl s), by simp [see, comp_def, eq_comm]⟩
  let U (y : V → List S) : ℤ :=
    ∑ z, if y v = [state z] ∧ ∀ u ≠ v, outer u (y u, see u z) then 1 else 0
  have network : IsNetwork (mapEnds (fun _ => v) m₀ + m') U := by
    have test := isNetwork_ite (m := m₀) fun _ ((a, y) : List S × View) => a.map Sum.inl = [y]
    have placed := (isNetwork_mapEnds_iff alone).2 ⟨outer, _, test, rfl⟩
    exact (isNetwork_add_iff coded).2 ⟨_, placed, by simp [U, see, ← ite_and, and_comm]⟩
  refine ⟨N, U, network, fun x => ?_⟩
  have term (z) : (if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0) =
      ∑ s, N (x v) s * if s = state z ∧ ∀ u ≠ v, outer u (x u, see u z) then 1 else 0 := by
    simp [ite_and]
  simp +contextual only [T_eq, term, U, mul_sum, sum_comm (γ := S), update_self, update_of_ne,
    List.cons.injEq, and_true, ne_eq, not_false_eq_true]

end Merge

variable {P q w : ℕ}

def IsNonCrossing (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ u v u' v', u < v → v < u' → u' < v' → s(u, u') ∈ m → s(v, v') ∉ m

namespace IsNonCrossing
variable {m : Multiset (Sym2 (Fin (P + 1)))} (planar : IsNonCrossing m)
include planar

protected theorem mapEnds {f : Fin (P + 1) → Fin P} (hf : Monotone f) :
    IsNonCrossing (mapEnds f m) := by
  have lift {u v} (mem : s(u, v) ∈ mapEnds f m) :
      ∃ a b, s(a, b) ∈ m ∧ f a = u ∧ f b = v := by
    obtain ⟨⟨a, b⟩, mem, eq⟩ := Multiset.mem_map.1 mem
    grind [Sym2.eq_swap, Sym2.map_mk]
  intro u v u' v' _ _ _ mem mem'
  obtain ⟨a, a', first, rfl, rfl⟩ := lift mem
  obtain ⟨b, b', second, rfl, rfl⟩ := lift mem'
  refine planar a b a' b' ?_ ?_ ?_ first second <;> exact hf.reflect_lt ‹_›

theorem exists_ear (hP : 2 ≤ P) : ∃ i j : Fin P, i.succ = j.castSucc ∧
    ∀ v, s(i.succ, v) ∈ m → v ∈ Set.Icc i.castSucc j.succ := by
  let length : Fin (P + 1) × Fin (P + 1) → ℕ := fun (a, b) => b - a
  let long := {e | 2 ≤ length e ∧ (s(e.1, e.2) ∈ m ∨ e = (0, .last P))}
  obtain ⟨⟨a, b⟩, chord, least⟩ : ∃ e ∈ long, ∀ e' ∈ long, length e ≤ length e' :=
    long.exists_min_image length long.toFinite ⟨(0, .last P), hP, .inr rfl⟩
  let i : Fin P := ⟨a, by grind⟩
  refine ⟨i, ⟨a + 1, by grind⟩, rfl, fun v mem => ?_⟩
  have left : a ≤ v := by grind [planar v a i.succ b, Sym2.eq_swap]
  have right : v ≤ b := by grind [planar a i.succ b v]
  have short : v.1 ≤ a + 2 := by grind [least (i.succ, v)]
  exact ⟨left, short⟩

theorem exists_cutSize_pair_le (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, cutSize {j.castSucc, j.succ} m ≤ w := by
  obtain ⟨i, j, middle, ear⟩ := planar.exists_ear hP
  have count : (cutSize {i.castSucc, i.succ} + cutSize {j.castSucc, j.succ} :) m ≤
      (cutSize {i.castSucc} + cutSize {j.succ} :) m := apply_le_of_chords fun a b mem => by
    simp
    grind [ear a, ear b, Sym2.eq_swap]
  grind [AddMonoidHom.add_apply, few i.castSucc, few j.succ]

theorem exists_merge (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, ∀ v, cutSize {v} (mapEnds j.predAbove m) ≤ w := by
  obtain ⟨j, pair⟩ := planar.exists_cutSize_pair_le hP few
  refine ⟨j, fun v => ?_⟩
  have fibre : j.predAbove ⁻¹' {v} =
      if v = j then {j.castSucc, j.succ} else {j.succ.succAbove v} := by
    grind [Fin.val_predAbove, Fin.succAbove]
  rw [cutSize_mapEnds, fibre]
  split_ifs
  · exact pair
  · exact few _

end IsNonCrossing

theorem IsNetwork.isPlanarContraction_of_isNonCrossing {D : Type} [Fintype D]
    {m : Multiset (Sym2 (Fin P))} {T : (Fin P → Option D) → ℤ} (h : IsNetwork m T)
    (planar : IsNonCrossing m) (few : ∀ v, cutSize {v} m ≤ w) (hD : 2 ^ w ≤ card D)
    (hq : q ∈ Set.Ioc 0 P) : IsPlanarContraction .univ q q (T ∘ legInputs P) := by
  change IsPlanarContraction _ q q ((fun x : List D => T (x[·.1]?)) ∘ .ofFn)
  induction P generalizing q with | zero => simp at hq | succ P ih =>
  obtain ⟨q_pos, q_le⟩ := hq
  obtain hP | hP := lt_or_ge P 2
  · exact (IsPlanarContraction.single (by omega) fun _ => Set.mem_univ _).mono q_pos
  obtain ⟨j, few⟩ := planar.exists_merge hP few
  let read (y : Fin P → List D) (v : Fin (P + 1)) : Option D :=
    if v = j.succ then (y (j.predAbove v))[1]? else (y (j.predAbove v))[0]?
  have merged : IsNetwork (mapEnds j.predAbove m) fun y => T (read y) :=
    h.merge j.predAbove fun v a => if v = j.succ then a[1]? else a[0]?
  have tree {U} (network : IsNetwork (mapEnds j.predAbove m) U) {q} (hq : q ∈ Set.Ioc 0 P) :
      IsPlanarContraction .univ q q ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) :=
    ih (network.comp fun _ => Option.toList) (planar.mapEnds j.predAbove_right_monotone) few hq
  obtain short | long := le_or_gt q (j + 1)
  ·
    have same (x : List D) (hx : x.length = q) : (x[·.1]?) = read (x[·.1]?.toList) :=
      funext <| by grind [Fin.val_predAbove]
    convert tree merged ⟨q_pos, by omega⟩ using 1
    exact funext fun x => congrArg T (same _ List.length_ofFn)
  ·
    obtain ⟨l, rfl⟩ : ∃ l, q = j + 2 + l := ⟨q - (j + 2), by omega⟩
    obtain ⟨N, U, network,
        factor : ∀ y, T (read y) = ∑ d, N (y j) d * U (update y j [d])⟩ :=
      merged.exists_eq_sum_mul hD (few j)
    have joined (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) = ∑ d, N a d * U ((x ++ d :: z)[·.1]?.toList) := by
      let y := update (fun v : Fin P => (x ++ a.tail ++ z)[v.1]?.toList) j a
      have before : ((x ++ a ++ z)[·.1]?) = read y := funext <| by grind [Fin.val_predAbove]
      have pair : y j = a := update_self ..
      have after (d) : update y j [d] = ((x ++ d :: z)[·.1]?.toList) := funext <| by grind
      simp only [before, factor, pair, after]
    have rest : IsPlanarContraction .univ (j + 1 + l) (j + 1 + l)
        ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) := tree network ⟨by omega, by omega⟩
    let table (a d : List D) := (d.map (N a)).sum
    have vertex (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) =
          ∑ d : Fin 1 → D, table a (.ofFn d) * U ((x ++ .ofFn d ++ z)[·.1]?.toList) := by
      simp only [joined x a z hx ha]
      simp [← (Equiv.funUnique (Fin 1) D).symm.sum_comp, table]
    exact (rest.step (by omega) (by simp) fun x a z hx ha _ => vertex x a z hx ha).mono (by omega)

end PlaneNet
