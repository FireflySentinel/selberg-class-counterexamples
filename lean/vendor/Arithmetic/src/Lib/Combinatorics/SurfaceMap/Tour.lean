module

public import Lib.Combinatorics.SurfaceMap.Contraction
public import Lib.Combinatorics.SurfaceMap.Run

@[expose] public section

open Classical

namespace PlaneNet

variable {E : Type} {e : ℕ} {ν : Dart (Fin (e + 1) ⊕ E) → ℕ × ℕ} {a d : Dart (Fin (e + 1) ⊕ E)}
  {w x y : List (Dart (Fin (e + 1) ⊕ E))} {k : Multiset (List (Dart (Fin (e + 1) ⊕ E)))}
  {p r : ℕ × ℕ} {t : List (Dart (Fin (e + 1) ⊕ E))}

def certifiedState (c : Dart E → ℕ × ℕ) : Dart (Fin (e + 1) ⊕ E) → ℕ × ℕ
  | (.inl i, b) => (if b then e - i else e - i + 1, 0)
  | (.inr a, b) => c (a, b)

variable (ν) in

abbrev HasLegStates : Prop := ∀ i b, ν (.inl i, b) = certifiedState (E := E) 0 (.inl i, b)

theorem HasLegStates.isStack (legs : HasLegStates ν) : IsStack ν (e + 1) (legDarts E (e + 1)) :=
  isStack_ofFn fun i => by simp [IsClosing, legs i, certifiedState, Dart.flip]

@[simp] theorem excess_legDarts_inr (a b) :
    excess Dart.flip (.ofList (legDarts E (e + 1))) (.inr a, b) = 0 := by
  simp [excess_flip, legDarts, Dart.flip, -List.ofFn_succ]

variable (ν w k r t) in

@[mk_iff] structure IsCertified : Prop where
  legs : HasLegStates ν
  run : IsRun ν (e + 1, 0) w r
  last : IsStack ν r.1 t
  entered : ∀ m ∈ k, HasEntry ν m
  pair : InnerDartsPairUp ((w ++ t) ::ₘ k)

namespace IsCertified
section
variable (h : IsCertified ν w k r t)
include h

theorem leg_or_flip_mem (mem : a ∈ dartsOf ((w ++ t) ::ₘ k)) (partner : ¬IsClosing ν a.flip) :
    a ∈ legDarts E (e + 1) ∨ a.flip ∈ w ∨ a.flip ∈ dartsOf k := by
  obtain ⟨i | a, b⟩ := a
  ·
    cases b
    · exact .inl (List.mem_ofFn.2 ⟨i, rfl⟩)
    · exact absurd (List.mem_ofFn.2 ⟨i, rfl⟩) (h.legs.isStack.notMem partner)
  ·
    rw [← Multiset.count_pos, ← excess_flip_eq_zero.1 (h.pair a b), Multiset.count_pos] at mem
    exact .inr (by simpa [h.last.notMem partner, -Multiset.mem_bind] using mem)

theorem exists_mem_time_le (ne : k ≠ 0) : ∃ d ∈ w, ∀ a ∈ dartsOf k,
    time (ν a) ≤ time (ν d.flip) ∧ time (ν a.flip) < time (ν d.flip) := by
  choose! entry mem own late using fun m hm => (h.entered m hm).exists_latest
  obtain ⟨m, hm, latest⟩ := k.exists_max_image (time <| ν <| entry ·) ne
  set d := entry m
  have earlier : ∀ a ∈ dartsOf k, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
    intro a ha
    obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 ha
    grw [← latest l hl]
    exact late l hl a there
  have near : d ∈ dartsOf k := Multiset.mem_bind.2 ⟨m, hm, mem m hm⟩
  obtain leg | root | far := h.leg_or_flip_mem (mem_dartsOf_cons.2 (.inr near))
    (by grind [earlier d near, d.flip_flip])
  · exact absurd leg (h.legs.isStack.notMem (own m hm))
  · exact ⟨d.flip, root, by rwa [d.flip_flip]⟩
  · simpa [d.flip_flip] using earlier _ far

theorem time_le (mem : a ∈ dartsOf ((w ++ t) ::ₘ k)) : ∀ b, time (ν (a.1, b)) ≤ time r := by
  suffices time (ν a) ≤ time r ∧ time (ν a.flip) ≤ time r from (Bool.forall_bool' a.2).2 this
  obtain (mem | mem) | mem : (a ∈ w ∨ a ∈ t) ∨ a ∈ dartsOf k := by
    simpa [-Multiset.mem_bind] using mem
  ·
    exact h.run.time_le mem
  ·
    obtain ⟨closing : ν a = (time (ν a.flip) + 1, 0), face : (ν a).1 ≤ r.1⟩ :=
      h.last.isClosing_and_le a mem
    grind
  ·
    obtain ⟨c, root, later⟩ := h.exists_mem_time_le fun eq => by simp [eq] at mem
    grw [← (h.run.time_le root).2]
    exact (later a mem).imp_right le_of_lt

theorem edge_ne_of_time_lt (late : time r < time (ν d.flip)) :
    ∀ a ∈ dartsOf ((w ++ t) ::ₘ k), a.1 ≠ d.1 :=
  fun _ mem edge => late.not_ge (by simpa only [edge] using! h.time_le mem !d.2)

end

theorem exists_eq_cons_of_time_lt (h : IsCertified ν (w ++ x) k r t) (run : IsRun ν (e + 1, 0) w p)
    (late : time p < r.1) : ∃ a s, t = a :: s ∧ a.flip ∈ dartsOf (x ::ₘ k) := by
  obtain _ | ⟨a, s⟩ := t
  · cases late.trans_eq h.last
  obtain ⟨closing, face, -⟩ := h.last
  have inner : a ∉ legDarts E (e + 1) := fun leg => late.not_ge <|
    calc r.1 = (ν a).1 := face.symm
      _ ≤ e + 1 := (h.legs.isStack.isClosing_and_le a leg).2
      _ ≤ _ := run.le
  have root : a.flip ∉ w := fun mem => late.not_ge <|
    calc r.1 ≤ time (ν a.flip.flip) := by simp [← face, a.flip_flip]
      _ ≤ _ := (run.time_le mem).2
  have far := h.leg_or_flip_mem (a := a) (by simp) closing.not_flip
  exact ⟨a, s, rfl, by simpa [inner, root, -Multiset.mem_bind] using far⟩

variable (h : IsCertified ν (w ++ [d]) k r t)
include h

theorem exists_stack_eq_cons (opens : IsClosing ν d.flip) : ∃ s, t = d.flip :: s := by
  obtain ⟨run, -, rfl⟩ := h.run.of_concat (·.not_flip opens)
  have new : time (ν d) < (ν d.flip).1 := by grind [d.flip_flip]
  obtain ⟨b, s, rfl, far⟩ := h.exists_eq_cons_of_time_lt run new
  obtain rfl | far : b.flip = d ∨ b.flip ∈ dartsOf k := by simpa [-Multiset.mem_bind] using far
  · exact ⟨s, by rw [b.flip_flip]⟩
  have last : ν b.flip.flip = ν d.flip := by grind [h.last, IsStack, b.flip_flip]
  obtain ⟨c, root, later⟩ := h.exists_mem_time_le fun eq => by simp [eq] at far
  exact absurd ((later _ far).2.trans_le (h.run.time_le root).2) (by simp [last])

theorem flip_mem_dartsOf (jumps : ¬IsClosing ν d) (skips : ¬IsClosing ν d.flip) :
    d.flip ∈ dartsOf k := by
  obtain leg | near | far := h.leg_or_flip_mem (a := d) (by simp) skips
  · exact absurd leg (h.legs.isStack.notMem jumps)
  ·
    grind [h.run.isClosing_or_lt near, h.run.of_concat jumps, d.flip_flip]
  · exact far

end IsCertified

theorem isCertified_nil : IsCertified ν [] k r t ↔
    k = 0 ∧ t = legDarts E (e + 1) ∧ r = (e + 1, 0) ∧ HasLegStates ν := by
  refine ⟨fun h => ?_, ?_⟩
  ·
    obtain rfl : k = 0 := by_contra fun ne => by simpa using h.exists_mem_time_le ne
    obtain rfl := isRun_nil.1 h.run
    have legs : t ⊆ legDarts E (e + 1) := fun a mem => by
      simpa using h.leg_or_flip_mem (a := a) (by simpa) (h.last.isClosing_and_le a mem).1.not_flip
    have faces : ∀ a ∈ legDarts E (e + 1), ∀ b ∈ legDarts E (e + 1), (ν a).1 = (ν b).1 → a = b := by
      simp only [legDarts, List.forall_mem_ofFn_iff, h.legs _, certifiedState]
      grind
    exact ⟨rfl, h.last.eq_of_face_injective h.legs.isStack fun a mem => faces a (legs mem), rfl,
      h.legs⟩
  · rintro ⟨rfl, rfl, rfl, legs⟩
    exact ⟨legs, .nil, legs.isStack, by simp, by simp [InnerDartsPairUp]⟩

theorem isCertified_closes : IsCertified ν (w ++ [d]) k r t ∧ IsClosing ν d ↔
    ∃ p, IsCertified ν w k p (d :: t) ∧ r = ν d.flip + (0, p.2 + 2) := by
  simp only [isCertified_iff, IsStack, ← w.append_cons]
  constructor
  · rintro ⟨⟨legs, whole, last, others⟩, closes⟩
    obtain ⟨p, run, face, rfl⟩ := (isRun_concat_of_isClosing closes).1 whole
    exact ⟨p, ⟨legs, run, ⟨closes, face, last⟩, others⟩, rfl⟩
  · rintro ⟨p, ⟨legs, run, ⟨closes, face, last⟩, others⟩, rfl⟩
    exact ⟨⟨legs, (isRun_concat_of_isClosing closes).2 ⟨p, run, face, rfl⟩, last, others⟩, closes⟩

theorem isCertified_opens : IsCertified ν (w ++ [d]) k r (d.flip :: t) ↔
    IsCertified ν w k (ν d) t ∧ ν d.flip = (time (ν d) + 1, 0) ∧ r = ν d.flip := by
  simp only [isCertified_iff, IsStack, ← w.append_cons, InnerDartsPairUp, dartsOf_loop,
    excess_cons_cons_flip, IsClosing, d.flip_flip]
  constructor
  · rintro ⟨legs, whole, ⟨new, -, last⟩, others⟩
    obtain ⟨run, -, rfl⟩ := whole.of_concat (by grind)
    exact ⟨⟨legs, run, last, others⟩, new, rfl⟩
  · rintro ⟨⟨legs, run, last, others⟩, new, rfl⟩
    exact ⟨legs, run.append_iff.2 (.jumps (by simp [new, time]) .nil), ⟨new, rfl, last⟩, others⟩

theorem isCertified_enters : IsCertified ν (w ++ [d]) ((x ++ d.flip :: y) ::ₘ k) r t ∧
    ¬IsClosing ν d ∧ ¬IsClosing ν d.flip ↔ ∃ p, IsCertified ν (w ++ (y ++ x)) k p t ∧
      IsRun ν (e + 1, 0) w (ν d) ∧ ν d.flip = p + (0, 2) ∧ p.1 ≤ time (ν d) ∧ r = ν d.flip := by
  have pairs : InnerDartsPairUp ((w ++ [d] ++ t) ::ₘ (x ++ d.flip :: y) ::ₘ k) ↔
      InnerDartsPairUp ((w ++ (y ++ x) ++ t) ::ₘ k) := by
    simp only [InnerDartsPairUp, ← w.append_cons, dartsOf_contract, excess_cons_cons_flip]
  constructor
  · rintro ⟨h, jumps, skips⟩
    obtain ⟨run, early, rfl⟩ := h.run.of_concat jumps
    obtain ⟨⟨x', c, y', p, eq, inside, exit, old⟩, entered⟩ := Multiset.forall_mem_cons.1 h.entered
    have other : d.flip ∉ y' ++ x' := fun mem => by grind [inside.isClosing_or_lt mem, d.flip_flip]
    rw [List.mem_append, not_or] at other
    obtain ⟨rfl, rfl, rfl⟩ := (List.append_cons_inj_of_notMem other.2 other.1).1 eq.symm
    rw [d.flip_flip] at inside old
    have last : IsStack ν p.1 t := by simpa [exit] using h.last
    exact ⟨p, ⟨h.legs, run.append_iff.2 inside, last, entered, pairs.1 h.pair⟩, run, exit, old, rfl⟩
  · rintro ⟨p, h, run, exit, old, rfl⟩
    have inside : IsRun ν (ν d) (y ++ x) p := run.append_iff.1 h.run
    have entry : HasEntry ν (x ++ d.flip :: y) := ⟨x, _, y, p, rfl, by simp [d.flip_flip, *]⟩
    have late : time (ν d) + 2 ≤ time (ν d.flip) := by
      simpa [exit, time, ← add_assoc] using inside.le
    exact ⟨⟨h.legs, run.append_iff.2 (.jumps (by lia) .nil), by simpa [exit] using h.last,
      Multiset.forall_mem_cons.2 ⟨entry, h.entered⟩, pairs.2 h.pair⟩, by grind [d.flip_flip]⟩

theorem IsCertified.isDisc_and_notMem (h : IsCertified ν w k r t) :
    IsDisc ((w ++ t) ::ₘ k) ∧ ∀ a ∈ t, a.flip ∉ dartsOf k := by
  induction k using Multiset.strongInductionOn generalizing w r t with | _ k fewer
  induction w using List.reverseRecOn generalizing r t with
  | nil =>
    obtain ⟨rfl, rfl, -⟩ := isCertified_nil.1 h
    exact ⟨isDisc_legDarts, by simp⟩
  | append_singleton w d ih => ?_
  rw [← List.append_cons]
  by_cases closes : IsClosing ν d
  ·
    obtain ⟨p, before, -⟩ := isCertified_closes.1 ⟨h, closes⟩
    exact (ih before).imp_right fun apart a mem => apart a (.tail _ mem)
  obtain ⟨run, early, -⟩ := h.run.of_concat closes
  by_cases opens : IsClosing ν d.flip
  ·
    obtain ⟨s, rfl⟩ := h.exists_stack_eq_cons opens
    obtain ⟨before, -⟩ := isCertified_opens.1 h
    obtain ⟨planar, apart⟩ := ih before
    have absent := before.edge_ne_of_time_lt early
    exact ⟨isMapOfGenus_loop.2 ⟨planar, absent⟩, List.forall_mem_cons.2
      ⟨fun far => absent _ (mem_dartsOf_cons.2 (.inr far)) rfl, apart⟩⟩
  obtain ⟨x, y, k, rfl⟩ := exists_eq_append_cons (h.flip_mem_dartsOf closes opens)
  obtain ⟨p, before, -, exit, old, -⟩ := isCertified_enters.1 ⟨h, closes, opens⟩
  obtain ⟨planar, apart⟩ := fewer k (k.lt_cons_self _) before
  have absent := before.edge_ne_of_time_lt (d := d) (by simp [exit, time])
  refine ⟨isMapOfGenus_contract.2 ⟨planar, absent⟩, fun a mem => ?_⟩
  obtain ⟨closing, face⟩ := before.last.isClosing_and_le a mem
  have opened : time (ν a.flip) < time (ν d) := by grind
  have outside : a.flip ∉ y ++ x := fun far => opened.not_ge
    (((run.append_iff.1 before.run).isClosing_or_lt far).resolve_left closing.not_flip).1
  grind [apart a mem, mem_dartsOf_cons]

theorem IsCertified.not_isClosing (h : IsCertified ν (w ++ [d]) k r t)
    (far : d.flip ∈ dartsOf k) : ¬IsClosing ν d ∧ ¬IsClosing ν d.flip := by
  refine ⟨fun closes => ?_, fun opens => ?_⟩
  · obtain ⟨p, before, -⟩ := isCertified_closes.1 ⟨h, closes⟩
    exact before.isDisc_and_notMem.2 d (.head _) far
  · obtain ⟨s, rfl⟩ := h.exists_stack_eq_cons opens
    obtain ⟨m, hm, there⟩ := Multiset.mem_bind.1 far
    exact (nodup_dartsOf_cons.1 h.isDisc_and_notMem.1.nodup).2.2 _ (by simp) m hm there

variable (w k t) in

def HasUniqueCertificate : Prop :=
  ∃ μ p, time p = (dartsOf (w ::ₘ k)).card + e + 1 ∧
    ∀ ν r, IsCertified ν w k r t ↔ r = p ∧ AgreeOn (dartsOf ((w ++ t) ::ₘ k)) ν μ

namespace HasUniqueCertificate

theorem nil : HasUniqueCertificate [] 0 (legDarts E (e + 1)) :=
  ⟨certifiedState 0, (e + 1, 0), by simp, by
    simp [isCertified_nil, AgreeOn, legDarts, HasLegStates, -List.ofFn_succ]⟩

theorem concat_of_closes (h : HasUniqueCertificate w k (d :: t)) (near : d.flip ∉ dartsOf k)
    (top : ¬∃ s, t = d.flip :: s) : HasUniqueCertificate (w ++ [d]) k t := by
  obtain ⟨μ, p, size, unique⟩ := h
  obtain ⟨closing, face, -⟩ := ((unique μ p).2 (by simp [AgreeOn])).last
  let p' := μ d.flip + (0, p.2 + 2)
  have tick : time p' = time p + 1 := by grind [Prod.fst_add, Prod.snd_add]
  refine ⟨μ, p', by simp +arith [tick, size], fun ν r => ?_⟩
  have closes (h : IsCertified ν (w ++ [d]) k r t) : IsClosing ν d :=
    by_contra fun jumps => near (h.flip_mem_dartsOf jumps (mt h.exists_stack_eq_cons top))
  rw [← List.append_cons]
  calc IsCertified ν (w ++ [d]) k r t
    _ ↔ ∃ p, IsCertified ν w k p (d :: t) ∧ r = ν d.flip + (0, p.2 + 2) := by
        rw [← isCertified_closes, and_iff_left_of_imp closes]
    _ ↔ r = ν d.flip + (0, p.2 + 2) ∧ AgreeOn (dartsOf ((w ++ d :: t) ::ₘ k)) ν μ := by
        simp only [unique, and_assoc, exists_eq_left, and_comm]
    _ ↔ _ := and_congr_left fun same => by rw [show ν d.flip = μ d.flip from same d (by simp) _]

theorem concat_of_opens (h : HasUniqueCertificate w k t)
    (absent : ∀ a ∈ dartsOf ((w ++ t) ::ₘ k), a.1 ≠ d.1) :
    HasUniqueCertificate (w ++ [d]) k (d.flip :: t) := by
  obtain ⟨μ, p, size, unique⟩ := h
  obtain ⟨μ', agree⟩ := exists_agreeOn_cons_iff absent μ p (time p + 1, 0)
  refine ⟨μ', (time p + 1, 0), by simp +arith [size], fun ν r => ?_⟩
  rw [← List.append_cons, dartsOf_loop, agree]
  calc
    _ ↔ (ν d = p ∧ AgreeOn _ ν μ) ∧ ν d.flip = (time (ν d) + 1, 0) ∧ r = ν d.flip := by
        rw [isCertified_opens, unique]
    _ ↔ _ := by grind

theorem concat_of_enters (h : HasUniqueCertificate (w ++ (y ++ x)) k t)
    (absent : ∀ a ∈ dartsOf ((w ++ (y ++ x) ++ t) ::ₘ k), a.1 ≠ d.1)
    (fresh : ∀ a ∈ t, a.flip ∉ dartsOf ((x ++ d.flip :: y) ::ₘ k)) :
    HasUniqueCertificate (w ++ [d]) ((x ++ d.flip :: y) ::ₘ k) t := by
  obtain ⟨μ, p, size, unique⟩ := h
  have certified := (unique μ p).2 (by simp [AgreeOn])
  obtain ⟨o, run, -⟩ := isRun_append.1 certified.run
  have old : p.1 ≤ time o := not_lt.1 fun late => by
    obtain ⟨a, s, rfl, far⟩ := certified.exists_eq_cons_of_time_lt run late
    grind [fresh a, mem_dartsOf_cons]
  have tick : time (p + (0, 2)) = time p + 2 := (add_assoc ..).symm
  obtain ⟨μ', agree⟩ := exists_agreeOn_cons_iff absent μ o (p + (0, 2))
  refine ⟨μ', p + (0, 2), by simp +arith [tick, size], fun ν r => ?_⟩
  rw [← List.append_cons, dartsOf_contract, agree]
  set D := dartsOf ((w ++ (y ++ x) ++ t) ::ₘ k)
  show _ ↔ r = p + (0, 2) ∧ ν d = o ∧ ν d.flip = p + (0, 2) ∧ AgreeOn D ν μ
  have reaches (same : AgreeOn D ν μ) : IsRun ν (e + 1, 0) w (ν d) ↔ o = ν d := by
    rw [isRun_congr fun a (mem : a ∈ w) => same a (by simp [D, mem]), ← w.append_nil,
      run.append_iff, isRun_nil]
  constructor
  ·
    intro h
    obtain ⟨p', before, start, exit, -, rfl⟩ := isCertified_enters.1 ⟨h, h.not_isClosing (by simp)⟩
    obtain ⟨rfl, same⟩ : p' = p ∧ AgreeOn D ν μ := (unique ..).1 before
    exact ⟨exit, ((reaches same).1 start).symm, exit, same⟩
  ·
    rintro ⟨rfl, rfl, exit, same⟩
    have before : IsCertified ν (w ++ (y ++ x)) k p t := (unique ..).2 ⟨rfl, same⟩
    exact (isCertified_enters.2 ⟨p, before, (reaches same).2 rfl, exit, old, exit.symm⟩).1

theorem exists_time_le (h : HasUniqueCertificate w k t) :
    ∃ c p, (∀ d, time (c d) ≤ (dartsOf (w ::ₘ k)).card + e + 1) ∧ ∀ ν r, IsCertified ν w k r t ↔
      r = p ∧ AgreeOn (dartsOf ((w ++ t) ::ₘ k)) ν (certifiedState c) := by
  obtain ⟨μ, p, size, unique⟩ := h
  have certified := (unique μ p).2 (by simp [AgreeOn])
  let c := fun (a, b) => if time (μ (.inr a, b)) ≤ time p then μ (.inr a, b) else (0, 0)
  have small (d) : time (c d) ≤ time p := by grind
  have kept : AgreeOn (dartsOf ((w ++ t) ::ₘ k)) (certifiedState c) μ := by
    rintro ⟨i | a, _⟩ mem b
    · exact (certified.legs i b).symm
    · exact ite_eq_left (certified.time_le mem b)
  refine ⟨c, p, size ▸ small, fun ν r => (unique ν r).trans (and_congr_right' ?_)⟩
  exact forall₂_congr fun a mem => by simp only [kept a mem]

end HasUniqueCertificate

theorem IsMapOfGenus.hasUniqueCertificate (planar : IsDisc (((.inl 0, false) :: w ++ t) ::ₘ k))
    (reduced : FreeGroup.IsReduced t) (fresh : ∀ a ∈ t, a.flip ∉ dartsOf k)
    (connected : ∀ S ≤ k, InnerDartsPairUp S → S = 0) :
    HasUniqueCertificate ((.inl 0, false) :: w) k t := by
  induction k using Multiset.strongInductionOn generalizing w t with | _ k fewer
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    obtain rfl : k = 0 := connected k le_rfl fun a b => by
      have total := congrFun planar.genusLE.excess_eq (.inr a, b)
      rw [excess_legDarts_inr, excess_flip] at total
      simp only [excess_flip, Multiset.cons_bind, Multiset.count_add, Multiset.coe_count] at total ⊢
      push_cast at total ⊢
      have D : dartsOf k = k.bind Multiset.ofList := rfl
      rw [D]
      have h1 : (Sum.inr a, b) ∈ t →
          Multiset.count (Dart.flip (Sum.inr a, b)) (k.bind Multiset.ofList) = 0 :=
        fun h => Multiset.count_eq_zero.2 (D ▸ fresh _ h)
      have h2 : (Sum.inr a, !b) ∈ t → Multiset.count (Sum.inr a, b) (k.bind Multiset.ofList) = 0 :=
        fun h => Multiset.count_eq_zero.2 (by simpa [Dart.flip, D] using fresh _ h)
      have l1 : (Sum.inr a, b) ∉ t → Multiset.count (Sum.inr a, b)
          (Multiset.ofList ([(Sum.inl 0, false)] ++ t)) = 0 :=
        fun h => Multiset.count_eq_zero.2 (by simp [h])
      have l2 : (Sum.inr a, !b) ∉ t → Multiset.count (Dart.flip (Sum.inr a, b))
          (Multiset.ofList ([(Sum.inl 0, false)] ++ t)) = 0 :=
        fun h => Multiset.count_eq_zero.2 (by simp [Dart.flip, h])
      simp only [Multiset.coe_count] at l1 l2
      by_cases m1 : (Sum.inr a, b) ∈ t <;> by_cases m2 : (Sum.inr a, !b) ∈ t
      · have := h1 m1; have := h2 m2; linarith
      · have := h1 m1; have := l2 m2; linarith
      · have := l1 m1; have := h2 m2; linarith
      · have := l1 m1; have := l2 m2; linarith
    have legs : (.inl 0, false) :: t = legDarts E (e + 1) := by
      simp only [IsDisc, legDarts, List.ofFn_succ] at planar ⊢
      rw [planar.eq_of_isReduced (l := t) reduced]
    have start : HasUniqueCertificate [] 0 ((.inl 0, false) :: t) := legs ▸ .nil
    exact start.concat_of_closes (by simp) fun ⟨s, eq⟩ =>
      planar.flip_notMem (a := (.inl 0, false)) (by simp [legDarts]) (by simp [eq])
  | append_singleton w d ih => ?_
  rw [← List.cons_append, ← List.append_cons] at planar
  by_cases far : d.flip ∈ dartsOf k
  ·
    obtain ⟨x, y, k, rfl⟩ := exists_eq_append_cons far
    obtain ⟨smaller, absent⟩ := isMapOfGenus_contract.1 planar
    have before : HasUniqueCertificate ((.inl 0, false) :: w ++ (y ++ x)) k t :=
      fewer k (k.lt_cons_self _) smaller reduced
        (fun a mem near => fresh a mem (mem_dartsOf_cons.2 (.inr near)))
        fun S le => connected S (le.trans (k.le_cons_self _))
    exact before.concat_of_enters absent fresh
  by_cases top : ∃ s, t = d.flip :: s
  ·
    obtain ⟨s, rfl⟩ := top
    obtain ⟨smaller, absent⟩ := isMapOfGenus_loop.1 planar
    exact (ih smaller reduced.tail (List.forall_mem_cons.1 fresh).2).concat_of_opens absent
  ·
    have longer : FreeGroup.IsReduced (d :: t) := reduced.cons fun b hb edge => by
      obtain rfl | rfl := Dart.eq_or_eq_flip edge.symm
      exacts [rfl, absurd (List.head?_eq_some_iff.1 hb) top]
    exact (ih planar longer (List.forall_mem_cons.2 ⟨far, fresh⟩)).concat_of_closes far top

end PlaneNet
