module

public import Lib.Combinatorics.SurfaceMap.Basic

@[expose] public section

open Classical

namespace PlaneNet

variable {E : Type}

abbrev time (q : ℕ × ℕ) : ℕ := q.1 + q.2

variable (ν : Dart E → ℕ × ℕ)

abbrev IsClosing (d : Dart E) : Prop := ν d = (time (ν d.flip) + 1, 0)

inductive IsRun : ℕ × ℕ → List (Dart E) → ℕ × ℕ → Prop

  | nil {q} : IsRun q [] q
  | jumps {d l r} : time (ν d) < time (ν d.flip) → IsRun (ν d.flip) l r → IsRun (ν d) (d :: l) r
  | closes {d l r n} : IsClosing ν d → IsRun (ν d.flip + (0, n + 2)) l r →
      IsRun ((ν d).1, n) (d :: l) r

def IsStack : ℕ → List (Dart E) → Prop
  | f, [] => f = 0
  | f, d :: s => IsClosing ν d ∧ (ν d).1 = f ∧ IsStack (ν d.flip).1 s

def HasEntry (m : List (Dart E)) : Prop := ∃ x d y p, m = x ++ d :: y ∧
  IsRun ν (ν d.flip) (y ++ x) p ∧ ν d = p + (0, 2) ∧ p.1 ≤ time (ν d.flip)

def AgreeOn (D : Multiset (Dart E)) (ν μ : Dart E → ℕ × ℕ) : Prop :=
  ∀ a ∈ D, ∀ b, ν (a.1, b) = μ (a.1, b)

variable {ν} {q r r' : ℕ × ℕ} {ν' : Dart E → ℕ × ℕ} {l w s t : List (Dart E)} {d : Dart E} {f : ℕ}

@[simp] theorem isRun_nil : IsRun ν q [] r ↔ q = r := by grind [cases IsRun, intro IsRun]

theorem isRun_map {E' : Type} {f : Dart E' → Dart E} (comm : f.Semiconj Dart.flip Dart.flip) {l} :
    IsRun ν q (l.map f) r ↔ IsRun (ν ∘ f) q l r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun, comm _]

theorem isRun_congr (same : AgreeOn w ν' ν) : IsRun ν' q w r ↔ IsRun ν q w r := by
  replace same (d) (mem : d ∈ w) : ν' d = ν d ∧ ν' d.flip = ν d.flip := ⟨same d mem _, same d mem _⟩
  induction w generalizing q <;> grind [cases IsRun, intro IsRun]

theorem exists_agreeOn_cons_iff {D} (absent : ∀ a ∈ D, a.1 ≠ d.1) (μ p r) : ∃ μ',
    ∀ ν, AgreeOn (d ::ₘ d.flip ::ₘ D) ν μ' ↔ ν d = p ∧ ν d.flip = r ∧ AgreeOn D ν μ := by
  refine ⟨fun a => if a.1 = d.1 then if a.2 = d.2 then p else r else μ a, fun ν => ?_⟩
  simp +contextual [AgreeOn, Dart.flip, absent, Bool.forall_bool' d.2, and_assoc, -Prod.forall,
    -Bool.forall_bool]

theorem isRun_append : IsRun ν q (l ++ w) r ↔ ∃ p, IsRun ν q l p ∧ IsRun ν p w r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun]

theorem isRun_concat_of_isClosing (closes : IsClosing ν d) : IsRun ν q (w ++ [d]) r ↔
    ∃ p, IsRun ν q w p ∧ (ν d).1 = p.1 ∧ r = ν d.flip + (0, p.2 + 2) := by
  rw [isRun_append]
  grind [cases IsRun, intro IsRun]

theorem IsRun.of_concat (h : IsRun ν q (w ++ [d]) r) (jumps : ¬IsClosing ν d) :
    IsRun ν q w (ν d) ∧ time (ν d) < time (ν d.flip) ∧ r = ν d.flip := by
  grind [isRun_append.1 h, cases IsRun]

namespace IsRun
variable (h : IsRun ν q w r)
include h

theorem le : time q ≤ time r := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]

theorem time_le (mem : d ∈ w) : time (ν d) ≤ time r ∧ time (ν d.flip) ≤ time r := by
  induction h <;> grind [→ IsRun.le, Prod.fst_add, Prod.snd_add]

theorem isClosing_or_lt (mem : d ∈ w) :
    IsClosing ν d ∨ time q ≤ time (ν d) ∧ time (ν d) < time (ν d.flip) := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]

theorem append_iff : IsRun ν q (w ++ l) r' ↔ IsRun ν r l r' := by
  induction h <;> grind [cases IsRun, intro IsRun]

end IsRun

theorem HasEntry.exists_latest (h : HasEntry ν l) : ∃ d ∈ l, ¬IsClosing ν d ∧
    ∀ a ∈ l, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
  obtain ⟨x, d, y, p, rfl, run, exit, -⟩ := h
  refine ⟨d, by simp, by simp [exit, Prod.ext_iff], fun a mem => ?_⟩
  have late : time p < time (ν d) := by simp [exit, time]
  obtain rfl | inside : a = d ∨ a ∈ y ++ x := by grind
  · exact ⟨le_rfl, run.le.trans_lt late⟩
  · obtain ⟨own, partner⟩ := run.time_le inside
    lia

theorem IsClosing.not_flip (h : IsClosing ν d) : ¬IsClosing ν d.flip := by grind [d.flip_flip]

namespace IsStack
variable (h : IsStack ν f s)
include h

theorem isClosing_and_le : ∀ d ∈ s, IsClosing ν d ∧ (ν d).1 ≤ f := by
  induction s generalizing f <;> grind [IsStack]

theorem notMem (opens : ¬IsClosing ν d) : d ∉ s := fun mem => opens (h.isClosing_and_le d mem).1

theorem eq_of_face_injective (h' : IsStack ν f t)
    (same : ∀ a ∈ s, ∀ b ∈ t, (ν a).1 = (ν b).1 → a = b) : s = t := by
  induction s generalizing f t <;> cases t <;> grind [IsStack]

end IsStack

theorem isStack_ofFn {n : ℕ} {a : Fin n → Dart E}
    (states : ∀ i, IsClosing ν (a i) ∧ ν (a i).flip = (n - i.succ, 0)) : IsStack ν n (.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨closing, partner⟩ := states 0
    have rest : IsStack ν n (.ofFn fun i => a i.succ) := ih fun i => by simpa using states i.succ
    rw [List.ofFn_succ]
    exact ⟨closing, by simp [show ν (a 0) = _ from closing, partner], by simpa [partner] using rest⟩

end PlaneNet
