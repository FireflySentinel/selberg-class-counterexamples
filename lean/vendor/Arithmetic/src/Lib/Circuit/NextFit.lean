module

public import Lib.Circuit.Defs

@[expose] public section

open Finset

namespace Circuit

variable {T : Type} {r : T → T → Prop} {w : T → ℕ} {a c n : ℕ} {l l' s s' : List T}

variable (r w c) in

@[mk_iff] structure IsBlock (l : List T) (next : Option T) : Prop where
  pos : ∀ u ∈ l, 0 < w u
  increasing : l.Pairwise r
  before : ∀ u ∈ l, ∀ v ∈ next, r u v
  fits : (l.map w).sum ≤ c
  full : ∀ v ∈ next, c < (l.map w).sum + w v

theorem exists_isBlock (c) (sorted : s.Pairwise r) (pos : ∀ u ∈ s, 0 < w u) :
    ∃ l s', l ++ s' = s ∧ IsBlock r w c l s'.head? := by
  induction s generalizing c with
  | nil => exact ⟨[], [], rfl, by simp [isBlock_iff]⟩
  | cons u s ih =>
    obtain heavy | light := lt_or_ge c (w u)
    · exact ⟨[], u :: s, rfl, by simpa [isBlock_iff]⟩
    obtain ⟨l, s', rfl, block⟩ := ih (c - w u) sorted.of_cons (by grind)
    exact ⟨u :: l, s', rfl, by grind [isBlock_iff, List.mem_of_mem_head?]⟩

theorem IsBlock.eq (h : IsBlock r w c l s.head?) (h' : IsBlock r w c l' s'.head?)
    (eq : l ++ s = l' ++ s') : l = l' := by
  obtain ⟨extra, rfl, rfl⟩ | ⟨extra, rfl, rfl⟩ := List.append_eq_append_iff.1 eq <;>
    cases extra <;> grind [isBlock_iff]

variable (r w c) in

def IsCut : List (List T) → Prop
  | [] => True
  | l :: L => IsBlock r w c l L.flatten.head? ∧ IsCut L

variable {L L' : List (List T)}

theorem IsCut.isChain (h : IsCut r w c L) : L.flatten.IsChain r := by
  induction L with
  | nil => exact .nil
  | cons l L ih =>
    exact h.1.increasing.isChain.append (ih h.2)
      fun u last => h.1.before u (List.mem_of_mem_getLast? last)

theorem IsCut.pos (h : IsCut r w c L) : ∀ u ∈ L.flatten, 0 < w u := by
  induction L with
  | nil => simp
  | cons l L ih => exact List.forall_mem_append.2 ⟨h.1.pos, ih h.2⟩

theorem IsCut.eq (h : IsCut r w c L) (h' : IsCut r w c L') (length : L.length = L'.length)
    (eq : L.flatten = L'.flatten) : L = L' := by
  induction L generalizing L' with
  | nil => exact (List.eq_nil_of_length_eq_zero length.symm).symm
  | cons l L ih =>
    obtain ⟨l', L', rfl⟩ := List.exists_cons_of_length_eq_add_one length.symm
    obtain rfl : l = l' := h.1.eq h'.1 eq
    rw [ih h.2 h'.2 (Nat.succ_injective length) (List.append_cancel_left eq)]

theorem isCut_iff [NeZero n] (light : ∀ u, w u ≤ c) {ω : Fin n → List T} :
    IsCut r w c (.ofFn ω) ↔ ∀ j,
      IsBlock r w c (ω j) (if j + 1 = 0 then none else (ω (j + 1)).head?) := by
  have head : ∀ {L}, IsCut r w c L → L.flatten.head? = L.head?.bind List.head?
    | [], _ | (_ :: _) :: _, _ => rfl
    | [] :: _, cut => Option.eq_none_iff_forall_not_mem.2 fun v next =>
        (light v).not_gt (by simpa using cut.1.full v next)
  have neighbours {n} (ω : Fin (n + 1) → List T) : IsCut r w c (.ofFn ω) ↔
      (∀ j : Fin n, IsBlock r w c (ω j.castSucc) (ω j.succ).head?) ∧
        IsBlock r w c (ω (.last n)) none := by
    induction n with
    | zero => simp [IsCut]
    | succ n ih =>
      rw [List.ofFn_succ, IsCut, and_congr_left fun cut => by rw [head cut], ih,
        Fin.forall_fin_succ, and_assoc, List.ofFn_succ]
      rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [neighbours]
  simp [Fin.forall_fin_succ']

theorem exists_isCut (light : ∀ u, w u ≤ a) (sorted : s.Pairwise r) (pos : ∀ u ∈ s, 0 < w u)
    (small : (s.map w).sum ≤ n * a) : ∃ ω : Fin n → ShortList T (2 * a),
      IsCut r w (2 * a) (.ofFn (ω ·)) ∧ (List.ofFn fun j => (ω j).1).flatten = s := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = [] := by cases s <;> grind
    simp [IsCut]
  | succ n ih =>
    obtain ⟨l, s, rfl, block⟩ := exists_isBlock (2 * a) sorted pos
    have short : l.length ≤ 2 * a := by
      grw [← block.fits, ← List.length_le_sum_of_one_le _ (by grind), List.length_map]
    have left : (s.map w).sum ≤ n * a := by
      obtain _ | ⟨v, s⟩ := s
      · simp
      · grind [block.full v rfl, light v]
    obtain ⟨ω, cut, rfl⟩ := ih (by grind) (by grind) left
    exact ⟨Fin.cons ⟨l, short⟩ ω, by simp [IsCut, block, cut]⟩

variable [IsStrictOrder T r]

theorem _root_.IsChain.exists_list {M : Finset T} (chain : IsChain r (M : Set T)) :
    ∃ s : List T, s.Pairwise r ∧ (s : Multiset T) = M.1 := by
  classical
  let := partialOrderOfSO r
  let := chain.linearOrder
  refine ⟨_, M.attach.sortedLT_sort.pairwise.map Subtype.val fun _ _ => id, ?_⟩
  rw [← Multiset.map_coe, sort_eq, attach_val, Multiset.attach_map_val]

open Classical in

theorem sum_isCut [Fintype T] {A : Type} [AddCommMonoid A] (light : ∀ u, w u ≤ a)
    (f : Multiset T → A)
    (small : ∀ M : Finset T, IsChain r (SetLike.coe M) → (∀ u ∈ M, 0 < w u) →
      f M.1 ≠ 0 → ∑ u ∈ M, w u ≤ n * a) :
    ∑ ω : Fin n → ShortList T (2 * a) with IsCut r w (2 * a) (.ofFn (ω ·)), f (∑ j, (ω j).1) =
      ∑ M : Finset T with IsChain r (SetLike.coe M) ∧ ∀ u ∈ M, 0 < w u, f M.1 := by
  let list (ω : Fin n → ShortList T (2 * a)) := (List.ofFn fun j => (ω j).1).flatten
  have union (ω) : ∑ j, ((ω j).1 : Multiset T) = list ω := by
    simp [list, ← Multiset.coe_join, Multiset.join, List.sum_ofFn]
  simp only [union]
  refine sum_bij_ne_zero
    (fun ω cut _ => ⟨list ω, ((mem_filter_univ ω).1 cut).isChain.pairwise.nodup⟩)
    ?chain ?injective ?onto fun _ _ _ => rfl <;> simp only [mem_filter_univ]
  case chain => exact fun ω cut _ => ⟨cut.isChain.isChain_setOfPred_mem, cut.pos⟩
  case injective =>
    intro ω cut _ ω' cut' _ eq
    have same : list ω = list ω' :=
      cut.isChain.pairwise.eq_of_mem_iff cut'.isChain.pairwise (Finset.ext_iff.1 eq)
    exact Subtype.val_injective.comp_left (List.ofFn_injective (cut.eq cut' (by simp) same))
  case onto =>
    rintro ⟨_, nodup⟩ ⟨chain, pos⟩ ne
    have total := small _ chain pos ne
    obtain ⟨s, sorted, rfl⟩ := chain.exists_list
    obtain ⟨ω, cut, rfl⟩ := exists_isCut light sorted pos total
    exact ⟨ω, cut, ne, rfl⟩

end Circuit
