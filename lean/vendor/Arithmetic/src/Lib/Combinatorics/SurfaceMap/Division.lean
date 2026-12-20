module

public import Lib.Combinatorics.SurfaceMap.Contraction
public import Lib.Combinatorics.SurfaceMap.EdgeBound

@[expose] public section

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E V N : Type} [Fintype V] [Nonempty V] [LinearOrder N] {G k s : ℕ}

variable (s) in

def Precedes (x y : N) : Prop := if Even s then x < y else y < x

theorem wellFounded_precedes [Finite N] : WellFounded fun y x : N => Precedes s x y := by
  unfold Precedes
  split_ifs
  · exact wellFounded_gt
  · exact wellFounded_lt

section Rule
variable {Ok Ok' : N → Prop} {x n n' : N}

variable (s Ok x n) in

@[mk_iff] structure IsNextName : Prop where
  mem : n = x ∨ Ok n
  last (m) : m = x ∨ Ok m → ¬Precedes s n m

theorem IsNextName.iff_eq (h : IsNextName s Ok x n)
    (later : ∀ m, Precedes s x m → (Ok' m ↔ Ok m)) : IsNextName s Ok' x n' ↔ n' = n := by
  simp only [isNextName_iff, forall_eq_or_imp] at h ⊢
  grind [Precedes]

variable (s Ok x) in

theorem exists_isNextName [Finite N] : ∃ n, IsNextName s Ok x n := by
  obtain ⟨n, mem, last⟩ := (wellFounded_precedes (s := s)).has_min {m | m = x ∨ Ok m} ⟨x, .inl rfl⟩
  exact ⟨n, mem, last⟩

end Rule

noncomputable def innerDarts (M : V → List (Dart E)) : Finset (Dart E) :=
  {d ∈ (dartsOf (univ.1.map M)).toFinset | d.flip ∈ dartsOf (univ.1.map M)}

theorem mem_innerDarts {M : V → List (Dart E)} {d} :
    d ∈ innerDarts M ↔ d ∈ M (vertexOf M d) ∧ d.flip ∈ M (vertexOf M d.flip) := by
  have occurs (d) : (∃ v, d ∈ M v) ↔ d ∈ M (vertexOf M d) := ⟨epsilon_spec, fun h => ⟨_, h⟩⟩
  simp [innerDarts, occurs]

section Stage
open Function
variable (G s) (M : V → List (Dart E)) (a : V → N)

local notation "τ" => vertexOf M

noncomputable def dartCount (R : N → N → Prop) [DecidableRel R] : ℕ :=
  #{d ∈ innerDarts M | R (a (τ d)) (a (τ d.flip))}

local notation "count" => dartCount M a

noncomputable abbrev edgeCount (m n : N) : ℕ := count (· = m ∧ · = n)

noncomputable abbrev cutCount : ℕ := count (· ≠ ·)

noncomputable def clusterMass (n : N) : ℕ := 4 * #{v | a v = n} + G * count (· = n ∧ · ≠ n)

local notation "mass" => clusterMass G M a

def IsHeavy (m n : N) : Prop := mass m < 48 * G * edgeCount M a m n

section
variable {G M a}

theorem IsHeavy.exists_dart {m n} (heavy : IsHeavy G M a m n) :
    ∃ d ∈ innerDarts M, a (τ d) = m ∧ a (τ d.flip) = n :=
  filter_nonempty_iff.1 (card_ne_zero.1 (right_ne_zero_of_mul heavy.ne_zero))

theorem IsHeavy.dartCount_lt {m n} (heavy : IsHeavy G M a m n) :
    count (· = m ∧ · ≠ m) < 48 * edgeCount M a m n :=
  Nat.lt_of_mul_lt_mul_left (a := G) (by grind [IsHeavy, clusterMass])

theorem sum_dartCount (K : Finset N) (R : N → N → Prop) [DecidableRel R] :
    ∑ m ∈ K, count (· = m ∧ R m ·) = count fun m n => m ∈ K ∧ R m n := by
  simp only [dartCount, card_filter, ite_and, sum_comm (s := K), sum_ite_eq]

theorem sum_clusterMass (K : Finset N) :
    ∑ n ∈ K, mass n = 4 * #{v | a v ∈ K} + G * count fun m n => m ∈ K ∧ n ≠ m := by
  simp only [clusterMass, sum_add_distrib, ← mul_sum, sum_dartCount K fun m n => n ≠ m,
    sum_card_fiberwise_eq_card_filter]

omit [LinearOrder N] in

theorem dartCount_swap (R) [DecidableRel R] : count (swap R) = count R :=
  card_bijective _ (Involutive.bijective Dart.flip_flip) fun d => by
    simp [mem_innerDarts, d.flip_flip, and_comm]

theorem edgeCount_comm (m n) : edgeCount M a m n = edgeCount M a n m := by
  simpa only [dartCount, swap, and_comm] using dartCount_swap (· = n ∧ · = m)

omit [LinearOrder N] in

theorem dartCount_le (deg : ∀ v, (M v).length ≤ 4) (P) [DecidablePred P] {R} [DecidableRel R]
    (near : ∀ m n, R m n → P m) : count R ≤ 4 * #{v | P (a v)} := by
  refine card_le_mul_card_image_of_maps_to (f := τ) (by grind) 4 fun v _ =>
    (card_le_card ?_).trans ((M v).toFinset_card_le.trans (deg v))
  grind [mem_innerDarts, List.mem_toFinset]

theorem IsMapOfGenus.mul_dartCount_le [Fintype N] {out} {γ B r : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (connected : HasConnectedClusters M a)
    {w : N → ℕ} (hB : ∀ n, w n ≤ B) {P : N → Prop} [DecidablePred P]
    (light : ∀ m n, m ≠ n → P m → P n → r * edgeCount M a m n ≤ w m) :
    r * count (fun m n => m ≠ n ∧ P m ∧ P n) ≤ 12 * (∑ n, w n + γ * B) := by
  have : Nonempty N := .map a ‹_›
  choose o darts merges using connected.exists_merged
  have parts : univ.1.map M = univ.1.bind fun n => (univ.filter (a · = n)).1.map M := by
    simp only [← Multiset.bind_singleton]
    exact (sum_fiberwise univ a _).symm
  have genus : IsMapOfGenus (univ.1.map o) out γ := .contract merges (parts ▸ hγ)
  have mem {d} (hd : d ∈ M (τ d)) : d ∈ Multiset.ofList (o (a (τ d))) := by
    simpa [darts] using ⟨_, rfl, hd⟩
  have joined {d} (hd : d ∈ innerDarts M) : IsAdjacent o (a (τ d)) (a (τ d.flip)) :=
    ⟨d, (mem_innerDarts.1 hd).imp mem mem⟩
  let T : Finset (N × N) := {q | (q.1 ≠ q.2 ∧ IsAdjacent o q.1 q.2) ∧ P q.1 ∧ P q.2}
  have le (q) (hq : q ∈ T) : r * edgeCount M a q.1 q.2 ≤ min (w q.1) (w q.2) := by
    obtain ⟨-, ⟨ne, -⟩, hm, hn⟩ := mem_filter.1 hq
    refine le_min (light _ _ ne hm hn) ?_
    simpa only [edgeCount_comm q.1] using light _ _ ne.symm hn hm
  calc _ = ∑ q ∈ T, r * edgeCount M a q.1 q.2 := by
        simp only [← mul_sum, dartCount, ← Prod.mk_inj, Prod.mk.eta,
          sum_card_fiberwise_eq_card_filter]
        exact congr(r * #$(filter_congr fun d hd => by simp [T, joined hd]))
    _ ≤ ∑ q ∈ T, min (w q.1) (w q.2) := sum_le_sum le
    _ ≤ _ := (sum_le_sum_of_subset (by grind)).trans (genus.sum_min_le hB)

end

variable [Fintype N]

noncomputable def nextName : N → N := (wellFounded_precedes (s := s)).fix fun n next =>
  (exists_isNextName s (fun m => ∃ later, next m later = m ∧ IsHeavy G M a n m) n).choose

variable {G s M a}

local notation "next" => nextName G s M a

theorem isNextName_nextName (n) :
    IsNextName s (fun m => next m = m ∧ IsHeavy G M a n m) n (next n) := by
  let Later (m) := ∃ _ : Precedes s n m, next m = m ∧ IsHeavy G M a n m
  have unfolded : next n = (exists_isNextName s Later n).choose := WellFounded.fix_eq ..
  have rule : IsNextName s Later n (next n) := unfolded ▸ (exists_isNextName s Later n).choose_spec
  refine (rule.iff_eq fun m later => ?_).2 rfl
  simp only [Later, later, exists_const]

theorem isHeavy_nextName {n} (moves : next n ≠ n) :
    next (next n) = next n ∧ IsHeavy G M a n (next n) :=
  (isNextName_nextName n).mem.resolve_left moves

theorem mul_dartCount_le_clusterMass {m n} (later : Precedes s m n) (stay : next m = m)
    (stay' : next n = n) : 48 * G * edgeCount M a m n ≤ mass m :=
  not_lt.1 fun heavy => (isNextName_nextName m).last n (.inr ⟨stay', heavy⟩) (by rwa [stay])

theorem clusterMass_next_le (n : N) : clusterMass G M (next ∘ a) n ≤ 49 * mass n := by
  let K : Finset N := {m | m ≠ n ∧ next m = n}
  have joining := calc ∑ m ∈ K, mass m
    _ ≤ ∑ m ∈ K, 48 * G * edgeCount M a m n := sum_le_sum fun m hm => by
        obtain ⟨-, ne, rfl⟩ := mem_filter.1 hm
        exact (isHeavy_nextName ne.symm).2.le
    _ = 48 * G * count (· ∈ K ∧ · = n) := by rw [← mul_sum, sum_dartCount K fun _ m => m = n]
    _ ≤ 48 * G * count (swap (· = n ∧ · ≠ n)) := Nat.mul_le_mul_left _ (card_le_card (by grind))
    _ = 48 * G * count (· = n ∧ · ≠ n) := by rw [dartCount_swap]
  calc clusterMass G M (next ∘ a) n
      ≤ 4 * #{v | a v ∈ insert n K} + G * count fun m m' => m ∈ insert n K ∧ m' ≠ m := by
        unfold clusterMass
        gcongr 4 * ?_ + G * ?_ <;> exact card_le_card (by grind)
    _ = mass n + ∑ m ∈ K, mass m := by rw [← sum_clusterMass, sum_insert (by simp [K])]
    _ ≤ 49 * mass n := by
        grw [joining, clusterMass]
        lia

theorem card_cut_next_le : 48 * cutCount M (next ∘ a) +
    count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤ 48 * cutCount M a := by
  let K : Finset N := {m | next m ≠ m}
  let Moves (m n) := m ∈ K ∧ n ≠ m
  let Joins (m n) := m ∈ K ∧ n = next m
  have cover : count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤
      count Moves + count (swap Moves) :=
    (card_le_card (by grind)).trans (card_union_le ..)
  have stays (n) : next n ≠ n → next (next n) = next n := (isHeavy_nextName · |>.1)
  have merged : cutCount M (next ∘ a) + (count Joins + count (swap Joins)) ≤ cutCount M a := by
    simp only [dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by grind
  have moving : count Moves ≤ 48 * count Joins := by
    rw [← sum_dartCount, ← sum_dartCount, mul_sum]
    exact sum_le_sum fun m hm => (isHeavy_nextName (mem_filter.1 hm).2).2.dartCount_lt.le
  rw [dartCount_swap Moves] at cover
  rw [dartCount_swap Joins] at merged
  linear_combination cover + 48 * merged + 2 * moving

end Stage

section Map
variable [Fintype N] {M : V → List (Dart E)} {name : V → N}
  (named : name.Injective) (deg : ∀ v, (M v).length ≤ 4)

variable (G M name) in

noncomputable def cluster : ℕ → V → N
  | 0 => name
  | s + 1 => nextName G s M (cluster s) ∘ cluster s

local notation "c" => cluster G M name
local notation "τ" => vertexOf M

theorem cluster_eq_of_le {t u v} (le : s ≤ t) (same : c s u = c s v) : c t u = c t v := by
  induction t, le using Nat.le_induction with
  | base => exact same
  | succ t _ ih => exact congrArg (nextName G t M _) ih

include named

theorem hasConnectedClusters_cluster : HasConnectedClusters M (c s) := by
  induction s with
  | zero => exact fun u v same => named same ▸ .refl
  | succ s ih =>
    let next := nextName G s M (c s)
    let Inner x y := c (s + 1) x = c (s + 1) y ∧ IsAdjacent M x y
    have : Std.Symm Inner := ⟨fun _ _ => .imp .symm .symm⟩
    have old {u v} (same : c s u = c s v) : Relation.ReflTransGen Inner u v :=
      .mono (fun _ _ => .imp_left (congrArg next)) u v (ih u v same)
    have reach (u) : ∃ w, c s w = c (s + 1) u ∧ Relation.ReflTransGen Inner u w := by
      obtain stays | moves := eq_or_ne (next (c s u)) (c s u)
      · exact ⟨u, stays.symm, .refl⟩
      obtain ⟨stays, heavy⟩ := isHeavy_nextName moves
      obtain ⟨d, mem, near, far⟩ := heavy.exists_dart
      have inner : c (s + 1) (τ d) = c (s + 1) (τ d.flip) := by simp [cluster, near, far, stays]
      exact ⟨τ d.flip, far, (old near.symm).tail ⟨inner, d, mem_innerDarts.1 mem⟩⟩
    intro u v same
    obtain ⟨w, hw, there⟩ := reach u
    obtain ⟨w', hw', back⟩ := reach v
    exact (there.trans (old (by rw [hw, hw', same]))).trans (symm back)

theorem card_cut_add_two_le {out} {γ B : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (hB : ∀ t ≤ s + 1, ∀ n, clusterMass G M (c t) n ≤ B) :
    96 * (G * cutCount M (c (s + 2))) ≤
      95 * (G * cutCount M (c s)) + (4 * card V + γ * B) := by
  let cut (t) := cutCount M (c t)
  let mass (t) := clusterMass G M (c t)
  let next (t) := nextName G t M (c t)
  let moved (t) := dartCount M (c t) fun m n => m ≠ n ∧ (next t m ≠ m ∨ next t n ≠ n)
  have shrinks (t) : 48 * cut (t + 1) + moved t ≤ 48 * cut t := card_cut_next_le
  let Stays (n) := next s n = n ∧ next (s + 1) n = n
  let kept := dartCount M (c s) fun m n => m ≠ n ∧ Stays m ∧ Stays n
  have step (v) : c (s + 1) v = next s (c s v) := rfl
  have cover : cut s ≤ moved s + moved (s + 1) + kept := by
    simp only [cut, moved, kept, dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun d _ => by grind only
  have light (m n) (ne : m ≠ n) (hm : Stays m) (hn : Stays n) :
      48 * G * edgeCount M (c s) m n ≤ mass s m + mass (s + 1) m := by
    obtain first | second : Precedes s m n ∨ Precedes (s + 1) m n := by
      grind [Precedes, Nat.even_add_one]
    · exact le_add_right (mul_dartCount_le_clusterMass first hm.1 hn.1)
    · have more : edgeCount M (c s) m n ≤ edgeCount M (c (s + 1)) m n :=
        card_le_card (by grind)
      grw [more]
      exact le_add_left (mul_dartCount_le_clusterMass second hm.2 hn.2)
  have sparse : 48 * G * kept ≤ 12 * (∑ n, (mass s n + mass (s + 1) n) + γ * (B + B)) :=
    hγ.mul_dartCount_le (hasConnectedClusters_cluster named)
      (fun n => add_le_add (hB s s.le_succ n) (hB _ le_rfl n)) light
  have total (t) : ∑ n, mass t n = 4 * card V + G * cut t := by
    simp [mass, cut, sum_clusterMass, dartCount, eq_comm]
  have smaller : cut (s + 1) ≤ cut s := by grind only [shrinks s]
  have masses : ∑ n, (mass s n + mass (s + 1) n) ≤ 2 * (4 * card V + G * cut s) := by
    grw [sum_add_distrib, total, total, smaller, two_mul]
  have few : 2 * (G * kept) ≤ 4 * card V + G * cut s + γ * B := by lia
  calc 96 * (G * cut (s + 2))
      ≤ 94 * (G * cut s) + 2 * (G * kept) := by
        linear_combination 2 * G * (shrinks s + shrinks (s + 1) + cover)
    _ ≤ 95 * (G * cut s) + (4 * card V + γ * B) := by linear_combination few

include deg

theorem clusterMass_le (s n) : clusterMass G M (c s) n ≤ 4 * (G + 1) * 49 ^ s := by
  induction s with
  | zero =>
    have single : #{v | name v = n} ≤ 1 := card_le_one.2 (by grind [named.eq_iff])
    have cut : dartCount M name (· = n ∧ · ≠ n) ≤ 4 * #{v | name v = n} :=
      dartCount_le deg (· = n) fun _ _ => And.left
    grw [cluster, clusterMass, cut, single]
    lia
  | succ s ih =>
    apply (clusterMass_next_le n).trans
    linear_combination 49 * ih

theorem card_cut_le {out} {γ g : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ) (hG : G = 2 ^ g) :
    G * cutCount M (c (192 * g)) ≤ 8 * card V + γ * (4 * (G + 1) * 49 ^ (192 * g)) := by
  set B := 4 * (G + 1) * 49 ^ (192 * g)
  let cut (i) := cutCount M (c (2 * i))
  let x (i) : ℝ := G * cut i - (4 * card V + γ * B)
  let q : ℝ := 1 - 1 / (96 : ℕ)
  have nonneg : 0 ≤ q := by norm_num [q]
  have gain : q ^ (96 * g) ≤ (1 / 2) ^ g := by
    have half : q ^ 96 ≤ 1 / 2 :=
      (Real.one_sub_div_pow_le_exp_neg (by simp)).trans Real.exp_neg_one_lt_half.le
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) half g
  have decay (i) (hi : i < 96 * g) : x (i + 1) ≤ q * x i := by
    have step : 96 * (G * cut (i + 1)) ≤ 95 * (G * cut i) + (4 * card V + γ * B) :=
      card_cut_add_two_le named hγ fun t ht n => by
        grw [clusterMass_le named deg, show t ≤ 192 * g by lia]
    rify at step
    linear_combination step / 96
  have start : x 0 ≤ 2 ^ g * (4 * card V) := by
    have darts : cut 0 ≤ 4 * card V := by
      simpa using dartCount_le deg (fun _ => True) (by simp)
    calc x 0 ≤ G * cut 0 := sub_le_self _ (by positivity)
      _ ≤ _ := mod_cast Nat.mul_le_mul hG.le darts
  have last : x (96 * g) ≤ 4 * card V :=
    calc _ ≤ q ^ (96 * g) * x 0 := le_geom nonneg _ decay
      _ ≤ (1 / 2) ^ g * (2 ^ g * (4 * card V)) := by grw [start, gain]
      _ = _ := by simp
  rw [show 192 * g = 2 * (96 * g) by ring]
  rify
  linear_combination last

end Map

abbrev ClusterLabel (N : Type) (k : ℕ) := Fin (k + 1) → N

section
variable (G) (Λ : Multiset (ClusterLabel N k)) (Q : Multiset (ClusterLabel N k × ClusterLabel N k))

def MayJoin (s : Fin k) (x m : N) : Prop :=
  let F := (Q.filter (·.1 s.castSucc = x)).map Prod.snd
  (∃ q ∈ Q.filter fun q => q.2 s.succ = q.2 s.castSucc, q.2 s.castSucc = m) ∧
    4 * (Λ.filter (· s.castSucc = x)).card + G * (F.filter (· s.castSucc ≠ x)).card <
      48 * G * (F.filter (· s.castSucc = m)).card

@[mk_iff] structure ObeysClusterRules : Prop where
  closed : ∀ q ∈ Q, ∀ s, q.2 s = q.1 s → q.2 ∈ Λ
  isNextName : ∀ x ∈ Λ, ∀ s : Fin k,
    IsNextName s (MayJoin G Λ Q s (x s.castSucc)) (x s.castSucc) (x s.succ)
  last_eq : ∀ x ∈ Λ, ∀ y ∈ Λ, x (.last k) = y (.last k)

end

variable {M : V → List (Dart E)} {name : V → N} {lab : V → ClusterLabel N k} {S : Finset V}

local notation "τ" => vertexOf M

variable (M S lab) in

noncomputable def dartLabels :=
  {d ∈ innerDarts M | τ d ∈ S}.1.map fun d => (lab (τ d), lab (τ d.flip))

variable (G M S lab) in

abbrev ObeysClusterRulesOn : Prop := ObeysClusterRules G (S.1.map lab) (dartLabels M lab S)

variable [Fintype N]

theorem isNextName_mayJoin_iff {s : Fin k} {a : V → N} (names : ∀ v, lab v s.castSucc = a v) {n n'}
    (whole : ∀ u, a u = n → u ∈ S)
    (later : ∀ u, Precedes s n (a u) → lab u s.succ = nextName G s M a (a u)) :
    IsNextName s (MayJoin G (S.1.map lab) (dartLabels M lab S) s n) n n' ↔
      n' = nextName G s M a n := by
  have size : ((S.1.map lab).filter (· s.castSucc = n)).card = #{v | a v = n} := by
    rw [← show S.filter (a · = n) = univ.filter (a · = n) by grind]
    simp [Multiset.filter_map, card_def, names]
  have counts (P : N → Prop) [DecidablePred P] :
      ((((dartLabels M lab S).filter (·.1 s.castSucc = n)).map Prod.snd).filter
        (P <| · s.castSucc)).card = dartCount M a (· = n ∧ P ·) := by
    simp only [dartLabels, Multiset.filter_map, Multiset.card_map, ← filter_val, ← card_def,
      Function.comp_def, names]
    exact congrArg _ (by grind)
  refine (isNextName_nextName n).iff_eq fun m after => ?_
  rw [MayJoin, size, counts (· ≠ n), counts (· = m)]
  refine and_congr_left fun heavy : IsHeavy G M a n m => ?_
  have keeps (u) (own : a u = m) : lab u s.succ = lab u s.castSucc ↔ nextName G s M a m = m := by
    rw [later u (by rwa [own]), names, own]
  simp only [dartLabels, Multiset.mem_filter, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨d, -, rfl⟩, same⟩, own⟩
    exact (keeps _ ((names _).symm.trans own)).1 same
  ·
    intro stays
    obtain ⟨d, inner, near, far⟩ := heavy.exists_dart
    have seen : d ∈ {d ∈ innerDarts M | τ d ∈ S} := mem_filter.2 ⟨inner, whole _ near⟩
    exact ⟨_, ⟨⟨d, seen, rfl⟩, (keeps _ far).2 stays⟩, (names _).trans far⟩

omit [Fintype N] in

theorem ObeysClusterRulesOn.mem_of_eq (h : ObeysClusterRulesOn G M lab S)
    (once : (dartsOf (univ.1.map M)).Nodup) (different : lab.Injective) {s}
    (connected : HasConnectedClusters M (lab · s)) {v} (hv : v ∈ S) (u) (same : lab u s = lab v s) :
    u ∈ S := by
  induction connected v u same.symm with
  | refl => exact hv
  | @tail u w _ edge ih =>
    obtain ⟨inner, d, near, far⟩ := edge
    obtain rfl : τ d = u := vertexOf_eq once near
    obtain rfl : τ d.flip = w := vertexOf_eq once far
    have seen : d ∈ {d ∈ innerDarts M | τ d ∈ S} :=
      mem_filter.2 ⟨mem_innerDarts.2 ⟨near, far⟩, ih (inner.trans same)⟩
    have member : lab (τ d.flip) ∈ S.1.map lab :=
      h.closed _ (Multiset.mem_map_of_mem _ seen) s inner.symm
    exact (Multiset.mem_map_of_injective different).1 member

local notation "c" => cluster G M name

variable (G k M name) in

noncomputable def clusterLabel (v : V) : ClusterLabel N k := fun s => c s v

variable (once : (dartsOf (univ.1.map M)).Nodup) (named : name.Injective)
include once named

theorem obeysClusterRules_clusterLabel_iff {v} (hv : v ∈ S) :
    ObeysClusterRulesOn G M (clusterLabel G k M name) S ↔ ∀ u, u ∈ S ↔ c k u = c k v := by
  constructor
  ·
    intro h u
    have same (hu : u ∈ S) : c k u = c k v :=
      h.last_eq _ (Multiset.mem_map_of_mem _ hu) _ (Multiset.mem_map_of_mem _ hv)
    have whole : c k u = c k v → u ∈ S :=
      h.mem_of_eq once (fun _ _ eq => named (congrFun eq 0)) (s := .last k)
        (hasConnectedClusters_cluster named) hv u
    exact ⟨same, whole⟩
  intro mem
  have earlier {w} (hw : w ∈ S) (s : Fin (k + 1)) : ∀ u, c s u = c s w → u ∈ S :=
    fun u same => (mem u).2 ((cluster_eq_of_le s.is_le same).trans ((mem w).1 hw))
  exact
    { closed := Multiset.forall_mem_map_iff.2 fun d hd s same =>
        Multiset.mem_map_of_mem _ (earlier (mem_filter.1 hd).2 s _ same)
      isNextName := Multiset.forall_mem_map_iff.2 fun w hw s =>
        (isNextName_mayJoin_iff (a := c s) (names := fun _ => rfl)
          (whole := earlier hw s.castSucc) (later := fun _ _ => rfl)).2 rfl
      last_eq := Multiset.forall_mem_map_iff.2 fun u hu => Multiset.forall_mem_map_iff.2
        fun w hw => ((mem u).1 hu).trans ((mem w).1 hw).symm }

theorem eq_clusterLabel (first : ∀ v, lab v 0 = name v)
    (h : ∀ v, ∃ S : Finset V, v ∈ S ∧ ObeysClusterRulesOn G M lab S) :
    lab = clusterLabel G k M name := by
  have different : lab.Injective := fun u v same => named (by rw [← first, same, first])
  suffices ∀ s v, lab v s = c s v from funext₂ fun v s => this s v
  intro s
  induction s using Fin.induction with
  | zero => exact first
  | succ s names =>
    have connected : HasConnectedClusters M (lab · s.castSucc) := by
      simpa only [names] using hasConnectedClusters_cluster named
    intro v
    induction v using (InvImage.wf (c s) (wellFounded_precedes (s := s))).induction with | _ v later
    obtain ⟨S, hv, obeys⟩ := h v
    have whole := obeys.mem_of_eq once different connected hv
    have stated := obeys.isNextName _ (Multiset.mem_map_of_mem _ hv) s
    simp only [names] at whole stated
    exact (isNextName_mayJoin_iff names whole later).1 stated

end PlaneNet
