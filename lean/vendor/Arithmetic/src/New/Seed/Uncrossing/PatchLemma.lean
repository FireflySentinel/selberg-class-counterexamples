module

public import Lib.Circuit.Cost
public import New.Seed.Uncrossing.ThinCycles
public import New.Seed.Uncrossing.NonCrossing

@[expose] public section

open Finset
open Fintype (card)

theorem Int.exists_modEq_sum_neg_two_pow (b : ℕ) (a : ℤ) : ∃ digit : Fin b → ℤ,
    (∀ i, digit i ∈ ({0, 1} : Set ℤ)) ∧ a ≡ ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ b] := by
  induction b generalizing a with
  | zero => simp [Int.modEq_one]
  | succ b ih =>
    obtain ⟨digit, mem, rest⟩ := ih (-(a / 2))
    refine ⟨Fin.cons (a % 2) digit, Fin.cases a.emod_two_eq_zero_or_one mem, ?_⟩
    calc a = a % 2 - 2 * -(a / 2) := by omega
      _ ≡ a % 2 - 2 * ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ (b + 1)] :=
          pow_succ' (2 : ℤ) b ▸ rest.mul_left'.sub_left _
      _ = _ := by simp [Fin.sum_univ_succ, pow_succ', mul_sum, mul_assoc, sub_eq_add_neg]

theorem Fintype.card_sigma_le {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    {n : ℕ} (h : ∀ a, card (β a) ≤ n) : card (Sigma β) ≤ card α * n :=
  Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => h a)

namespace PlaneNet

variable {P a n q r : ℕ}

noncomputable def potential : Multiset (Sym2 (Fin P)) →+ ℕ :=
  ∑ I : Fin P × Fin P, cutSize (.Icc I.1 I.2)

theorem card_le_of_count_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (rare : ∀ e, m.count e ≤ w) :
    m.card ≤ (P + 1) ^ 2 * w := by
  grw [← Multiset.sum_count_eq_card fun e _ => mem_univ e, rare, sum_const, card_univ, Sym2.card,
    Nat.choose_le_pow, Fintype.card_fin, smul_eq_mul]

theorem potential_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (few : ∀ v, degree v m ≤ w) :
    potential m ≤ P ^ 3 * w := by
  have leave (S) : cutSize S m ≤ (∑ v, degree v) m := apply_le_of_chords fun u v _ => by
    grw [AddMonoidHom.finsetSum_apply, ← single_le_sum (by simp) (mem_univ u)]
    simp
    grind
  simp only [potential, AddMonoidHom.finsetSum_apply] at leave ⊢
  grw [leave, few]
  simp [pow_succ, mul_assoc]

section Cycle
variable {m₀ : Multiset (Sym2 (Fin 4))} (thin : m₀ ∈ thinCycles n) {c : Fin 4 → Fin P}
  (hc : StrictMono c)
include thin

theorem apply_add_le_of_mem_thinCycles (Φ : Multiset (Sym2 (Fin 4)) →+ ℕ) {δ : ℕ}
    (gap : ∀ p, Φ (sides p) + δ ≤ Φ diagonals) : Φ m₀ + n * δ ≤ Φ (n • diagonals) := by
  obtain ⟨κ, few : ∑ p, κ p ≤ n, rfl⟩ := thin
  obtain ⟨t, ht⟩ := exists_add_of_le (le_of_add_le_right (gap 0))
  have side (p) : Φ (sides p) ≤ t := by linarith [gap p]
  simp only [map_sum, map_nsmul, smul_eq_mul]
  grw [side, ← sum_mul, few, ht, mul_add, add_comm]

include hc

theorem degree_cycle_le (v) : degree v (mapEnds c m₀) ≤ degree v (mapEnds c (n • diagonals)) := by
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have side (p) : degree v (mapEnds c (sides p)) ≤ degree v (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  exact apply_add_le_of_mem_thinCycles (δ := 0) thin ((degree v).comp (mapEnds c)) side

theorem potential_cycle_add_le :
    potential (mapEnds c m₀) + n ≤ potential (mapEnds c (n • diagonals)) := by
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have le (p u v) :
      cutSize (.Icc u v) (mapEnds c (sides p)) ≤ cutSize (.Icc u v) (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  have gap (p : Fin 2) : potential (mapEnds c (sides p)) < potential (mapEnds c diagonals) := by
    simp only [potential, AddMonoidHom.finsetSum_apply]
    let I := (c p.castSucc.castSucc, c p.succ.castSucc)
    refine sum_lt_sum (fun _ _ => le ..) ⟨I, mem_univ _, ?_⟩
    fin_cases p <;> simp [I, hc.le_iff_le, -Multiset.singleton_add]
  simpa only [mul_one] using!
    apply_add_le_of_mem_thinCycles (δ := 1) thin (potential.comp (mapEnds c)) gap

end Cycle

theorem exists_diagonals_or_isNonCrossing (n : ℕ) (m : Multiset (Sym2 (Fin P))) :
    (∃ c, StrictMono c ∧ ∃ m', m = mapEnds c (n • diagonals) + m') ∨
      ∃ m₁ m₂, m = m₁ + m₂ ∧ IsNonCrossing m₁ ∧ m₂.card ≤ (P + 1) ^ 2 * n := by
  by_cases planar : IsNonCrossing (m.filter (n ≤ m.count ·))
  ·
    exact .inr ⟨_, _, (m.filter_add_not _).symm, planar,
      card_le_of_count_le (by grind [Multiset.count_filter])⟩
  obtain ⟨u, v, u', v', _, _, _, first, second⟩ : ∃ u v u' v', u < v ∧ v < u' ∧ u' < v' ∧
      n ≤ m.count s(u, u') ∧ n ≤ m.count s(v, v') := by
    grind [IsNonCrossing, Multiset.mem_filter]
  have contained : n • ({s(u, u')} + {s(v, v')}) ≤ m := Multiset.le_iff_count.2 fun e => by
    simp [Multiset.count_singleton, -Multiset.singleton_add]
    grind
  exact .inl ⟨![u, v, u', v'], by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, *],
    le_iff_exists_add.1 (by simpa [Multiset.map_nsmul] using contained)⟩

variable {D : Type} [Fintype D] {Q : ℤ} {N N' M b k t : ℕ} {F G g : (Fin q → D) → ℤ}

def IsSumOfPlanarCounts (Q : ℤ) (b N M q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J → ℕ) (g : J → (Fin q → D) → ℤ), card J ≤ 2 ^ N ∧
    (∀ ν, e ν < b ∧ IsPlanarCount q q (g ν) ∨ e ν ≤ 1 ∧ IsPlanarCount M q (g ν)) ∧
      ∀ x, F x ≡ ∑ ν, (-2) ^ e ν * g ν x [ZMOD Q]

theorem IsSumOfPlanarCounts.sum {ι : Type} [Fintype ι] {F : ι → _}
    (h : ∀ i, IsSumOfPlanarCounts Q b N M q (F i)) (few : card ι ≤ 2 ^ k) (le : k + N ≤ N')
    (eq : ∀ x, G x ≡ ∑ i, F i x [ZMOD Q]) : IsSumOfPlanarCounts Q b N' M q G := by
  choose J _ e g (card_le : ∀ i, card (J i) ≤ 2 ^ N) fills sum_eq using h
  refine ⟨Sigma J, inferInstance, _, _, ?_, fun ν => fills ν.1 ν.2,
    fun x => by grw [eq, sum_eq, Fintype.sum_sigma]⟩
  grw [Fintype.card_sigma_le card_le, few, ← le, pow_add]

theorem IsPlanarCount.isSumOfPlanarCounts (h : IsPlanarCount M q g) {μ : ℤ} (small : |μ| ≤ 2 ^ k)
    (le : k + 2 ≤ N) : IsSumOfPlanarCounts Q b N M q (μ * g ·) := by
  obtain ⟨a, a_le, rfl⟩ : ∃ a : ℕ, a ≤ 3 * 2 ^ k ∧ μ = a + 2 ^ k * -2 :=
    ⟨(μ + 2 ^ k * 2).toNat, by zify; grind, by grind⟩
  have few : a + 2 ^ k ≤ 2 ^ N := by
    grw [← le]
    grind
  let e : Fin a ⊕ Fin (2 ^ k) → ℕ := Sum.elim 0 1
  have le_one (ν) : e ν ≤ 1 := by cases ν <;> simp [e]
  refine ⟨_, inferInstance, e, fun _ => g, by simpa, (.inr ⟨le_one ·, h⟩), fun x => ?_⟩
  simp [e, add_mul, mul_assoc]

open Classical in

theorem IsPlanarContraction.isSumOfPlanarCounts (h : IsPlanarContraction .univ q q F)
    (hb : b ≤ 2 ^ t) : IsSumOfPlanarCounts (2 ^ b) b (t * q) M q F := by
  obtain ⟨Γ, T, vertices, -, rfl⟩ := h
  choose digit mem expand using Int.exists_modEq_sum_neg_two_pow b
  let T' (d : Γ.Vertex → Fin b) (u l) := digit (T u l) (d u)
  let g (d) := Γ.signature (T' d)
  have filled (d) : IsPlanarCount q q (g d) := ⟨Γ, T' d, vertices, fun _ _ => mem .., rfl⟩
  let e (d : Γ.Vertex → Fin b) := ∑ u, (d u).1
  have few : card {d // e d < b} ≤ 2 ^ (t * q) := by
    grw [Fintype.card_subtype_le, Fintype.card_fun, Fintype.card_fin, hb, vertices, pow_mul]
  refine ⟨_, _, (e ·.1), (g ·.1), few, fun d => .inl ⟨d.2, filled d⟩, fun x => ?_⟩
  have vanishes (d : {d // ¬e d < b}) : 2 ^ b ∣ (-2) ^ e d * g d x :=
    .mul_right (pow_dvd_pow_of_dvd_of_le (by simp) (not_lt.1 d.2)) _
  calc Γ.signature T x
    _ ≡ Γ.signature (fun u l => ∑ i : Fin b, (-2) ^ i.1 * digit (T u l) i) x [ZMOD 2 ^ b] :=
        .sum fun _ _ => .prod fun _ _ => expand _
    _ = ∑ d, (-2) ^ e d * g d x := by
        simp [g, T', e, PlaneGraph.signature, prod_univ_sum, prod_mul_distrib, mul_sum,
          prod_pow_eq_pow_sum, sum_comm (γ := Γ.Edge → D)]
    _ ≡ _ [ZMOD 2 ^ b] := by
        grw [← Fintype.sum_subtype_add_sum_subtype (e · < b),
          (dvd_sum fun d _ => vanishes d).modEq_zero_int, add_zero]

theorem IsSumOfPlanarCounts.exists_add_mul {Q' : ℤ} (h : IsSumOfPlanarCounts Q b N M q G)
    (dvd : Q' ∣ Q) (le : N ≤ N') :
    ∃ y : _ → ℤ, IsSumOfPlanarCounts 0 b N' M q fun x => Q' * y x + G x := by
  obtain ⟨J, _, e, g, few, kinds, congruent⟩ := h
  choose y (eq : ∀ x, ∑ ν, (-2) ^ e ν * g ν x - G x = Q' * y x) using
    fun x => dvd.trans (congruent x).dvd
  exact ⟨y, J, _, e, g, by grw [few, le], kinds, fun x => by simp [← eq]⟩

theorem IsPlanarCount.exists_digits (grid : IsPlanarCount M q F) (hb : 0 < b)
    (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M q (μ * F ·)) :
    ∃ z : ℕ → _ → ℤ, (∀ j < b, IsSumOfPlanarCounts 0 b (N + 4) M q ((-2) ^ b * z j ·)) ∧
      ∀ x, F x = ∑ j ∈ range b, (-2) ^ j * z j x := by
  have round (j : ℕ) : ∃ y : _ → ℤ, (j = 0 → y = F) ∧ (j = b → y = 0) ∧
      IsSumOfPlanarCounts 0 b (N + 2) M q fun x => (-2) ^ b * y x + -(-2) ^ (b - j) * F x := by
    have small (μ) (le : |μ| ≤ 2 ^ 0) : IsSumOfPlanarCounts 0 b (N + 2) M q (μ * F ·) :=
      grid.isSumOfPlanarCounts le le_add_self
    obtain rfl | first := eq_or_ne j 0
    · exact ⟨F, by simpa [hb.ne] using small 0⟩
    obtain rfl | last := eq_or_ne j b
    · exact ⟨0, by simpa [first] using small (-1)⟩
    obtain ⟨y, exact⟩ := (sums (-(-2) ^ (b - j))).exists_add_mul (Q' := (-2) ^ b)
      (pow_dvd_pow_of_dvd (by simp) b) (N.le_add_right 2)
    exact ⟨y, by omega, by omega, exact⟩
  choose y first last short using round
  let error (j x) := (-2) ^ b * y j x + -(-2) ^ (b - j) * F x
  let z (j x) := y j x + 2 * y (j + 1) x
  refine ⟨z, fun j lt => ?_, fun x => ?_⟩
  ·
    have three (x) : (-2) ^ b * z j x = error j x + error (j + 1) x + error (j + 1) x := by
      simp only [z, error, show b - j = b - (j + 1) + 1 by omega]
      ring
    exact .sum (k := 2) (fun s => short (![j, j + 1, j + 1] s)) (by simp) (by omega)
      fun x => by simp [three, error, Fin.sum_univ_three]
  ·
    calc F x = ∑ j ∈ range b, ((-2) ^ j * y j x - (-2) ^ (j + 1) * y (j + 1) x) := by
          simp [sum_range_sub' fun j : ℕ => (-2) ^ j * y j x, first, last]
      _ = _ := sum_congr rfl fun j _ => by ring

section Uncrossing
variable {m m' : Multiset (Sym2 (Fin P))}

variable (D) in

def NetworksAreSumsOfPlanarCounts (b N q : ℕ) (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ T : (Fin P → Option D) → ℤ, IsNetwork m T → ∀ μ : ℤ,
    IsSumOfPlanarCounts (2 ^ b) b N ((2 * P + 1) ^ 2) q fun x => μ * T (legInputs P x)

theorem NetworksAreSumsOfPlanarCounts.add (splits : NetworksAreSumsOfPlanarCounts D b N q m)
    (le : m'.card + N ≤ N') :
    NetworksAreSumsOfPlanarCounts D b N' q (m + m') := by
  classical
  intro T h μ
  obtain ⟨U, network, rfl⟩ := (isNetwork_add_iff codesBits_bitsAt).1 h
  have fixed (z) : IsNetwork m fun x => U fun v => (x v, bitsAt (endsOf m') v z) :=
    network.comp fun v a => (a, bitsAt (endsOf m') v z)
  exact .sum (fun z => splits _ (fixed z) μ) (few := by simp) le (by simp [mul_sum])

variable (hq : q ∈ Set.Ioc 0 P) (wide : 2 ^ n ≤ card D)
  (inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ k) (crossing : HasThinApproximation a r k b)
include hq wide inputs crossing

theorem networksAreSumsOfPlanarCounts_of_thinCycles {c : Fin 4 → Fin P} (hc : c.Injective)
    (few : ∀ v, degree v m ≤ n) (many : 4 * k + 3 ≤ N) (le : 3 * r + N ≤ N')
    (cycles : ∀ m₀ ∈ thinCycles (a + r), NetworksAreSumsOfPlanarCounts D b N q
      (mapEnds c m₀ + m)) :
    NetworksAreSumsOfPlanarCounts D b N' q (mapEnds c ((a + r) • diagonals) + m) := by
  rw [add_nsmul, map_add, add_right_comm]
  refine .add (N := r + N) ?_ (by simp; lia)
  classical
  intro T h μ
  obtain ⟨Φ, U, crossed, rfl : T = Φ U, plug⟩ := h.exists_exchange few hc
  obtain ⟨ι, _, Y, μ', X, Z, count, thin, small, eq⟩ := crossing crossed inputs μ
  let term : Option ι → (Fin q → D) → ℤ
    | none, x => Φ X (legInputs P x)
    | some i, x => μ' i * Φ (Y i) (legInputs P x)
  have rest (y) : IsSmallNetwork P n q (Φ (if y = · then 1 else 0) ∘ legInputs P) :=
    ⟨hq, m, few, _, by simpa [← funext_iff] using plug 0 _ (isNetwork_ite (y · = ·)), rfl⟩
  let M := (2 * P + 1) ^ 2
  have grid (y) : IsPlanarCount M q _ := (rest y).isPlanarCount wide
  have expand : Φ X = ∑ y, X y • Φ (if y = · then 1 else 0) :=
    Φ.toIntLinearMap.pi_apply_eq_sum_univ X
  have error : IsSumOfPlanarCounts (2 ^ b) b N M q (term none) :=
    .sum (fun y => (grid y).isSumOfPlanarCounts (small y) le_rfl) inputs (by lia)
      (by simp [term, expand])
  have cycle (i) : IsSumOfPlanarCounts (2 ^ b) b N M q (term (some i)) := by
    obtain ⟨m₀, thin, network⟩ := thin i
    exact cycles m₀ thin _ (plug m₀ (Y i) network) (μ' i)
  refine .sum (F := term) (k := r) (Option.rec error cycle) (by simpa using count) le_rfl
    fun x => ?_
  have mapped : μ * Φ U (legInputs P x) = ∑ s, term s x + 2 ^ b * Φ Z (legInputs P x) := by
    simpa [term, -zsmul_eq_mul, -nsmul_eq_mul] using congr(Φ $eq (legInputs P x))
  simp [mapped]

theorem networksAreSumsOfPlanarCounts_of_potential_lt (hb : b ≤ 2 ^ (r * 2))
    (narrow : (P + 1) ^ 2 * (a + r) ≤ k) (few : ∀ v, degree v m ≤ n) {J : ℕ}
    (low : potential m < (a + r) * J) (many : 3 * r * J + (4 * k + 3) ≤ N) :
    NetworksAreSumsOfPlanarCounts D b N q m := by
  induction J generalizing m N with
  | zero => simp at low
  | succ J ih =>
  obtain ⟨c, hc, m₁, rfl⟩ | ⟨m₁, m₂, rfl, planar, rare⟩ :=
    exists_diagonals_or_isNonCrossing (a + r) m
  ·
    have cycles (m₀) (thin : m₀ ∈ thinCycles (a + r)) :
        NetworksAreSumsOfPlanarCounts D b (3 * r * J + (4 * k + 3)) q (mapEnds c m₀ + m₁) :=
      ih (fun v => by grw [map_add, degree_cycle_le thin hc, ← map_add, few])
        (by grind [potential_cycle_add_le thin hc]) le_rfl
    have others (v) : degree v m₁ ≤ n := by grw [← few v, map_add, ← le_add_self]
    exact networksAreSumsOfPlanarCounts_of_thinCycles hq wide inputs crossing hc.injective others
      le_add_self (by lia) cycles
  ·
    have leaving (v) : cutSize {v} m₁ ≤ n := by
      grw [cutSize_le_degree, ← few v, map_add, ← le_self_add]
    have trees : NetworksAreSumsOfPlanarCounts D b (r * 2 * q) q m₁ := fun T h μ =>
      have tree := h.isPlanarContraction_of_isNonCrossing planar leaving wide hq
      (tree.const_mul μ).isSumOfPlanarCounts hb
    have digits : r * 2 * q ≤ k := by
      grw [hq.2, ← narrow]
      lia
    exact trees.add (by lia : m₂.card + r * 2 * q ≤ N)

end Uncrossing

theorem eventually_isSumOfPlanarCounts {K : Type} [Field K] [NumberField K]
    (h : ¬Tensor.HasNonTreeFunctional K) (P C : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ (D : Type) [Fintype D],
      card D ∈ Set.Icc (2 ^ n) (2 ^ (3 * n)) → ∀ q (f : (Fin q → D) → ℤ),
        IsSmallNetwork P n q f → ∀ b ≤ C * n, ∀ μ : ℤ,
          IsSumOfPlanarCounts (2 ^ b) b (100 * n) ((2 * P + 1) ^ 2) q (μ * f ·) := by
  let L := (P + 1) ^ 2 * (P ^ 3 + 1)
  have L_pos : 0 < L := by positivity
  filter_upwards [(Nat.tendsto_div_const_atTop L_pos.ne').eventually
    ((eventually_hasThinApproximation h ((20 + C) * (2 * L))).and
      (Filter.eventually_gt_atTop (C * (2 * L))))]
    with n ⟨crossings, large⟩
  rintro D _ ⟨wide, short⟩ q f ⟨hq, m, few, T, network, rfl⟩ b hb
  set r := n / L
  have le_n : L * r ≤ n := n.mul_div_le L
  replace large : C * (2 * L) < r := large
  have narrow : (P + 1) ^ 2 * (P ^ 3 * r + r) ≤ 20 * n := by lia
  have n_le : n ≤ 2 * L * r := by
    grw [show n < L * (r + 1) from Nat.lt_mul_div_succ n L_pos, show r + 1 ≤ 2 * r by omega]
    lia
  have n_pos : 0 < n := (Nat.mul_pos L_pos large.pos).trans_le le_n
  have inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ (20 * n) := by
    simp only [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    log_bound
  have bits : 20 * n + b ≤ (20 + C) * (2 * L) * r := by grw [hb, mul_assoc, ← n_le, add_mul]
  have crossing : HasThinApproximation (P ^ 3 * r) r (20 * n) b := crossings _ _ _ (by lia) bits
  have digits := calc b ≤ C * (2 * L) * r := by grw [hb, n_le, mul_assoc C]
    _ ≤ 2 ^ (r * 2) := by grw [large, pow_mul, ← r.lt_two_pow_self, sq]
  have low := calc potential m ≤ P ^ 3 * (2 * L * r) := by grw [potential_le few, n_le]
    _ < (P ^ 3 * r + r) * (2 * L) := by linarith [Nat.mul_pos L_pos large.pos]
  have many : 3 * r * (2 * L) + (4 * (20 * n) + 3) ≤ 100 * n := by linarith
  exact networksAreSumsOfPlanarCounts_of_potential_lt hq wide inputs crossing digits narrow few low
    many T network

end PlaneNet
