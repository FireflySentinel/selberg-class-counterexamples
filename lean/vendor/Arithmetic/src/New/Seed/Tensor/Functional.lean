module

public import New.Seed.Tensor.Sums

@[expose] public section

open Finset Real NumberField

namespace Tensor

section IsAsympMonotone

variable {K : Type} [ValuedSeminormedRing K] {P : Type} {g : TensorClass K P → ℝ}

variable (g) in

structure IsAsympMonotone : Prop where
  nonneg (a) : 0 ≤ g a
  le_exp : ∀ {p B}, p ≼ B → (∀ q ∈ B, g q.1 ≤ exp q.2) → g p.1 ≤ exp p.2

theorem IsAsympMonotone.le_mul_exp (h : IsAsympMonotone g) {p B} (rel : p ≼ B) {t} (ht : 0 ≤ t)
    (le : ∀ q ∈ B, g q.1 ≤ t * exp q.2) : g p.1 ≤ t * exp p.2 := by
  refine le_mul_exp_of_forall_lt_exp ht fun x lt => ?_
  have raised (q) (hq : q ∈ B) : g q.1 ≤ exp (q.2 + x) := by grw [le q hq, lt, exp_add, mul_comm]
  simpa using h.le_exp (rel.add_right (0, x)) (Set.forall_mem_image.2 (by simpa using raised))

theorem IsAsympMonotone.monotone (h : IsAsympMonotone g) : Monotone g := fun a b le => by
  simpa using h.le_mul_exp (isAsympRestriction_of_le (p := (a, 0)) (q := (b, 0)) le le_rfl)
    (h.nonneg b)

theorem IsAsympMonotone.of_lt (nonneg : ∀ a, 0 ≤ g a) (h : ∀ p B, B.Finite → p ≼ B →
    (∀ q ∈ B, g q.1 < exp q.2) → g p.1 ≤ exp p.2) : IsAsympMonotone g := by
  refine ⟨nonneg, fun {p B} rel le => le_of_forall_lt_exp (exp_nonneg _) fun x lt => ?_⟩
  obtain ⟨B', subset, finite, rel⟩ := (rel.add_right (0, x - p.2)).exists_finite
  have strict : ∀ q ∈ (· + (0, x - p.2)) '' B, g q.1 < exp q.2 :=
    Set.forall_mem_image.2 fun q hq => by simpa using (le q hq).trans_lt (by simpa using lt)
  simpa using h _ B' finite rel fun q hq => strict q (subset hq)

theorem isClosed_setOf_isAsympMonotone :
    IsClosed {g : TensorClass K P → ℝ | IsAsympMonotone g} := by
  refine isClosed_iff_forall_filter.2 fun f l _ mem limit => ?_
  have obey : ∀ᶠ g in l, IsAsympMonotone g := Filter.le_principal_iff.1 mem
  have value (a) : Filter.Tendsto (· a) l (nhds (f a)) := tendsto_pi_nhds.1 limit a
  refine .of_lt (fun a => ge_of_tendsto (value a) (obey.mono (fun _ h => h.nonneg a)))
    fun p B finite rel lt => le_of_tendsto (value p.1) ?_
  filter_upwards [obey, finite.eventually_all.2 fun q hq =>
    (value q.1).eventually_le_const (lt q hq)] with g hg le using hg.le_exp rel le

end IsAsympMonotone

structure Functional (K P : Type) [ValuedSeminormedRing K]
    extends AddChar (TensorClass K P) ℝ where
  isAsympMonotone' : IsAsympMonotone toAddChar

namespace Functional

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {P Q V Ω : Type} [Fintype V]
  [Fintype Ω] (F : Functional K P)

instance : FunLike (Functional K P) (TensorClass K P) ℝ where
  coe F := F.toAddChar
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by simpa using h

@[simp] theorem apply_zero : F 0 = 1 := F.map_zero_eq_one

@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b

@[simp] theorem apply_nsmul (n : ℕ) (a) : F (n • a) = F a ^ n := F.map_nsmul_eq_pow n a

@[simp] theorem apply_sum {ι : Type} (s : Finset ι) (a : ι → TensorClass K P) :
    F (∑ i ∈ s, a i) = ∏ i ∈ s, F (a i) := map_prod F.toMonoidHom ..

theorem isAsympMonotone : IsAsympMonotone F := F.isAsympMonotone'

@[bound, simp] theorem nonneg (a) : 0 ≤ F a := F.isAsympMonotone.nonneg a

theorem le_one_of_rel {a} (rel : (a, 0) ≼ {0}) : F a ≤ 1 := by
  simpa using F.isAsympMonotone.le_exp rel

def comap (f : Q → P) : Functional K Q where
  __ := F.compAddMonoidHom (push f)
  isAsympMonotone'.nonneg _ := F.nonneg _
  isAsympMonotone'.le_exp rel le :=
    (F.isAsympMonotone.le_exp
      (isAsympRestriction_push (C := {q | F q.1 ≤ exp q.2}) rel le) fun _ => id :)

@[simp] theorem apply_push_eq_comap (f : Q → P) (a) : F (push f a) = F.comap f a := rfl

@[simp] theorem comap_id : F.comap id = F := DFunLike.ext _ _ fun a => congrArg F (push_id a)

@[simp] theorem comap_id' : F.comap (fun p => p) = F := F.comap_id

@[simp] theorem comap_comap {V : Type} (f : Q → P) (y : V → Q) :
    (F.comap f).comap y = F.comap (f ∘ y) :=
  DFunLike.ext _ _ fun a => congrArg F (push_push y f a)

noncomputable def ghzRate (y : V → P) : ℝ := logb 2 (F.comap y (ghz Bool))

noncomputable def dist (p q : P) : ℝ := F.ghzRate ![p, q]

@[simp] theorem dist_comap (f : Q → P) (p q : Q) : (F.comap f).dist p q = F.dist (f p) (f q) :=
  congrArg (fun a => logb 2 (F a)) (push_wire f p q)

theorem apply_scalar_le (γ : K) : F (scalar γ) ≤ abv K γ :=
  le_of_forall_lt_exp
    (by simp) fun _ lt => (F.isAsympMonotone.le_exp (scalar_isAsympRestriction lt.le) (by simp) :)

theorem one_le_apply_ghz [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    1 ≤ F (ghz A) := by
  simpa [ghz] using F.isAsympMonotone.monotone (ghz_mono (A := Unit) (B := A) Fintype.card_pos)

theorem apply_ghz_pos [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    0 < F (ghz A) := one_pos.trans_le (F.one_le_apply_ghz A)

variable [Nonempty V]

theorem ghzRate_nonneg (y : V → P) : 0 ≤ F.ghzRate y :=
  logb_nonneg one_lt_two (one_le_apply_ghz ..)

theorem comap_ghz (A : Type) [Fintype A] [Nonempty A] (y : V → P) :
    F.comap y (ghz A) = exp (F.ghzRate y * log (Fintype.card A)) := by
  let f (A : Type) [Fintype A] := F.comap y (ghz A)
  have powers {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (k j : ℕ)
      (h : Fintype.card A ^ k ≤ Fintype.card B ^ j) : k * log (f A) ≤ j * log (f B) := by
    simpa [f, ← nsmul_ghz] using log_le_log (apply_ghz_pos ..)
      ((F.comap y).isAsympMonotone.monotone (ghz_mono (A := Fin k → A) (B := Fin j → B) (by simpa)))
  have ratio : log (f A) * log 2 = log (f Bool) * log (Fintype.card A) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos one_lt_two
      (powers (A := A) (B := Bool)) (powers (A := Bool) (B := A))
  calc f A = exp (log (f A)) := (exp_log (apply_ghz_pos _ A)).symm
    _ = exp (log (f Bool) / log 2 * log (Fintype.card A)) := by
      rw [div_mul_eq_mul_div, ← ratio, mul_div_cancel_right₀ _ (by positivity)]

theorem ghzRate_mono {V' : Type} [Fintype V'] {y : V → P} {y' : V' → P}
    (h : Set.range y ⊆ Set.range y') : F.ghzRate y ≤ F.ghzRate y' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  refine logb_le_logb_of_le one_lt_two (apply_ghz_pos ..) ?_
  simpa using (F.comap y').isAsympMonotone.monotone (push_ghz_le (A := Bool) f)

@[simp] theorem apply_wire (A : Type) [Fintype A] [Nonempty A] (p q : P) :
    F (wire K p q A) = exp (F.dist p q * log (Fintype.card A)) :=
  F.comap_ghz A ![p, q]

theorem dist_nonneg (p q : P) : 0 ≤ F.dist p q := F.ghzRate_nonneg _

@[simp] theorem dist_self (p : P) : F.dist p p = 0 := by
  have merged : ![p, p] = fun _ => p := by simp [funext_iff]
  have vector : F (wire K p p) ≤ 1 := by
    rw [wire, merged]
    exact F.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) p)
  exact (F.dist_nonneg p p).antisymm' (logb_nonpos one_lt_two (nonneg ..) vector)

theorem dist_comm (p q : P) : F.dist p q = F.dist q p :=
  congrArg (fun a => logb 2 (F a)) (wire_comm p q)

theorem dist_triangle (p q r : P) : F.dist p r ≤ F.dist p q + F.dist q r := by
  simpa [← exp_add, ← add_mul, log_pos] using F.isAsympMonotone.monotone (wire_le_add_wire K p q r)

noncomputable def gromovProduct (o a b : P) : ℝ := (F.dist o a + F.dist o b - F.dist a b) / 2

theorem gromovProduct_nonneg (o a b : P) : 0 ≤ F.gromovProduct o a b := by
  rw [gromovProduct]
  linarith [F.dist_triangle a o b, F.dist_comm o a]

variable (P) in

theorem exists_le_mul_exp_sum_dist {V : Type} (a : TensorClass K V) :
    ∃ Q : Finset V, ∃ c ≥ 0, ∀ (F : Functional K P) y y',
      F.comap y' a ≤ F.comap y a * exp (∑ v : Q, c * F.dist (y v) (y' v)) := by
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  refine ⟨Q, n * log 2, by positivity, fun F y y' => ?_⟩
  simpa [exp_sum, exp_nat_mul, mul_assoc, mul_comm (log 2)] using
    F.isAsympMonotone.monotone (moved y y')

@[mk_iff] structure IsBetween (r : ℝ) (p c q : P) : Prop where
  left : F.dist p c = r * F.dist p q
  right : F.dist c q = (1 - r) * F.dist p q

theorem apply_sum_le {ι : Type} (y : V → P) (s : Finset ι) {κ : Partitions V Ω} {μ : ι → Ω → K}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, F.comap y (classOf κ (μ i)) ≤ b) :
    F.comap y (classOf κ (∑ i ∈ s, μ i)) ≤ b * exp (F.ghzRate y * log #s) := by
  set x := F.ghzRate y * log #s
  have rel : (classOf κ (∑ i : s, μ i), x) ≼ Set.range fun i : s => (classOf κ (μ i) + ghz s, x) :=
    classOf_sum_isAsympRestriction x
  have labelled (i : s) : F.comap y (classOf κ (μ i) + ghz s) ≤ b * exp x := by
    have : Nonempty s := ⟨i⟩
    simpa [x, comap_ghz, exp_pos] using h i i.2
  rw [← sum_coe_sort]
  exact ((F.comap y).isAsympMonotone.le_mul_exp rel hb (Set.forall_mem_range.2 labelled) :)

section Integers

variable {K : Type} [Field K] [NumberField K] (F : Functional (𝓞 K) P)

noncomputable def scale {c : ℝ} (hc : 0 < c) : Functional (𝓞 K) P where
  toFun a := F a ^ c
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [mul_rpow]
  isAsympMonotone'.nonneg a := rpow_nonneg (F.nonneg a) c
  isAsympMonotone'.le_exp rel := by
    have root (a x) : F a ≤ exp (c⁻¹ * x) ↔ F a ^ c ≤ exp x := by
      rw [mul_comm, exp_mul, le_rpow_inv_iff_of_pos (F.nonneg a) (exp_nonneg x) hc]
    simpa [root, -Prod.forall, -Prod.exists] using
      F.isAsympMonotone.le_exp (rel.scale (inv_pos.2 hc).le (by simp))

variable {c : ℝ} (hc : 0 < c)

@[simp] theorem scale_apply (a : TensorClass (𝓞 K) P) : F.scale hc a = F a ^ c := rfl

@[simp] theorem comap_scale (f : Q → P) : (F.scale hc).comap f = (F.comap f).scale hc := rfl

@[simp] theorem dist_scale (p q : P) : (F.scale hc).dist p q = c * F.dist p q := by
  simp [dist, ghzRate, logb_rpow_eq_mul_logb_of_pos, apply_ghz_pos]

end Integers

end Functional

def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3

end Tensor
