module

public import Lib.Topology.CompactMinimal
public import New.Seed.Tensor.Functional

@[expose] public section

open Finset Real Filter

namespace Tensor

open TensorClass

variable {K P V : Type} [ValuedSeminormedRing K]
  {U D : AddSubmonoid (TensorClass K P × ℝ)} {a : TensorClass K P} {p : TensorClass K P × ℝ}

def Functional.logBounds (F : Functional K P) : AddSubmonoid (TensorClass K P × ℝ) where
  carrier := {q | F q.1 ≤ exp q.2}
  zero_mem' := by simp
  add_mem' hp hq := by simpa [exp_add] using mul_le_mul hp hq (F.nonneg _) (exp_nonneg _)

@[simp] theorem Functional.mem_logBounds {F : Functional K P} {q} :
    q ∈ F.logBounds ↔ F q.1 ≤ exp q.2 := .rfl

theorem exists_rel_of_wire_le (o : P) (wired : ∀ p, ∃ q ∈ U, wire K o p ≤ q.1)
    (a : TensorClass K P) : ∃ x, (a, x) ≼ U := by
  choose q given wired using wired
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  obtain ⟨ρ, gathered⟩ := a.exists_push_const_rel_scalar_one o
  let u := ∑ v : Q, n • q v
  have mem : u ∈ U := sum_mem fun v _ => nsmul_mem (given v) n
  have total : (push (fun _ => o) a, ρ) + u ≼ U := (gathered.add_right u).mono (by simpa)
  have le : a ≤ push (fun _ => o) a + u.1 := calc
    a ≤ push (fun _ => o) a + ∑ v : Q, n • wire K o v := by simpa using moved (fun _ => o) id
    _ ≤ push (fun _ => o) a + ∑ v : Q, n • (q v).1 := by grw [wired]
    _ = _ := by simp [u, Prod.fst_sum]
  exact ⟨_, isAsympRestriction_mono total le le_rfl⟩

open Topology

@[mk_iff] structure IsSubfunctional (c : TensorClass K P → ℝ) : Prop extends IsAsympMonotone c where
  apply_zero_le : c 0 ≤ 1
  add_le (a b) : c (a + b) ≤ c a * c b

theorem exists_isSubfunctional (finite : ∀ a : TensorClass K P, ∃ x, (a, x) ≼ U) :
    ∃ c, IsSubfunctional c ∧ (∀ p ∈ U, c p.1 ≤ exp p.2) ∧ ∀ p, c p.1 < exp p.2 → p ≼ U := by
  let c (a : TensorClass K P) := sInf (exp '' {x | (a, x) ≼ U})
  have nonneg (a) : 0 ≤ c a := sInf_nonneg (by simp [exp_nonneg])
  have c_le (p) (hp : p ≼ U) : c p.1 ≤ exp p.2 :=
    csInf_le ⟨0, by simp [lowerBounds, exp_nonneg]⟩ ⟨_, hp, rfl⟩
  have implied (p : TensorClass K P × ℝ) (lt : c p.1 < exp p.2) : p ≼ U := by
    obtain ⟨_, ⟨x, cost, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (.image _ (by exact finite _)) lt
    exact isAsympRestriction_mono cost le_rfl (exp_le_exp.1 lt.le)
  have obeys : IsAsympMonotone c := .of_lt nonneg fun p B _ rel lt =>
    c_le p (rel.trans fun q hq => implied q (lt q hq))
  have add_le (a b) : c (a + b) ≤ c a * c b := le_mul_of_forall_lt₀ fun x hx y hy => by
    obtain ⟨x, rfl⟩ := range_exp.ge ((nonneg a).trans_lt hx)
    obtain ⟨y, rfl⟩ := range_exp.ge ((nonneg b).trans_lt hy)
    have sum : (a, x) + (b, y) ≼ U :=
      ((implied (a, x) hx).add (implied (b, y) hy)).mono U.coe_add_self_eq.le
    simpa [exp_add] using c_le _ sum
  have below (p) (hp : p ∈ U) : c p.1 ≤ exp p.2 := c_le p (isAsympRestriction_of_mem hp)
  exact ⟨c, ⟨obeys, by simpa using below 0 (zero_mem U), add_le⟩, below, implied⟩

namespace IsSubfunctional

variable {c : TensorClass K P → ℝ} (h : IsSubfunctional c) {M : Type*} [AddCommMonoid M]
  {ι : M →+ TensorClass K P} {χ : AddChar M ℝ} {t : ℝ}
include h

theorem pow_succ_le (a) (n : ℕ) : c a ^ (n + 1) ≤ c ((n + 1) • a) := by
  refine le_of_forall_lt_exp (h.nonneg _) fun x lt => ?_
  obtain ⟨y, rfl⟩ := mul_left_surjective₀ n.cast_add_one_ne_zero x
  have rel : (a, y) ≼ {0, (n + 1) • (a, y)} := isAsympRestriction_zero_nsmul n.succ_pos
  have root : c a ≤ exp y := (h.le_exp rel (by simpa using ⟨h.apply_zero_le, lt.le⟩) :)
  grw [root, ← exp_nat_mul, n.cast_succ]
  exact h.nonneg a

theorem exists_isGLB_add_nsmul {d} (pos : 0 < t) (le : c d ≤ t) : ∃ ψ, IsSubfunctional ψ ∧
    ∀ a, IsGLB (Set.range fun n : ℕ => c (a + n • d) / t ^ n) (ψ a) := by
  let f (n : ℕ) (a) := c (a + n • d) / t ^ n
  have obeys (n) : IsAsympMonotone (f n) := by
    refine ⟨fun _ => div_nonneg (h.nonneg _) (by positivity), fun rel le => ?_⟩
    simp only [f, div_le_iff₀' (pow_pos pos n)] at le ⊢
    simpa using h.le_mul_exp (rel.add_right (n • d, 0)) (by positivity)
      (Set.forall_mem_image.2 (by simpa using le))
  have antitone (a) : Antitone (f · a) := antitone_nat_of_succ_le fun n => by
    unfold f
    grw [succ_nsmul, ← add_assoc, h.add_le, le, pow_succ, mul_div_mul_right _ _ pos.ne']
    exact h.nonneg _
  let ψ (a) := ⨅ n, f n a
  have glb (a) : IsGLB (Set.range (f · a)) (ψ a) :=
    isGLB_ciInf ⟨0, by simp [lowerBounds, (obeys _).nonneg]⟩
  have limit (a) : Tendsto (f · a) atTop (𝓝 (ψ a)) := tendsto_atTop_isGLB (antitone a) (glb a)
  have product (a b n) : ψ (a + b) ≤ f n a * f n b := by
    grw [(glb _).1 ⟨n + n, rfl⟩]
    simp only [f]
    grw [add_nsmul, add_add_add_comm, h.add_le, pow_add, mul_div_mul_comm]
  exact ⟨ψ, ⟨isClosed_setOf_isAsympMonotone.mem_of_tendsto (tendsto_pi_nhds.2 limit)
    (.of_forall obeys),
    ((glb 0).1 ⟨0, by simp [f]⟩).trans h.apply_zero_le,
    fun a b => ge_of_tendsto' ((limit a).mul (limit b)) (product a b)⟩, glb⟩

theorem exists_functional (pos : 0 < t) (upper : ∀ e, c (ι e) ≤ χ e)
    (lower : ∀ e, t * χ e ≤ c (a + ι e)) :
    ∃ F : Functional K P, (∀ b, F b ≤ c b) ∧ (∀ e, F (ι e) = χ e) ∧ t ≤ F a := by
  have closed : IsClosed {φ | IsSubfunctional φ ∧ ∀ e, t * χ e ≤ φ (a + ι e)} := by
    simp only [isSubfunctional_iff, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_setOf_isAsympMonotone.inter (.inter ?_ ?_)).inter ?_ <;>
      repeat refine isClosed_iInter fun _ => ?_
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨φ, le, minimal⟩ := ((isCompact_Icc (a := 0)).inter_right closed).exists_le_minimal
    (x := c) ⟨⟨h.nonneg, le_rfl⟩, h, lower⟩
  obtain ⟨-, sub, lower⟩ := minimal.prop
  have factor {d r} (small : φ d ≤ r)
      (keeps : ∀ e (n : ℕ), t * χ e * r ^ n ≤ φ (a + ι e + n • d)) (b) :
      φ b * r ≤ φ (b + d) := by
    obtain rfl | pos := ((sub.nonneg d).trans small).eq_or_lt
    · simp [sub.nonneg]
    obtain ⟨ψ, hψ, glb⟩ := sub.exists_isGLB_add_nsmul pos small
    have lowered : ψ ≤ φ := fun b => (glb b).1 ⟨0, by simp⟩
    have kept (e) : t * χ e ≤ ψ (a + ι e) :=
      (glb _).2 (by simpa [lowerBounds, le_div_iff₀, pos] using keeps e)
    have same : φ ≤ ψ := minimal.le_of_le ⟨⟨hψ.nonneg, lowered.trans le⟩, hψ, kept⟩ lowered
    simpa [le_div_iff₀ pos] using (same b).trans ((glb b).1 ⟨1, rfl⟩)
  have pins (e) : ∀ b, φ b * χ e ≤ φ (b + ι e) := factor ((le _).trans (upper e)) fun e' n =>
    calc _ = t * χ (e' + n • e) := by rw [χ.map_add_eq_mul, χ.map_nsmul_eq_pow, mul_assoc]
      _ ≤ _ := by simpa only [map_add, map_nsmul, add_assoc] using lower (e' + n • e)
  have large : t ≤ φ a := by simpa using lower 0
  have step (d) (powers : ∀ n : ℕ, φ d ^ n * φ a ≤ φ (n • d + a)) :
      ∀ b, φ b * φ d ≤ φ (b + d) := factor le_rfl fun e n =>
    have χ_nonneg : 0 ≤ χ e := (h.nonneg _).trans (upper e)
    calc _ = φ d ^ n * t * χ e := by ring
      _ ≤ φ d ^ n * φ a * χ e := by gcongr; exact pow_nonneg (sub.nonneg d) n
      _ ≤ φ (n • d + a + ι e) := by grw [powers, pins]
      _ = _ := by rw [add_rotate]
  have self : ∀ b, φ b * φ a ≤ φ (b + a) :=
    step a (by simpa only [succ_nsmul, pow_succ] using sub.pow_succ_le a)
  have all (d) : ∀ b, φ b * φ d ≤ φ (b + d) := step d fun
    | 0 => by simp
    | n + 1 => (mul_le_mul_of_nonneg_right (sub.pow_succ_le d n) (sub.nonneg a)).trans (self _)
  have one : φ 0 = 1 :=
    sub.apply_zero_le.antisymm (by simpa [pos.trans_le large] using sub.add_le a 0)
  have value (e) : φ (ι e) = χ e :=
    ((le _).trans (upper e)).antisymm (by simpa [one] using pins e 0)
  exact ⟨⟨⟨φ, one, fun b d => (sub.add_le b d).antisymm (all d b)⟩, sub.toIsAsympMonotone⟩, le,
    value, large⟩

end IsSubfunctional

variable (finite : ∀ a : TensorClass K P, ∃ x, (a, x) ≼ U)
include finite

theorem exists_add_rel_of_forall_lt (given : D ≤ U) (h : ∀ F : Functional K P,
    U ≤ F.logBounds → (∀ e ∈ D, F e.1 = exp e.2) → F p.1 < exp p.2) : ∃ e ∈ D, p + e ≼ U := by
  obtain ⟨c, sub, below, implied⟩ := exists_isSubfunctional finite
  by_contra! none
  let χ : AddChar D ℝ := ⟨fun e => exp e.1.2, exp_zero, fun _ _ => exp_add ..⟩
  have lower (e : D) : exp p.2 * χ e ≤ c (p + e).1 :=
    calc _ = exp (p + e).2 := (exp_add ..).symm
      _ ≤ _ := le_of_not_gt fun lt => none e e.2 (implied _ lt)
  obtain ⟨F, le, eq, large : exp p.2 ≤ F p.1⟩ := sub.exists_functional
    (ι := .comp (.fst ..) D.subtype) (exp_pos _) (fun e => below e (given e.2)) lower
  have obeys : U ≤ F.logBounds := fun q hq => (le _).trans (below q hq)
  exact large.not_gt (h F obeys (eq ⟨·, ·⟩))

theorem rel_of_forall_lt (h : ∀ F : Functional K P, U ≤ F.logBounds → F p.1 < exp p.2) : p ≼ U := by
  simpa using exists_add_rel_of_forall_lt finite bot_le fun F obeys _ => h F obeys

theorem Functional.exists_comp_eq {O : Type} [ValuedSeminormedRing O]
    (F : Functional O V) (ι : TensorClass O V →+ TensorClass K P)
    (given : ∀ q ∈ F.logBounds, (ι q.1, q.2) ∈ U) (least : ∀ b y, (ι b, y) ≼ U → F b ≤ exp y) :
    ∃ G : Functional K P, U ≤ G.logBounds ∧ ∀ b, G (ι b) = F b := by
  obtain ⟨c, sub, below, implied⟩ := exists_isSubfunctional finite
  have upper (b) : c (ι b) ≤ F b :=
    le_of_forall_lt_exp (F.nonneg b) fun y lt => below (_, y) (given (b, y) lt.le)
  have lower (b) : F b ≤ c (ι b) :=
    le_of_forall_lt_exp (sub.nonneg _) fun y lt => least b y (implied (_, y) lt)
  obtain ⟨G, le, eq, -⟩ := sub.exists_functional (a := 0) one_pos upper (by simpa using! lower)
  exact ⟨G, fun q hq => (le _).trans (below q hq), eq⟩

end Tensor
