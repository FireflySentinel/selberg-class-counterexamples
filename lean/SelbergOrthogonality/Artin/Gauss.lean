module

public import SelbergOrthogonality.Artin.Hecke
public import SelbergOrthogonality.Artin.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open NumberField Complex

namespace Selberg.Artin

lemma coeK_mul (a b : O) : ((a * b : O) : Eis) = (a : Eis) * (b : Eis) := map_mul (algebraMap O Eis) a b

lemma coeK_add (a b : O) : ((a + b : O) : Eis) = (a : Eis) + (b : Eis) := map_add (algebraMap O Eis) a b

lemma coeK_neg (a : O) : ((-a : O) : Eis) = -(a : Eis) := map_neg (algebraMap O Eis) a

lemma coeK_one : ((1 : O) : Eis) = 1 := map_one (algebraMap O Eis)

def PeriodicF (q : ℕ) (H : Eis → ℂ) : Prop :=
  ∀ y m : O, H ((y : Eis) + ((fc q * m : O) : Eis)) = H y

structure Lat (q : ℕ) where
  Λ : AddSubgroup Eis
  M : AddSubgroup Eis
  hΛ : ∀ x, x ∈ Λ ↔ ∃ y : O, (y : Eis) = x
  hM : ∀ x, x ∈ M ↔ ∃ y : O, ((fc q * y : O) : Eis) = x

namespace Lat

variable {q : ℕ} (L : Lat q)

abbrev Q := L.Λ ⧸ L.M.addSubgroupOf L.Λ

def mulHom (u : O) : L.Λ →+ L.Λ where
  toFun x := ⟨(u : Eis) * x, (L.hΛ _).mpr (by
    obtain ⟨y, hy⟩ := (L.hΛ _).mp x.2
    exact ⟨u * y, by rw [← hy, coeK_mul]⟩)⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

lemma mulHom_mem (u : O) : L.M.addSubgroupOf L.Λ ≤ (L.M.addSubgroupOf L.Λ).comap (L.mulHom u) := by
  intro x hx
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
  obtain ⟨m, hm⟩ := (L.hM _).mp hx
  refine (L.hM _).mpr ⟨u * m, ?_⟩
  simp only [mulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← hm, coeK_mul, coeK_mul, coeK_mul]
  ring

def mulQ (u : O) : L.Q →+ L.Q := QuotientAddGroup.map _ _ (L.mulHom u) (L.mulHom_mem u)

lemma mulQ_mk (u : O) (x : L.Λ) :
    L.mulQ u (QuotientAddGroup.mk x) = QuotientAddGroup.mk (L.mulHom u x) := rfl

lemma mk_eq_of_sub (x y : L.Λ) (h : ∃ m : O, (y : Eis) = x + ((fc q * m : O) : Eis)) :
    (QuotientAddGroup.mk x : L.Q) = QuotientAddGroup.mk y := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  obtain ⟨m, hm⟩ := h
  refine (L.hM _).mpr ⟨m, ?_⟩
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, hm]
  ring

lemma mulQ_mulQ {u u' : O} (hu : ∃ k : O, u * u' = 1 + fc q * k) (r : L.Q) :
    L.mulQ u' (L.mulQ u r) = r := by
  induction r using QuotientAddGroup.induction_on with
  | H x =>
    rw [mulQ_mk, mulQ_mk]
    obtain ⟨k, hk⟩ := hu
    obtain ⟨y, hy⟩ := (L.hΛ _).mp x.2
    symm
    apply L.mk_eq_of_sub
    refine ⟨k * y, ?_⟩
    simp only [mulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← hy, ← mul_assoc]
    have : ((u' : Eis) * (u : Eis)) = ((1 + fc q * k : O) : Eis) := by
      rw [← hk, coeK_mul]; ring
    rw [this, coeK_add, coeK_one, coeK_mul, coeK_mul, coeK_mul]; ring

def mulEquiv {u u' : O} (hu : ∃ k : O, u * u' = 1 + fc q * k) : L.Q ≃ L.Q where
  toFun := L.mulQ u
  invFun := L.mulQ u'
  left_inv := L.mulQ_mulQ hu
  right_inv := L.mulQ_mulQ (by obtain ⟨k, hk⟩ := hu; exact ⟨k, by rw [mul_comm, hk]⟩)

lemma out_mulQ (u : O) (r : L.Q) : ∃ m : O,
    (((L.mulQ u r).out : L.Λ) : Eis) = (u : Eis) * ((r.out : L.Λ) : Eis) + ((fc q * m : O) : Eis) := by
  have h1 : L.mulQ u r = QuotientAddGroup.mk (L.mulHom u r.out) := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' r]
    rfl
  have h2 := QuotientAddGroup.out_eq' (L.mulQ u r)
  rw [h1, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h2
  obtain ⟨m, hm⟩ := (L.hM _).mp h2
  refine ⟨-m, ?_⟩
  rw [h1]
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hm
  simp only [mulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hm ⊢
  rw [coeK_mul] at hm
  rw [coeK_mul, coeK_neg]
  linear_combination hm

lemma finsum_mul {H : Eis → ℂ} (hH : PeriodicF q H) {u u' : O}
    (hu : ∃ k : O, u * u' = 1 + fc q * k) :
    ∑ᶠ r : L.Q, H ((r.out : L.Λ) : Eis) = ∑ᶠ r : L.Q, H ((u : Eis) * ((r.out : L.Λ) : Eis)) := by
  rw [← finsum_comp_equiv (L.mulEquiv hu)]
  refine finsum_congr fun r => ?_
  obtain ⟨m, hm⟩ := L.out_mulQ u r
  show H (((L.mulQ u r).out : L.Λ) : Eis) = _
  rw [hm]
  obtain ⟨y, hy⟩ := (L.hΛ _).mp (r.out : L.Λ).2
  rw [← hy, ← coeK_mul, hH]

end Lat

def ee (x : ℚ) : ℂ := exp (2 * Real.pi * I * (x : ℂ))

lemma ee_add (x y : ℚ) : ee (x + y) = ee x * ee y := by
  simp only [ee, Rat.cast_add, mul_add, Complex.exp_add]

lemma ee_int (n : ℤ) : ee n = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * I * (((n : ℚ)) : ℂ) = n * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

def b0 (q : ℕ) : Eis := ((fc q * δ : O) : Eis)⁻¹

lemma fcδ_ne_zero {q : ℕ} (hq : q ≠ 0) : ((fc q * δ : O) : Eis) ≠ 0 :=
  coeK_ne_zero (mul_ne_zero (fc_ne_zero hq) δ_ne_zero)

lemma trace_fc_mul {q : ℕ} (hq : q ≠ 0) (k y : O) :
    Algebra.trace ℚ Eis (((fc q * k : O) : Eis) * (y : Eis) * b0 q) = cy (k * y) := by
  rw [← trace_div_δ, b0]
  congr 1
  have h1 := fcδ_ne_zero hq
  have h2 : (fc q : Eis) ≠ 0 := coeK_ne_zero (fc_ne_zero hq)
  have h3 : (δ : Eis) ≠ 0 := coeK_ne_zero δ_ne_zero
  rw [coeK_mul, coeK_mul, coeK_mul] at *
  field_simp

def gsum {q : ℕ} (L : Lat q) (w : Eis → ℂ) (b : Eis) : ℂ :=
  ∑ᶠ r : L.Q, w ((r.out : L.Λ) : Eis) * ee (Algebra.trace ℚ Eis (((r.out : L.Λ) : Eis) * b))

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma periodic_H {w : Eis → ℂ} (hw : ∀ a : O, w a = cc χ a) (x0 : O) :
    PeriodicF q (fun x => w x * ee (Algebra.trace ℚ Eis (x * ((x0 : Eis) * b0 q)))) := by
  intro y m
  simp only
  rw [← coeK_add, hw, hw, cc_periodic, coeK_add, add_mul, map_add, ee_add,
    show ((fc q * m : O) : Eis) * ((x0 : Eis) * b0 q) = ((fc q * m : O) : Eis) * (x0 : Eis) * b0 q by
      ring, trace_fc_mul (NeZero.ne q), ee_int, mul_one]

lemma gsum_coprime {L : Lat q} {w : Eis → ℂ} (hw : ∀ a : O, w a = cc χ a) {x0 : O}
    (hx : IsCoprime x0 (fc q)) :
    gsum L w ((x0 : Eis) * b0 q) = starRingEnd ℂ (cc χ x0) * gsum L w (b0 q) := by
  obtain ⟨a, b, hab⟩ := hx
  have hu : ∃ k : O, a * x0 = 1 + fc q * k := ⟨-b, by linear_combination hab⟩
  have hca : cc χ a = starRingEnd ℂ (cc χ x0) := by
    have h1 : cc χ a * cc χ x0 = 1 := by
      rw [← cc_mul, show a * x0 = 1 + fc q * (-b) by linear_combination hab, cc_periodic, cc_one]
    have h2 := cc_mul_conj χ (show IsCoprime x0 (fc q) from ⟨a, b, hab⟩)
    calc cc χ a = cc χ a * (cc χ x0 * starRingEnd ℂ (cc χ x0)) := by rw [h2, mul_one]
      _ = starRingEnd ℂ (cc χ x0) := by rw [← mul_assoc, h1, one_mul]
  unfold gsum
  rw [L.finsum_mul (periodic_H χ hw x0) hu, mul_finsum]
  refine finsum_congr fun r => ?_
  obtain ⟨y, hy⟩ := (L.hΛ _).mp (r.out : L.Λ).2
  rw [← hy, ← coeK_mul, hw, hw, cc_mul, hca,
    show ((a * y : O) : Eis) * ((x0 : Eis) * b0 q) = (y : Eis) * b0 q +
      ((fc q * (-b) : O) : Eis) * (y : Eis) * b0 q by
      have : ((a * x0 : O) : Eis) = 1 + ((fc q * (-b) : O) : Eis) := by
        rw [← coeK_one, ← coeK_add]; congr 1; linear_combination hab
      rw [coeK_mul] at this ⊢
      linear_combination (y : Eis) * b0 q * this,
    map_add, ee_add, trace_fc_mul (NeZero.ne q), ee_int, mul_one]
  ring

lemma gsum_not_coprime {L : Lat q} {w : Eis → ℂ} (hw : ∀ a : O, w a = cc χ a) (hχ : χ.IsPrimitive)
    {x0 : O} (hx : ¬ IsCoprime x0 (fc q)) : gsum L w ((x0 : Eis) * b0 q) = 0 := by
  obtain ⟨t, ⟨k, hk⟩, h0, h1⟩ := prim_beta hχ hx
  obtain ⟨a, b, hab⟩ := (cc_ne_zero_iff χ (1 + t)).mp h0
  have hu : ∃ k' : O, (1 + t) * a = 1 + fc q * k' := ⟨-b, by linear_combination hab⟩
  have key : gsum L w ((x0 : Eis) * b0 q) = cc χ (1 + t) * gsum L w ((x0 : Eis) * b0 q) := by
    unfold gsum
    conv_lhs => rw [L.finsum_mul (periodic_H χ hw x0) hu]
    rw [mul_finsum]
    refine finsum_congr fun r => ?_
    obtain ⟨y, hy⟩ := (L.hΛ _).mp (r.out : L.Λ).2
    rw [← hy, ← coeK_mul, hw, hw, cc_mul,
      show ((((1 + t) * y : O)) : Eis) * ((x0 : Eis) * b0 q) = (y : Eis) * ((x0 : Eis) * b0 q) +
        ((fc q * k : O) : Eis) * (y : Eis) * b0 q by
        have : ((t * x0 : O) : Eis) = ((fc q * k : O) : Eis) := by rw [hk]
        simp only [coeK_mul, coeK_add, coeK_one] at this ⊢
        linear_combination (y : Eis) * b0 q * this,
      map_add, ee_add, trace_fc_mul (NeZero.ne q), ee_int, mul_one]
    ring
  have : (1 - cc χ (1 + t)) * gsum L w ((x0 : Eis) * b0 q) = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm h1
  · exact h

theorem gsum_eq {L : Lat q} {w : Eis → ℂ} (hw : ∀ a : O, w a = cc χ a) (hχ : χ.IsPrimitive)
    (x0 : O) : gsum L w ((x0 : Eis) * b0 q) = starRingEnd ℂ (cc χ x0) * gsum L w (b0 q) := by
  by_cases hx : IsCoprime x0 (fc q)
  · exact gsum_coprime χ hw hx
  · have h0 : cc χ x0 = 0 := by
      by_contra h; exact hx ((cc_ne_zero_iff χ x0).mp h)
    rw [gsum_not_coprime χ hw hχ hx, h0, map_zero, zero_mul]

end Selberg.Artin
