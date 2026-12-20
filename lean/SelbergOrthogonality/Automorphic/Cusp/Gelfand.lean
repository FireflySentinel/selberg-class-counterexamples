module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Group

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.Cusp

variable {G : Type*} [Group G] (K : Subgroup G)

def IsReps (A : Set G) (R : Finset G) : Prop :=
  (∀ r ∈ R, r ∈ A) ∧ ∀ a ∈ A, ∃! r, r ∈ R ∧ r⁻¹ * a ∈ K

def BiInv (A : Set G) : Prop := ∀ a ∈ A, ∀ k ∈ K, ∀ k' ∈ K, k * a * k' ∈ A

open Classical in
def cnt (R : Finset G) (B : Set G) (y : G) : ℕ := (R.filter fun r => r⁻¹ * y ∈ B).card

structure Gelfand (τ : G → G) : Prop where
  mul : ∀ a b, τ (a * b) = τ b * τ a
  invol : ∀ a, τ (τ a) = a
  mem : ∀ k ∈ K, τ k ∈ K
  cartan : ∀ y, ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ d, τ d = d ∧ y = k₁ * d * k₂

variable {K}

theorem IsReps.eq {A : Set G} {R : Finset G} (hR : IsReps K A R) {r r' : G} (hr : r ∈ R)
    (hr' : r' ∈ R) (h : r⁻¹ * r' ∈ K) : r = r' :=
  (hR.2 r' (hR.1 r' hr')).unique ⟨hr, h⟩ ⟨hr', by rw [inv_mul_cancel]; exact K.one_mem⟩

theorem BiInv.mul_right {A : Set G} (hA : BiInv K A) {a : G} (ha : a ∈ A) {k : G} (hk : k ∈ K) :
    a * k ∈ A := by
  simpa using hA a ha 1 K.one_mem k hk

theorem BiInv.mul_left {A : Set G} (hA : BiInv K A) {a : G} (ha : a ∈ A) {k : G} (hk : k ∈ K) :
    k * a ∈ A := by
  simpa using hA a ha k hk 1 K.one_mem

open Classical in
theorem card_fiber {B : Set G} {S : Finset G} (hB : BiInv K B) (hS : IsReps K B S) (z : G) :
    (S.filter fun s => s⁻¹ * z ∈ K).card = if z ∈ B then 1 else 0 := by
  split_ifs with hz
  · obtain ⟨s, ⟨hs, hsz⟩, hu⟩ := hS.2 z hz
    rw [Finset.card_eq_one]
    refine ⟨s, Finset.ext fun t => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ht => hu t ht, fun ht => ht ▸ ⟨hs, hsz⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hsz
    apply hz
    simpa using hB.mul_right (hS.1 s hs) hsz

open Classical in
theorem card_le_filter {A : Set G} {R : Finset G} (hR : IsReps K A R)
    (P : G → Prop) (hP : ∀ g, ∀ k ∈ K, P (g * k) → P g) (Q : Finset G)
    (hQA : ∀ q ∈ Q, q ∈ A) (hQP : ∀ q ∈ Q, P q)
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, q⁻¹ * q' ∈ K → q = q') : Q.card ≤ (R.filter P).card := by
  have : ∀ q ∈ Q, ∃ r, r ∈ R ∧ r⁻¹ * q ∈ K := fun q hq => (hR.2 q (hQA q hq)).exists
  choose! f hf using this
  refine Finset.card_le_card_of_injOn f (by
    intro q hq
    refine Finset.mem_filter.mpr ⟨(hf q hq).1, ?_⟩
    have h1 : P (f q * ((f q)⁻¹ * q)) := by rw [mul_inv_cancel_left]; exact hQP q hq
    exact hP (f q) _ (hf q hq).2 h1) (by
    intro q hq q' hq' he
    apply hQ q hq q' hq'
    have h1 := (hf q hq).2
    have h2 := (hf q' hq').2
    have e : q⁻¹ * q' = ((f q)⁻¹ * q)⁻¹ * ((f q')⁻¹ * q') := by rw [he]; group
    rw [e]
    exact K.mul_mem (K.inv_mem h1) h2)

theorem cnt_mul_right {B : Set G} (hB : BiInv K B) (R : Finset G) (y : G) {k : G} (hk : k ∈ K) :
    cnt R B (y * k) = cnt R B y := by
  classical
  unfold cnt
  congr 1
  refine Finset.filter_congr fun r _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := hB.mul_right h (K.inv_mem hk)
    rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this
  · have := hB.mul_right h hk
    rwa [mul_assoc] at this

theorem cnt_mul_left_le {A B : Set G} (hA : BiInv K A) (hB : BiInv K B) {R : Finset G}
    (hR : IsReps K A R) (y : G) {k : G} (hk : k ∈ K) : cnt R B (k * y) ≤ cnt R B y := by
  classical
  unfold cnt
  have hinj : Function.Injective fun r : G => k⁻¹ * r := mul_right_injective k⁻¹
  rw [← Finset.card_image_of_injective _ hinj]
  refine card_le_filter hR (fun q => q⁻¹ * y ∈ B) (fun g k' hk' h => ?_) _ (fun q hq => ?_)
    (fun q hq => ?_) (fun q hq q' hq' h => ?_)
  · have := hB.mul_left h hk'
    simpa [mul_assoc] using this
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact hA.mul_left (hR.1 r (Finset.mem_filter.mp hr).1) (K.inv_mem hk)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    have := (Finset.mem_filter.mp hr).2
    simpa [mul_assoc] using this
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hq'
    have e : (k⁻¹ * r)⁻¹ * (k⁻¹ * r') = r⁻¹ * r' := by group
    rw [e] at h
    rw [hR.eq (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr').1 h]

theorem cnt_mul_left {A B : Set G} (hA : BiInv K A) (hB : BiInv K B) {R : Finset G}
    (hR : IsReps K A R) (y : G) {k : G} (hk : k ∈ K) : cnt R B (k * y) = cnt R B y := by
  refine le_antisymm (cnt_mul_left_le hA hB hR y hk) ?_
  have := cnt_mul_left_le hA hB hR (k * y) (K.inv_mem hk)
  rwa [inv_mul_cancel_left] at this

section Gel

variable {τ : G → G} (hτ : Gelfand K τ)
include hτ

theorem Gelfand.one : τ 1 = 1 := by
  have h := hτ.mul 1 1
  rw [one_mul] at h
  exact left_eq_mul.mp h

theorem Gelfand.inv (a : G) : τ a⁻¹ = (τ a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hτ.mul, mul_inv_cancel, hτ.one]

theorem Gelfand.injective : Function.Injective τ := fun a b h => by
  rw [← hτ.invol a, h, hτ.invol]

theorem Gelfand.mem_iff {k : G} : τ k ∈ K ↔ k ∈ K :=
  ⟨fun h => hτ.invol k ▸ hτ.mem _ h, hτ.mem k⟩

theorem Gelfand.stable {A : Set G} (hA : BiInv K A) {a : G} (ha : a ∈ A) : τ a ∈ A := by
  obtain ⟨k₁, hk₁, k₂, hk₂, d, hd, rfl⟩ := hτ.cartan a
  have hdA : d ∈ A := by
    have := hA _ ha k₁⁻¹ (K.inv_mem hk₁) k₂⁻¹ (K.inv_mem hk₂)
    simpa [mul_assoc] using this
  rw [hτ.mul, hτ.mul, hd, ← mul_assoc]
  exact hA d hdA _ (hτ.mem _ hk₂) _ (hτ.mem _ hk₁)

theorem cnt_tau_le {A B : Set G} (hA : BiInv K A) (hB : BiInv K B) {R S : Finset G}
    (hR : IsReps K A R) (hS : IsReps K B S) (y : G) : cnt R B y ≤ cnt S A (τ y) := by
  classical
  unfold cnt
  have hinj : Set.InjOn (fun r : G => τ (r⁻¹ * y)) (R.filter fun r => r⁻¹ * y ∈ B) := by
    intro r _ r' _ h
    have := hτ.injective h
    simpa using this
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_filter hS (fun q => q⁻¹ * τ y ∈ A) (fun g k hk h => ?_) _ (fun q hq => ?_)
    (fun q hq => ?_) (fun q hq q' hq' h => ?_)
  · have := hA.mul_left h hk
    simpa [mul_assoc] using this
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact hτ.stable hB (Finset.mem_filter.mp hr).2
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    have e : (τ (r⁻¹ * y))⁻¹ * τ y = τ r := by
      rw [← hτ.inv, ← hτ.mul]
      congr 1
      group
    show (τ (r⁻¹ * y))⁻¹ * τ y ∈ A
    rw [e]
    exact hτ.stable hA (hR.1 r (Finset.mem_filter.mp hr).1)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hq'
    have e : (τ (r⁻¹ * y))⁻¹ * τ (r'⁻¹ * y) = τ (r'⁻¹ * r) := by
      rw [← hτ.inv, ← hτ.mul]
      congr 1
      group
    rw [e, hτ.mem_iff] at h
    rw [hR.eq (Finset.mem_filter.mp hr').1 (Finset.mem_filter.mp hr).1 h]

theorem cnt_eq {A B : Set G} (hA : BiInv K A) (hB : BiInv K B) {R S : Finset G}
    (hR : IsReps K A R) (hS : IsReps K B S) (y : G) : cnt R B y = cnt S A y := by
  have h1 := cnt_tau_le hτ hA hB hR hS y
  have h2 := cnt_tau_le hτ hB hA hS hR (τ y)
  rw [hτ.invol] at h2
  have e : cnt S A (τ y) = cnt S A y := by
    obtain ⟨k₁, hk₁, k₂, hk₂, d, hd, rfl⟩ := hτ.cartan y
    rw [hτ.mul, hτ.mul, hd, ← mul_assoc, cnt_mul_right hA _ _ (hτ.mem _ hk₁),
      cnt_mul_left hB hA hS _ (hτ.mem _ hk₂), cnt_mul_right hA _ _ hk₂,
      cnt_mul_left hB hA hS _ hk₁]
  rw [← e]
  exact le_antisymm h1 h2

end Gel

open Classical in
theorem card_prod_fiber {B : Set G} (hB : BiInv K B) {R S : Finset G} (hS : IsReps K B S)
    (y : G) : ((R ×ˢ S).filter fun x => (QuotientGroup.mk (x.1 * x.2) : G ⧸ K) =
      QuotientGroup.mk y).card = cnt R B y := by
  rw [Finset.card_filter, Finset.sum_product, cnt, Finset.card_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.card_filter]
  have e : (S.filter fun s => (QuotientGroup.mk (r * s) : G ⧸ K) = QuotientGroup.mk y) =
      S.filter fun s => s⁻¹ * (r⁻¹ * y) ∈ K := by
    refine Finset.filter_congr fun s _ => ?_
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc]
  rw [e, card_fiber hB hS]

theorem hecke_comm {M : Type*} [AddCommMonoid M] {τ : G → G} (hτ : Gelfand K τ) {A B : Set G}
    (hA : BiInv K A) (hB : BiInv K B) {R S : Finset G} (hR : IsReps K A R) (hS : IsReps K B S)
    (Φ : G → M) (hΦ : ∀ g, ∀ k ∈ K, Φ (g * k) = Φ g) :
    ∑ r ∈ R, ∑ s ∈ S, Φ (r * s) = ∑ s ∈ S, ∑ r ∈ R, Φ (s * r) := by
  classical
  have hout : ∀ t, Φ ((QuotientGroup.mk t : G ⧸ K).out) = Φ t := fun t => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K t
    rw [e, hΦ t h h.2]
  set Ψ : G ⧸ K → M := fun q => Φ q.out
  set h : G × G → G ⧸ K := fun x => QuotientGroup.mk (x.1 * x.2)
  have e1 : ∀ X : Finset (G × G), ∑ x ∈ X, Φ (x.1 * x.2) =
      ∑ q ∈ X.image h, #{x ∈ X | h x = q} • Ψ q := fun X => by
    rw [← Finset.sum_comp]
    exact Finset.sum_congr rfl fun x _ => (hout _).symm
  have hc : ∀ q, #{x ∈ R ×ˢ S | h x = q} = #{x ∈ S ×ˢ R | h x = q} := fun q => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [card_prod_fiber hB hS, card_prod_fiber hA hR]
    exact cnt_eq hτ hA hB hR hS y
  have hi : (R ×ˢ S).image h = (S ×ˢ R).image h := by
    ext q
    rw [Finset.mem_image, Finset.mem_image]
    have h1 := hc q
    constructor
    · rintro ⟨x, hx, hxq⟩
      have : 0 < #{x ∈ S ×ˢ R | h x = q} := by
        rw [← h1]
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxq⟩⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp this
      exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
    · rintro ⟨x, hx, hxq⟩
      have : 0 < #{x ∈ R ×ˢ S | h x = q} := by
        rw [h1]
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxq⟩⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp this
      exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  rw [← Finset.sum_product' (f := fun r s => Φ (r * s)), ← Finset.sum_product' (f := fun s r => Φ (s * r)),
    e1, e1, hi]
  exact Finset.sum_congr rfl fun q _ => by rw [hc q]

open Classical in
theorem filter_translate_le {N : Subgroup G} {A : Set G} {Q : Finset G} (hQ : IsReps N A Q)
    (P : G → Prop) (hP : ∀ g, ∀ k ∈ N, P (g * k) → P g) {κ : G} (hκ : ∀ a ∈ A, κ⁻¹ * a ∈ A) :
    (Q.filter fun q => P (κ⁻¹ * q)).card ≤ (Q.filter P).card := by
  rw [← Finset.card_image_of_injective _ (mul_right_injective κ⁻¹)]
  refine card_le_filter hQ P hP _ (fun q hq => ?_) (fun q hq => ?_) (fun q hq q' hq' h => ?_)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact hκ r (hQ.1 r (Finset.mem_filter.mp hr).1)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hr).2
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hq'
    have e : (κ⁻¹ * r)⁻¹ * (κ⁻¹ * r') = r⁻¹ * r' := by group
    rw [e] at h
    rw [hQ.eq (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr').1 h]

open Classical in
theorem filter_translate {N : Subgroup G} {Q : Finset G} (hQ : IsReps N (K : Set G) Q)
    (P : G → Prop) (hP : ∀ g, ∀ k ∈ N, P (g * k) → P g) {κ : G} (hκ : κ ∈ K) :
    (Q.filter fun q => P (κ⁻¹ * q)).card = (Q.filter P).card := by
  refine le_antisymm (filter_translate_le hQ P hP fun a ha => K.mul_mem (K.inv_mem hκ) ha) ?_
  have h := filter_translate_le hQ (fun q => P (κ⁻¹ * q)) (fun g k hk h => hP _ k hk (by
    rwa [mul_assoc])) (κ := κ⁻¹) fun a ha => by rw [inv_inv]; exact K.mul_mem hκ ha
  simpa only [inv_inv, inv_mul_cancel_left] using h

def dcoset (K : Subgroup G) (g : G) : Set G := {x | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * g * k₂}

theorem biInv_dcoset (g : G) : BiInv K (dcoset K g) := by
  rintro a ⟨k₁, h1, k₂, h2, rfl⟩ k hk k' hk'
  exact ⟨k * k₁, K.mul_mem hk h1, k₂ * k', K.mul_mem h2 hk', by group⟩

open Classical in
theorem sum_avg {M : Type*} [AddCommMonoid M] {N : Subgroup G} {g : G}
    (hN : ∀ u ∈ N, g⁻¹ * u * g ∈ K) {Q S : Finset G} (hQ : IsReps N (K : Set G) Q)
    (hS : IsReps K (dcoset K g) S) (X : G → M) (hX : ∀ x, ∀ k ∈ K, X (x * k) = X x) :
    ∑ q ∈ Q, X (q * g) = (Q.filter fun q => g⁻¹ * q * g ∈ K).card • ∑ s ∈ S, X s := by
  have hex : ∀ q ∈ Q, ∃ s, s ∈ S ∧ s⁻¹ * (q * g) ∈ K := fun q hq =>
    (hS.2 _ ⟨q, hQ.1 q hq, 1, K.one_mem, by rw [mul_one]⟩).exists
  choose! f hf using hex
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S) (fun q hq => (hf q hq).1),
    ← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e1 : ∀ q ∈ Q.filter (fun q => f q = s), X (q * g) = X s := fun q hq => by
    obtain ⟨hq', rfl⟩ := Finset.mem_filter.mp hq
    have := hX (f q) _ (hf q hq').2
    rwa [mul_inv_cancel_left] at this
  rw [Finset.sum_congr rfl e1, Finset.sum_const]
  congr 1
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := hS.1 s hs
  have e2 : Q.filter (fun q => f q = κ * g * κ') = Q.filter (fun q => g⁻¹ * (κ⁻¹ * q) * g ∈ K) := by
    refine Finset.filter_congr fun q hq => ⟨fun h => ?_, fun h => ?_⟩
    · have := K.mul_mem (h ▸ (hf q hq).2) (K.inv_mem hκ')
      have e : (κ * g * κ')⁻¹ * (q * g) * κ'⁻¹ = κ'⁻¹ * (g⁻¹ * (κ⁻¹ * q) * g) * κ'⁻¹ := by group
      rw [e] at this
      have := K.mul_mem (K.mul_mem hκ' this) hκ'
      simpa [mul_assoc] using this
    · refine hS.eq (hf q hq).1 hs ?_
      have h3 : (κ * g * κ')⁻¹ * (q * g) ∈ K := by
        have e : (κ * g * κ')⁻¹ * (q * g) = κ'⁻¹ * (g⁻¹ * (κ⁻¹ * q) * g) := by group
        rw [e]
        exact K.mul_mem (K.inv_mem hκ') h
      have e : (f q)⁻¹ * (κ * g * κ') = ((f q)⁻¹ * (q * g)) * ((κ * g * κ')⁻¹ * (q * g))⁻¹ := by group
      rw [e]
      exact K.mul_mem (hf q hq).2 (K.inv_mem h3)
  rw [e2]
  exact filter_translate hQ (fun x => g⁻¹ * x * g ∈ K) (fun x k hk h => by
    have e : g⁻¹ * x * g = (g⁻¹ * (x * k) * g) * (g⁻¹ * k * g)⁻¹ := by group
    rw [e]
    exact K.mul_mem h (K.inv_mem (hN k hk))) hκ

theorem sum_reps_eq {M : Type*} [AddCommMonoid M] {A : Set G} {R R' : Finset G}
    (hR : IsReps K A R) (hR' : IsReps K A R') (X : G → M) (hX : ∀ x, ∀ k ∈ K, X (x * k) = X x) :
    ∑ r ∈ R, X r = ∑ r ∈ R', X r := by
  have h1 : ∀ r ∈ R, ∃ r', r' ∈ R' ∧ r'⁻¹ * r ∈ K := fun r hr => (hR'.2 r (hR.1 r hr)).exists
  have h2 : ∀ r ∈ R', ∃ r', r' ∈ R ∧ r'⁻¹ * r ∈ K := fun r hr => (hR.2 r (hR'.1 r hr)).exists
  choose! f hf using h1
  choose! f' hf' using h2
  refine Finset.sum_bij' (fun r _ => f r) (fun r _ => f' r) (fun r hr => (hf r hr).1)
    (fun r hr => (hf' r hr).1) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_)
  · refine (hR.eq hr (hf' _ (hf r hr).1).1 ?_).symm
    have e : (f' (f r))⁻¹ * r = ((f' (f r))⁻¹ * f r) * ((f r)⁻¹ * r) := by group
    have := K.mul_mem (hf' _ (hf r hr).1).2 (hf r hr).2
    rw [← e] at this
    have := K.inv_mem this
    rwa [mul_inv_rev, inv_inv] at this
  · refine (hR'.eq hr (hf _ (hf' r hr).1).1 ?_).symm
    have e : (f (f' r))⁻¹ * r = ((f (f' r))⁻¹ * f' r) * ((f' r)⁻¹ * r) := by group
    have := K.mul_mem (hf _ (hf' r hr).1).2 (hf' r hr).2
    rw [← e] at this
    have := K.inv_mem this
    rwa [mul_inv_rev, inv_inv] at this
  · have := hX (f r) _ (hf r hr).2
    rw [mul_inv_cancel_left] at this
    exact this

theorem exists_reps_of_cover {A : Set G} (T : Finset G) (hTA : ∀ t ∈ T, t ∈ A)
    (hcov : ∀ a ∈ A, ∃ t ∈ T, t⁻¹ * a ∈ K) : ∃ S, IsReps K A S := by
  classical
  let c : G ⧸ K → G := fun q => if h : ∃ t ∈ T, (QuotientGroup.mk t : G ⧸ K) = q then h.choose else 1
  have hc : ∀ t ∈ T, c (QuotientGroup.mk t) ∈ T ∧
      (QuotientGroup.mk (c (QuotientGroup.mk t)) : G ⧸ K) = QuotientGroup.mk t := fun t ht => by
    have h : ∃ t' ∈ T, (QuotientGroup.mk t' : G ⧸ K) = QuotientGroup.mk t := ⟨t, ht, rfl⟩
    simp only [c, h, dite_true]
    exact h.choose_spec
  refine ⟨(T.image (QuotientGroup.mk : G → G ⧸ K)).image c, fun s hs => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact hTA _ (hc t ht).1
  · obtain ⟨t, ht, hta⟩ := hcov a ha
    refine ⟨c (QuotientGroup.mk t), ⟨Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨t, ht, rfl⟩, rfl⟩,
      ?_⟩, fun s ⟨hs, hsa⟩ => ?_⟩
    · have e := (hc t ht).2
      rw [QuotientGroup.eq] at e
      have := K.mul_mem e hta
      rwa [mul_assoc, mul_inv_cancel_left] at this
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hq
      have e1 := (hc t' ht').2
      have e2 : (QuotientGroup.mk t' : G ⧸ K) = QuotientGroup.mk t := by
        rw [← e1, QuotientGroup.eq]
        have := K.mul_mem hsa (K.inv_mem hta)
        rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
      rw [e2]

end Selberg.Automorphic.Cusp
