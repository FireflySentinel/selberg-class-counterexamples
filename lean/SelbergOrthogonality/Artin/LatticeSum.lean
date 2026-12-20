module

public import SelbergOrthogonality.Artin.Coeff
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

@[expose] public section

noncomputable section

open Finset NumberField

open scoped Classical

namespace Selberg.Artin

def I9 : Ideal O := Ideal.span {(9 : O)}

lemma I9_ne_bot : I9 ≠ ⊥ := by
  rw [I9, Ne, Ideal.span_singleton_eq_bot]
  exact nine_ne_zero

instance : Finite (O ⧸ I9) := Ideal.finiteQuotientOfFreeOfNeBot I9 I9_ne_bot

instance : Fintype (O ⧸ I9) := Fintype.ofFinite _

lemma mk_eq_iff {a b : O} : Ideal.Quotient.mk I9 a = Ideal.Quotient.mk I9 b ↔ (9 : O) ∣ a - b := by
  rw [Ideal.Quotient.eq, I9, Ideal.mem_span_singleton]

def ψq (q : O ⧸ I9) : ℂ := ψ (Quotient.out q)

lemma ψq_mk (a : O) : ψq (Ideal.Quotient.mk I9 a) = ψ a :=
  ψ_eq_of_sub_dvd (mk_eq_iff.mp (Ideal.Quotient.mk_out _))

def g3 : O := 1 + 3 * lam * ((1 : ℤ) : O)

def h3 : O := 1 - 3 * lam * ((1 : ℤ) : O)

lemma ψ_g3 : ψ g3 ≠ 1 := by
  rw [g3, ψ_one_add_three_lam_mul]
  intro h
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 3)), ZMod.injective_stdAddChar.eq_iff,
    Int.cast_one] at h
  exact one_ne_zero h

lemma sum_ψq : ∑ q : O ⧸ I9, ψq q = 0 := by
  set m := Ideal.Quotient.mk I9
  have e : m h3 * m g3 = 1 := by
    rw [← map_mul, ← map_one m, mk_eq_iff]
    exact ⟨-(lam ^ 2), by simp only [g3, h3, Int.cast_one, mul_one]; ring⟩
  have hinj : Function.Injective fun q : O ⧸ I9 => m g3 * q := by
    intro q q' h
    have h' := congrArg (fun z => m h3 * z) h
    simp only [← mul_assoc, e, one_mul] at h'
    exact h'
  have h1 := Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj)
    (fun q => ψq (m g3 * q)) ψq (fun _ => rfl)
  have h2 : ∀ q, ψq (m g3 * q) = ψ g3 * ψq q := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, ψq_mk, ψq_mk, ψ_mul]
  simp only [h2, ← mul_sum] at h1
  have h3' : (ψ g3 - 1) * ∑ q : O ⧸ I9, ψq q = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  rcases mul_eq_zero.mp h3' with h | h
  · exact absurd (sub_eq_zero.mp h) ψ_g3
  · exact h

def elt (p : ℤ × ℤ) : O := (p.1 : O) + (p.2 : O) * η

def φ (p : ℤ × ℤ) : ℂ := ψ (elt p)

def R9 : Finset (ℤ × ℤ) := Ico (0 : ℤ) 9 ×ˢ Ico (0 : ℤ) 9

lemma nine_dvd_elt {p : ℤ × ℤ} (h : (9 : O) ∣ elt p) : (9 : ℤ) ∣ p.1 ∧ (9 : ℤ) ∣ p.2 := by
  obtain ⟨b, hb⟩ := h
  have hb' := coord_spec b
  have e : (p.1 : O) + (p.2 : O) * η = ((9 * cx b : ℤ) : O) + ((9 * cy b : ℤ) : O) * η := by
    rw [show (p.1 : O) + (p.2 : O) * η = elt p from rfl, hb]
    push_cast
    linear_combination 9 * hb'
  obtain ⟨h1, h2⟩ := coord_inj e
  exact ⟨⟨cx b, h1⟩, ⟨cy b, h2⟩⟩

lemma sum_R9 (v : ℤ × ℤ) : ∑ r ∈ R9, φ (v + r) = 0 := by
  rw [← sum_ψq]
  refine Finset.sum_nbij (fun r => Ideal.Quotient.mk I9 (elt (v + r))) (fun _ _ => mem_univ _)
    ?_ ?_ ?_
  · intro r hr r' hr' h
    simp only [R9, coe_product, coe_Ico, Set.mem_prod, Set.mem_Ico] at hr hr'
    have hd := mk_eq_iff.mp h
    have e : elt (v + r) - elt (v + r') = elt (r - r') := by
      simp only [elt, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
    rw [e] at hd
    obtain ⟨h1, h2⟩ := nine_dvd_elt hd
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · intro q _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨((cx a - v.1) % 9, (cy a - v.2) % 9), ?_, ?_⟩
    · simp only [R9, coe_product, coe_Ico, Set.mem_prod, Set.mem_Ico]
      omega
    · simp only
      rw [mk_eq_iff]
      refine ⟨-(((cx a - v.1) / 9 : ℤ) : O) - (((cy a - v.2) / 9 : ℤ) : O) * η, ?_⟩
      have ha := coord_spec a
      simp only [elt, Prod.fst_add, Prod.snd_add]
      rw [Int.emod_def, Int.emod_def]
      push_cast
      linear_combination (-1 : O) * ha
  · intro r _
    exact (ψq_mk _).symm

lemma norm_sum_le_card {s : Finset (ℤ × ℤ)} {g : ℤ × ℤ → ℂ} (hg : ∀ p, ‖g p‖ ≤ 1) :
    ‖∑ p ∈ s, g p‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ s, ‖g p‖ ≤ ∑ _p ∈ s, (1 : ℝ) := sum_le_sum fun p _ => hg p
    _ = s.card := by simp

lemma mem_image_shift {E : Finset (ℤ × ℤ)} {a y : ℤ} :
    (a, y) ∈ E.image (· + ((1 : ℤ), (0 : ℤ))) ↔ (a - 1, y) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨x, y'⟩, hp, he⟩ := mem_image.mp h
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simpa using hp
  · intro h
    exact mem_image.mpr ⟨(a - 1, y), h, by simp⟩

lemma shift_row {E : Finset (ℤ × ℤ)} {Y : Finset ℤ} (hY : ∀ p ∈ E, p.2 ∈ Y)
    (hconv : ∀ x₁ x₂ x₃ y : ℤ, x₁ ≤ x₂ → x₂ ≤ x₃ → (x₁, y) ∈ E → (x₃, y) ∈ E → (x₂, y) ∈ E)
    {g : ℤ × ℤ → ℂ} (hg : ∀ p, ‖g p‖ ≤ 1) :
    ‖∑ p ∈ E, g (p + (1, 0)) - ∑ p ∈ E, g p‖ ≤ 2 * Y.card := by
  have hτ : Function.Injective (· + ((1 : ℤ), (0 : ℤ))) := fun a b h => add_right_cancel h
  rw [← sum_image (f := g) (s := E) (g := (· + ((1 : ℤ), (0 : ℤ)))) (fun a _ b _ h => hτ h),
    ← sum_sdiff_sub_sum_sdiff]
  have c1 : (E.image (· + ((1 : ℤ), (0 : ℤ))) \ E).card ≤ Y.card := by
    refine card_le_card_of_injOn Prod.snd (fun q hq => ?_) ?_
    · obtain ⟨a, y⟩ := q
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_image_shift] at hq
      exact hY (a - 1, y) hq.1
    · rintro ⟨a, y⟩ hq ⟨a', y'⟩ hq' h
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_image_shift] at hq hq'
      simp only at h
      subst h
      rcases lt_trichotomy a a' with hlt | heq | hgt
      · exact absurd (hconv (a - 1) a (a' - 1) y (by omega) (by omega) hq.1 hq'.1) hq.2
      · rw [heq]
      · exact absurd (hconv (a' - 1) a' (a - 1) y (by omega) (by omega) hq'.1 hq.1) hq'.2
  have c2 : (E \ E.image (· + ((1 : ℤ), (0 : ℤ)))).card ≤ Y.card := by
    refine card_le_card_of_injOn Prod.snd (fun q hq => ?_) ?_
    · obtain ⟨a, y⟩ := q
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_image_shift] at hq
      exact hY _ hq.1
    · rintro ⟨a, y⟩ hq ⟨a', y'⟩ hq' h
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_image_shift] at hq hq'
      simp only at h
      subst h
      rcases lt_trichotomy a a' with hlt | heq | hgt
      · exact absurd (hconv a (a' - 1) a' y (by omega) (by omega) hq.1 hq'.1) hq'.2
      · rw [heq]
      · exact absurd (hconv a' (a - 1) a y (by omega) (by omega) hq'.1 hq.1) hq.2
  have c1' : ((E.image (· + ((1 : ℤ), (0 : ℤ))) \ E).card : ℝ) ≤ Y.card := by exact_mod_cast c1
  have c2' : ((E \ E.image (· + ((1 : ℤ), (0 : ℤ)))).card : ℝ) ≤ Y.card := by exact_mod_cast c2
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sum_le_card (s := E.image (· + ((1 : ℤ), (0 : ℤ))) \ E) hg,
    norm_sum_le_card (s := E \ E.image (· + ((1 : ℤ), (0 : ℤ)))) hg]

lemma shift_col {E : Finset (ℤ × ℤ)} {X : Finset ℤ} (hX : ∀ p ∈ E, p.1 ∈ X)
    (hconv : ∀ y₁ y₂ y₃ x : ℤ, y₁ ≤ y₂ → y₂ ≤ y₃ → (x, y₁) ∈ E → (x, y₃) ∈ E → (x, y₂) ∈ E)
    {g : ℤ × ℤ → ℂ} (hg : ∀ p, ‖g p‖ ≤ 1) :
    ‖∑ p ∈ E, g (p + (0, 1)) - ∑ p ∈ E, g p‖ ≤ 2 * X.card := by
  have hs : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  have h := shift_row (E := E.image Prod.swap) (Y := X) (g := g ∘ Prod.swap)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact hX q hq)
    (fun x₁ x₂ x₃ y h12 h23 h1 h3 => by
      have h1' : (y, x₁) ∈ E := by simpa using h1
      have h3' : (y, x₃) ∈ E := by simpa using h3
      exact mem_image.mpr ⟨(y, x₂), hconv x₁ x₂ x₃ y h12 h23 h1' h3', rfl⟩)
    (fun p => hg _)
  rw [sum_image (fun a _ b _ hab => hs hab), sum_image (fun a _ b _ hab => hs hab)] at h
  have e : ∀ p : ℤ × ℤ, (g ∘ Prod.swap) (p.swap + (1, 0)) = g (p + (0, 1)) := by
    intro p
    simp only [Function.comp_apply]
    congr 1
  simpa only [e, Function.comp_apply, Prod.swap_swap] using h

lemma telescope {D : ℤ × ℤ → ℂ} {c : ℝ} (h1 : ∀ v, ‖D (v + (1, 0)) - D v‖ ≤ c)
    (h2 : ∀ v, ‖D (v + (0, 1)) - D v‖ ≤ c) (i j : ℕ) :
    ‖D ((i : ℤ), (j : ℤ)) - D 0‖ ≤ (i + j) * c := by
  have hi : ∀ i : ℕ, ‖D ((i : ℤ), 0) - D 0‖ ≤ i * c := by
    intro i
    induction i with
    | zero => simp [Prod.mk_zero_zero]
    | succ n ih =>
      have h := h1 ((n : ℤ), 0)
      have e : ((n : ℤ), (0 : ℤ)) + (1, 0) = (((n + 1 : ℕ) : ℤ), 0) := by
        simp
      rw [e] at h
      calc ‖D (((n + 1 : ℕ) : ℤ), 0) - D 0‖
          ≤ ‖D (((n + 1 : ℕ) : ℤ), 0) - D ((n : ℤ), 0)‖ + ‖D ((n : ℤ), 0) - D 0‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c + n * c := add_le_add h ih
        _ = ((n + 1 : ℕ) : ℝ) * c := by push_cast; ring
  have hj : ∀ j : ℕ, ‖D ((i : ℤ), (j : ℤ)) - D ((i : ℤ), 0)‖ ≤ j * c := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
      have h := h2 ((i : ℤ), (n : ℤ))
      have e : ((i : ℤ), (n : ℤ)) + (0, 1) = ((i : ℤ), ((n + 1 : ℕ) : ℤ)) := by
        simp
      rw [e] at h
      calc ‖D ((i : ℤ), ((n + 1 : ℕ) : ℤ)) - D ((i : ℤ), 0)‖
          ≤ ‖D ((i : ℤ), ((n + 1 : ℕ) : ℤ)) - D ((i : ℤ), (n : ℤ))‖ +
              ‖D ((i : ℤ), (n : ℤ)) - D ((i : ℤ), 0)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c + n * c := add_le_add h ih
        _ = ((n + 1 : ℕ) : ℝ) * c := by push_cast; ring
  calc ‖D ((i : ℤ), (j : ℤ)) - D 0‖
      ≤ ‖D ((i : ℤ), (j : ℤ)) - D ((i : ℤ), 0)‖ + ‖D ((i : ℤ), 0) - D 0‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ j * c + i * c := add_le_add (hj j) (hi i)
    _ = (i + j) * c := by ring

lemma card_R9 : R9.card = 81 := by
  simp [R9]

lemma norm_φ_le (p : ℤ × ℤ) : ‖φ p‖ ≤ 1 := norm_ψ_le _

lemma average_bound {E : Finset (ℤ × ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ v, ‖∑ p ∈ E, φ (p + (v + (1, 0))) - ∑ p ∈ E, φ (p + v)‖ ≤ c)
    (h2 : ∀ v, ‖∑ p ∈ E, φ (p + (v + (0, 1))) - ∑ p ∈ E, φ (p + v)‖ ≤ c) :
    ‖∑ p ∈ E, φ p‖ ≤ 16 * c := by
  set D : ℤ × ℤ → ℂ := fun v => ∑ p ∈ E, φ (p + v) with hD
  have hsum : ∑ r ∈ R9, D r = 0 := by
    simp only [hD]
    rw [sum_comm]
    exact sum_eq_zero fun p _ => sum_R9 p
  have hr : ∀ r ∈ R9, ‖D 0 - D r‖ ≤ 16 * c := by
    intro r hr
    simp only [R9, mem_product, mem_Ico] at hr
    have e : r = (((r.1.toNat : ℕ) : ℤ), ((r.2.toNat : ℕ) : ℤ)) := by
      ext <;> simp <;> omega
    have ht := telescope (D := D) h1 h2 r.1.toNat r.2.toNat
    rw [← e, norm_sub_rev] at ht
    refine ht.trans ?_
    have : ((r.1.toNat : ℕ) : ℝ) + (r.2.toNat : ℕ) ≤ 16 := by
      have : r.1.toNat + r.2.toNat ≤ 16 := by omega
      exact_mod_cast this
    nlinarith
  have hD0 : D 0 = ∑ p ∈ E, φ p := by simp [hD]
  have key : (81 : ℂ) * D 0 = ∑ r ∈ R9, (D 0 - D r) := by
    rw [sum_sub_distrib, hsum, sub_zero, sum_const, card_R9]
    simp
  have hn : ‖(81 : ℂ) * D 0‖ ≤ 81 * (16 * c) := by
    rw [key]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ R9, ‖D 0 - D r‖ ≤ ∑ _r ∈ R9, 16 * c := sum_le_sum hr
      _ = 81 * (16 * c) := by rw [sum_const, card_R9]; simp
  rw [norm_mul, show ‖(81 : ℂ)‖ = 81 by simp] at hn
  rw [← hD0]
  linarith

def Qf (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2

def Ell (N : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(N : ℤ)) N ×ˢ Icc (-(N : ℤ)) N).filter fun p => Qf p ≤ N

lemma Qf_swap (p : ℤ × ℤ) : Qf p.swap = Qf p := by
  simp only [Qf, Prod.fst_swap, Prod.snd_swap]
  ring

lemma sq_le_of_Qf {p : ℤ × ℤ} {N : ℕ} (h : Qf p ≤ N) : p.1 ^ 2 ≤ 2 * N := by
  simp only [Qf] at h
  nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.2]

lemma abs_le_of_sq_le {x : ℤ} {N : ℕ} (h : x ^ 2 ≤ 2 * N) : -(N : ℤ) ≤ x ∧ x ≤ N := by
  constructor <;> nlinarith [sq_nonneg (x + N), sq_nonneg (x - N), sq_nonneg ((N : ℤ) - 1)]

lemma mem_Ell {N : ℕ} {p : ℤ × ℤ} : p ∈ Ell N ↔ Qf p ≤ N := by
  simp only [Ell, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 := abs_le_of_sq_le (sq_le_of_Qf h)
    have h2 := abs_le_of_sq_le (sq_le_of_Qf (p := p.swap) (by rwa [Qf_swap]))
    exact ⟨⟨h1, h2⟩, h⟩

lemma Ell_conv {N : ℕ} (x₁ x₂ x₃ y : ℤ) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h1 : (x₁, y) ∈ Ell N)
    (h3 : (x₃, y) ∈ Ell N) : (x₂, y) ∈ Ell N := by
  rw [mem_Ell] at h1 h3 ⊢
  simp only [Qf] at h1 h3 ⊢
  rcases eq_or_lt_of_le (h12.trans h23) with heq | hlt
  · have : x₂ = x₁ := le_antisymm (heq ▸ h23) h12
    rw [this]
    exact h1
  · have key : (x₃ - x₁) * (x₂ ^ 2 - x₂ * y + y ^ 2) ≤ (x₃ - x₁) * N := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h23),
        mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h12),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h23)) (sub_nonneg.2 hlt.le)]
    exact le_of_mul_le_mul_left key (sub_pos.2 hlt)

lemma mem_Ell_swap {N : ℕ} {p : ℤ × ℤ} : p.swap ∈ Ell N ↔ p ∈ Ell N := by
  rw [mem_Ell, mem_Ell, Qf_swap]

def Yb (N : ℕ) : Finset ℤ := Icc (-((Nat.sqrt (2 * N) : ℕ) : ℤ)) (Nat.sqrt (2 * N))

lemma mem_Yb {N : ℕ} {x : ℤ} (h : x ^ 2 ≤ 2 * N) : x ∈ Yb N := by
  have h1 : ((x.natAbs * x.natAbs : ℕ) : ℤ) ≤ ((2 * N : ℕ) : ℤ) := by
    push_cast
    rw [abs_mul_abs_self]
    nlinarith
  have h2 := Nat.le_sqrt.mpr (by exact_mod_cast h1)
  have h3 : |x| ≤ ((Nat.sqrt (2 * N) : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  rw [Yb, mem_Icc]
  exact abs_le.mp h3

lemma card_Yb (N : ℕ) : ((Yb N).card : ℝ) = 2 * Nat.sqrt (2 * N) + 1 := by
  rw [Yb, Int.card_Icc]
  have : ((Nat.sqrt (2 * N) : ℕ) : ℤ) + 1 - -((Nat.sqrt (2 * N) : ℕ) : ℤ) =
      ((2 * Nat.sqrt (2 * N) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]
  push_cast
  ring

lemma ell_sum_le (N : ℕ) : ‖∑ p ∈ Ell N, φ p‖ ≤ 32 * (2 * Nat.sqrt (2 * N) + 1) := by
  have hY : ∀ p ∈ Ell N, p.2 ∈ Yb N := fun p hp =>
    mem_Yb (sq_le_of_Qf (p := p.swap) (by rw [Qf_swap]; exact mem_Ell.mp hp))
  have hX : ∀ p ∈ Ell N, p.1 ∈ Yb N := fun p hp => mem_Yb (sq_le_of_Qf (mem_Ell.mp hp))
  have hcol : ∀ y₁ y₂ y₃ x : ℤ, y₁ ≤ y₂ → y₂ ≤ y₃ → (x, y₁) ∈ Ell N → (x, y₃) ∈ Ell N →
      (x, y₂) ∈ Ell N := by
    intro y₁ y₂ y₃ x h12 h23 h1 h3
    rw [← mem_Ell_swap] at h1 h3 ⊢
    exact Ell_conv y₁ y₂ y₃ x h12 h23 h1 h3
  have hb := average_bound (E := Ell N) (c := 2 * (2 * Nat.sqrt (2 * N) + 1)) (by positivity)
    (fun v => by
      have h := shift_row hY Ell_conv (g := fun p => φ (p + v)) (fun p => norm_φ_le _)
      rw [← card_Yb]
      simpa only [add_assoc, add_comm (1, 0) v] using h)
    (fun v => by
      have h := shift_col hX hcol (g := fun p => φ (p + v)) (fun p => norm_φ_le _)
      rw [← card_Yb]
      simpa only [add_assoc, add_comm (0, 1) v] using h)
  linarith

def coords (a : O) : ℤ × ℤ := (cx a, cy a)

lemma elt_coords (a : O) : elt (coords a) = a := (coord_spec a).symm

lemma coords_elt (p : ℤ × ℤ) : coords (elt p) = p := by
  have h := coord_of (a := elt p) p.1 p.2 rfl
  simp [coords, h.1, h.2]

lemma nf_elt (p : ℤ × ℤ) : nf (elt p) = Qf p := by
  have h := coord_of (a := elt p) p.1 p.2 rfl
  simp only [nf, Qf, h.1, h.2]

lemma elt_zero : elt 0 = 0 := by simp [elt]

lemma φ_zero : φ 0 = 0 := by
  rw [φ, elt_zero]
  exact ψ_eq_zero.mpr (dvd_zero lam)

def U1 : Finset (ℤ × ℤ) := (Ell 1).filter fun p => IsUnit (elt p)

lemma one_mem_U1 : ((1 : ℤ), (0 : ℤ)) ∈ U1 := by
  simp only [U1, mem_filter, mem_Ell, Qf]
  refine ⟨by norm_num, ?_⟩
  simp [elt]

lemma nf_unit {a : O} (ha : IsUnit a) : nf a = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h := congrArg nf hb
  rw [nf_mul] at h
  have h1 := nf_nonneg a
  have h2 := nf_nonneg b
  have h3 : nf (1 : O) = 1 := by simpa using nf_intCast 1
  rw [h3] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h4 | h4
  · exact h4
  · omega

def Tset (N : ℕ) : Finset (Ideal O) := (Icc 1 N).biUnion idealsOfNorm

lemma mem_Tset {N : ℕ} {I : Ideal O} : I ∈ Tset N ↔ 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N := by
  simp only [Tset, mem_biUnion, mem_Icc, mem_idealsOfNorm]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro h
    exact ⟨_, h, rfl⟩

lemma gen_ne_zero {I : Ideal O} (h : 1 ≤ Ideal.absNorm I) : gen I ≠ 0 := by
  intro h0
  have := absNorm_eq_nf I
  rw [h0] at this
  have h1 : nf (0 : O) = 0 := nf_eq_zero.mpr rfl
  omega

lemma sum_Tset (g : Ideal O → ℂ) (N : ℕ) :
    ∑ I ∈ Tset N, g I = ∑ k ∈ Icc 1 N, ∑ I ∈ idealsOfNorm k, g I := by
  rw [Tset, sum_biUnion]
  intro k _ k' _ hkk'
  exact Finset.disjoint_left.mpr fun I h1 h2 =>
    hkk' ((mem_idealsOfNorm.mp h1).symm.trans (mem_idealsOfNorm.mp h2))

lemma sum_erase_gen (f : O → ℂ) (hf : ∀ (u : Oˣ) (a : O), f (u * a) = f a) (N : ℕ) :
    ∑ p ∈ (Ell N).erase 0, f (elt p) = U1.card • ∑ I ∈ Tset N, f (gen I) := by
  have hprod : ∑ x ∈ Tset N ×ˢ U1, f (gen x.1) = U1.card • ∑ I ∈ Tset N, f (gen I) := by
    rw [sum_product, smul_sum]
    exact sum_congr rfl fun I _ => by simp only [sum_const]
  rw [← hprod]
  symm
  refine Finset.sum_nbij (fun x => coords (elt x.2 * gen x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨I, u⟩ hx
    simp only [mem_product, mem_Tset, U1, mem_filter, mem_Ell] at hx
    obtain ⟨⟨hI1, hIN⟩, hu1, hu⟩ := hx
    simp only [mem_erase, mem_Ell]
    refine ⟨fun h0 => ?_, ?_⟩
    · have := congrArg elt h0
      rw [elt_coords, elt_zero] at this
      exact mul_ne_zero hu.ne_zero (gen_ne_zero hI1) this
    · rw [← nf_elt, elt_coords, nf_mul, nf_elt, ← absNorm_eq_nf, ← nf_elt, nf_unit hu]
      linarith
  · rintro ⟨I, u⟩ hx ⟨I', u'⟩ hx' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Tset, U1, mem_filter] at hx hx'
    have h' := congrArg elt h
    simp only [elt_coords] at h'
    have hI : I = I' := by
      rw [← span_gen I, ← span_gen I', ← Ideal.span_singleton_mul_left_unit hx.2.2 (gen I),
        ← Ideal.span_singleton_mul_left_unit hx'.2.2 (gen I'), h']
    subst hI
    have hu : elt u = elt u' := mul_right_cancel₀ (gen_ne_zero hx.1.1) h'
    have := congrArg coords hu
    rw [coords_elt, coords_elt] at this
    rw [this]
  · intro p hp
    simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_Ell, Set.mem_singleton_iff] at hp
    have hne : elt p ≠ 0 := by
      intro h0
      have := congrArg coords h0
      rw [coords_elt, show (0 : O) = elt 0 from elt_zero.symm, coords_elt] at this
      exact hp.2 this
    have hn : (Ideal.absNorm (Ideal.span {elt p}) : ℤ) = Qf p := by
      rw [absNorm_span, natAbs_nf, nf_elt]
    have hpos : 0 < nf (elt p) := lt_of_le_of_ne (nf_nonneg _) (Ne.symm (mt nf_eq_zero.mp hne))
    rw [nf_elt] at hpos
    have hT' : Ideal.span {elt p} ∈ Tset N := by
      rw [mem_Tset]
      constructor <;> zify <;> omega
    have hass : Associated (gen (Ideal.span {elt p})) (elt p) :=
      Ideal.span_singleton_eq_span_singleton.mp (span_gen _)
    obtain ⟨v, hv⟩ := hass
    refine ⟨(Ideal.span {elt p}, coords (v : O)), ?_, ?_⟩
    · simp only [coe_product, Set.mem_prod, mem_coe, U1, mem_filter, mem_Ell, elt_coords]
      refine ⟨hT', ?_, v.isUnit⟩
      rw [← nf_elt, elt_coords, nf_unit v.isUnit]
      norm_num
    · simp only
      rw [elt_coords, mul_comm, hv, coords_elt]
  · rintro ⟨I, u⟩ hx
    simp only [mem_product, U1, mem_filter] at hx
    simp only [elt_coords]
    obtain ⟨w, hw⟩ := hx.2.2
    rw [← hw, hf]

lemma sum_erase_eq (N : ℕ) :
    ∑ p ∈ (Ell N).erase 0, φ p = U1.card • ∑ k ∈ Icc 1 N, bcoef k := by
  rw [show ∑ k ∈ Icc 1 N, bcoef k = ∑ I ∈ Tset N, ψ (gen I) from (sum_Tset _ N).symm]
  exact sum_erase_gen ψ ψ_unit_mul N

theorem bcoef_partial_le (N : ℕ) :
    ‖∑ k ∈ Icc 1 N, bcoef k‖ ≤ 32 * (2 * Nat.sqrt (2 * N) + 1) := by
  have h := sum_erase_eq N
  rw [sum_erase _ φ_zero] at h
  have hU : 1 ≤ U1.card := card_pos.mpr ⟨_, one_mem_U1⟩
  have hb := ell_sum_le N
  rw [h, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hb
  have hU' : (1 : ℝ) ≤ U1.card := by exact_mod_cast hU
  nlinarith [norm_nonneg (∑ k ∈ Icc 1 N, bcoef k)]

theorem bcoef_partial_rpow (N : ℕ) :
    ‖∑ k ∈ Icc 1 N, bcoef k‖ ≤ 160 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  refine (bcoef_partial_le N).trans ?_
  have h1 : ((Nat.sqrt (2 * N) : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h3 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  rw [← Real.sqrt_eq_rpow]
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

end Selberg.Artin
