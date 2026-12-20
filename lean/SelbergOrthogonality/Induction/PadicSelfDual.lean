module

public import SelbergOrthogonality.Induction.PadicHaar

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

structure IsPaired {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : Prop where
  hm : 2 * m ≤ n
  unit : ∀ i, ‖α i‖ = 1
  pair_mul : ∀ r : Fin m, α ⟨2 * r.val, by omega⟩ * α ⟨2 * r.val + 1, by omega⟩ = 1
  pair_ne : ∀ r : Fin m, (α ⟨2 * r.val, by omega⟩) ^ 2 ≠ 1
  tail_inv : ∀ i : Fin n, 2 * m ≤ i.val → (α i)⁻¹ = α i

theorem unit_inv_eq_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = starRingEnd ℂ z := by
  have h1 : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hz]
    norm_num
  exact inv_eq_of_mul_eq_one_right h1

theorem unit_inv_im {z : ℂ} (hz : ‖z‖ = 1) : (z⁻¹).im = -z.im := by
  rw [unit_inv_eq_conj hz, Complex.conj_im]

theorem flatMap_pair_coe (l : List ℂ) :
    ((l.flatMap fun z => [z, z⁻¹] : List ℂ) : Multiset ℂ) =
      (l : Multiset ℂ) + (l : Multiset ℂ).map (·⁻¹) := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    change z ::ₘ z⁻¹ ::ₘ ((zs.flatMap fun z => [z, z⁻¹] : List ℂ) : Multiset ℂ) =
      (z ::ₘ (zs : Multiset ℂ)) + (z ::ₘ (zs : Multiset ℂ)).map (·⁻¹)
    rw [ih, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]

theorem flatMap_pair_length (l : List ℂ) :
    (l.flatMap fun z => [z, z⁻¹]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    omega

theorem flatMap_pair_get_even (l : List ℂ) (r : ℕ) (hr : r < l.length) :
    (l.flatMap fun z => [z, z⁻¹])[2 * r]'(by rw [flatMap_pair_length]; omega) = l[r] := by
  induction l generalizing r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons z zs ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hr' : r < zs.length := by simpa using hr
      have h1 := ih r hr'
      simpa [Nat.mul_succ, Nat.add_assoc] using h1

theorem flatMap_pair_get_odd (l : List ℂ) (r : ℕ) (hr : r < l.length) :
    (l.flatMap fun z => [z, z⁻¹])[2 * r + 1]'(by rw [flatMap_pair_length]; omega) = (l[r])⁻¹ := by
  induction l generalizing r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons z zs ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hr' : r < zs.length := by simpa using hr
      have h1 := ih r hr'
      simpa [Nat.mul_succ, Nat.add_assoc] using h1

theorem exists_paired_ordering {n : ℕ} {S : Multiset ℂ} (hcard : S.card = n)
    (hunit : ∀ z ∈ S, ‖z‖ = 1) (hinv : S.map (·⁻¹) = S) :
    ∃ (α : Fin n → ℂ) (m : ℕ), univ.val.map α = S ∧ IsPaired α m := by
  classical
  let Spos : Multiset ℂ := S.filter fun z => 0 < z.im
  let Sneg : Multiset ℂ := S.filter fun z => z.im < 0
  let Sreal : Multiset ℂ := S.filter fun z => z.im = 0
  have hneg : Sneg = Spos.map (·⁻¹) := by
    have h1 : Sneg = (S.map (·⁻¹)).filter fun z => z.im < 0 := by rw [hinv]
    rw [h1, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun z hz => ?_
    simp only [Function.comp_apply, unit_inv_im (hunit z hz), neg_lt_zero]
  have hsplit : Spos + Sneg + Sreal = S := by
    refine Multiset.ext.mpr fun z => ?_
    simp only [Multiset.count_add, Spos, Sneg, Sreal, Multiset.count_filter]
    rcases lt_trichotomy (0 : ℝ) z.im with h | h | h
    · have h1 : ¬ z.im < 0 := by linarith
      have h2 : ¬ z.im = 0 := by linarith
      simp [h, h1, h2]
    · simp [h.symm]
    · have h1 : ¬ (0 : ℝ) < z.im := by linarith
      have h2 : ¬ z.im = 0 := by linarith
      simp [h1, h, h2]
  let lpos : List ℂ := Spos.toList
  let lreal : List ℂ := Sreal.toList
  have hlpos : (lpos : Multiset ℂ) = Spos := Multiset.coe_toList Spos
  have hlreal : (lreal : Multiset ℂ) = Sreal := Multiset.coe_toList Sreal
  let lpair : List ℂ := lpos.flatMap fun z => [z, z⁻¹]
  let l : List ℂ := lpair ++ lreal
  have hl_coe : (l : Multiset ℂ) = S := by
    change ((lpair ++ lreal : List ℂ) : Multiset ℂ) = S
    rw [← Multiset.coe_add, flatMap_pair_coe, hlpos, hlreal, ← hneg, hsplit]
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl_coe, hcard]
  have hm : 2 * lpos.length ≤ n := by
    have h1 : lpair.length = 2 * lpos.length := flatMap_pair_length lpos
    have h2 : lpair.length ≤ l.length := by simp [l]
    omega
  let α : Fin n → ℂ := fun i => l[i.val]'(by omega)
  have hmap : univ.val.map α = S := by
    have h1 : List.ofFn α = l := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp [α]
    have h2 : univ.val = ((List.finRange n : List (Fin n)) : Multiset (Fin n)) := rfl
    rw [h2, Multiset.map_coe, ← List.ofFn_eq_map, h1, hl_coe]
  refine ⟨α, lpos.length, hmap, ⟨hm, fun i => ?_, fun r => ?_, fun r => ?_, fun i hi => ?_⟩⟩
  · apply hunit
    rw [← hmap]
    exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
  · have he : α ⟨2 * r.val, by omega⟩ = lpos[r.val] := by
      simp only [α, l]
      rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
      exact flatMap_pair_get_even lpos r.val r.isLt
    have ho : α ⟨2 * r.val + 1, by omega⟩ = (lpos[r.val])⁻¹ := by
      simp only [α, l]
      rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
      exact flatMap_pair_get_odd lpos r.val r.isLt
    have hmem : lpos[r.val] ∈ S := by
      have hm1 : lpos[r.val] ∈ Spos := by
        rw [← hlpos]
        exact Multiset.mem_coe.mpr (List.getElem_mem r.isLt)
      exact (Multiset.mem_filter.mp hm1).1
    have hnz : lpos[r.val] ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hunit _ hmem]; exact one_ne_zero)
    rw [he, ho, mul_inv_cancel₀ hnz]
  · have he : α ⟨2 * r.val, by omega⟩ = lpos[r.val] := by
      simp only [α, l]
      rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
      exact flatMap_pair_get_even lpos r.val r.isLt
    have hm1 : lpos[r.val] ∈ Spos := by
      rw [← hlpos]
      exact Multiset.mem_coe.mpr (List.getElem_mem r.isLt)
    obtain ⟨hmem, him⟩ := Multiset.mem_filter.mp hm1
    rw [he]
    intro hsq
    have hinv_eq : (lpos[r.val])⁻¹ = lpos[r.val] :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
    have h1 := congrArg Complex.im hinv_eq
    rw [unit_inv_im (hunit _ hmem)] at h1
    linarith
  · have hpl : lpair.length = 2 * lpos.length := flatMap_pair_length lpos
    have hget : α i = lreal[i.val - 2 * lpos.length]'(by
        have hlen' : lpair.length + lreal.length = n := by simpa [l] using hlen
        omega) := by
      simp only [α, l]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    have hm1 : α i ∈ Sreal := by
      rw [hget, ← hlreal]
      exact Multiset.mem_coe.mpr (List.getElem_mem _)
    obtain ⟨hmem, him⟩ := Multiset.mem_filter.mp hm1
    rw [unit_inv_eq_conj (hunit _ hmem)]
    apply Complex.ext
    · simp
    · simp [him]

section PadicIntIntegral

variable {p n : ℕ} [Fact p.Prime]

instance secondCountablePadicInt : SecondCountableTopology ℤ_[p] :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance secondCountableMultPadicInt : SecondCountableTopology (Multiplicative ℤ_[p]) :=
  secondCountablePadicInt

def zpVal (t : Multiplicative ℤ_[p]) : ℚ_[p] := (Multiplicative.toAdd t).val

theorem zpVal_mul (a b : Multiplicative ℤ_[p]) : zpVal (a * b) = zpVal a + zpVal b := rfl

theorem zpVal_ofAdd (a : ℤ_[p]) : zpVal (Multiplicative.ofAdd a) = a.val := rfl

theorem zpVal_norm_le (t : Multiplicative ℤ_[p]) : ‖zpVal t‖ ≤ 1 := (Multiplicative.toAdd t).property

theorem zpVal_cont : Continuous (zpVal (p := p)) := continuous_subtype_val

def padicBallInt (p : ℕ) [Fact p.Prime] (k : ℤ) (φ : ℚ_[p] → ℂ) : ℂ :=
  (p : ℂ) ^ k * avg (fun t : Multiplicative ℤ_[p] => φ ((p : ℚ_[p]) ^ (-k) * zpVal t))

theorem padicBallInt_const (k : ℤ) (c : ℂ) :
    padicBallInt p k (fun _ => c) = (p : ℂ) ^ k * c := by
  unfold padicBallInt
  rw [avg_const]

theorem padicBallInt_mul_left (k : ℤ) (c : ℂ) (φ : ℚ_[p] → ℂ) :
    padicBallInt p k (fun x => c * φ x) = c * padicBallInt p k φ := by
  unfold padicBallInt
  rw [avg_mul]
  ring

theorem padicBallInt_add (k : ℤ) {φ₁ φ₂ : ℚ_[p] → ℂ} (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) :
    padicBallInt p k (fun x => φ₁ x + φ₂ x) = padicBallInt p k φ₁ + padicBallInt p k φ₂ := by
  unfold padicBallInt
  have hc1 : Continuous (fun t : Multiplicative ℤ_[p] => φ₁ ((p : ℚ_[p]) ^ (-k) * zpVal t)) :=
    h₁.comp (continuous_const.mul zpVal_cont)
  have hc2 : Continuous (fun t : Multiplicative ℤ_[p] => φ₂ ((p : ℚ_[p]) ^ (-k) * zpVal t)) :=
    h₂.comp (continuous_const.mul zpVal_cont)
  have hsum := avg_sum ({true, false} : Finset Bool)
    (fun (b : Bool) (t : Multiplicative ℤ_[p]) =>
      if b then φ₁ ((p : ℚ_[p]) ^ (-k) * zpVal t) else φ₂ ((p : ℚ_[p]) ^ (-k) * zpVal t))
    (fun b => by cases b; exact hc2; exact hc1)
  simp only [Finset.sum_pair (by decide : true ≠ false), ↓reduceIte, Bool.false_eq_true] at hsum
  rw [hsum, mul_add]

theorem padicBallInt_congr (k : ℤ) {φ₁ φ₂ : ℚ_[p] → ℂ}
    (h : ∀ x : ℚ_[p], ‖x‖ ≤ (p : ℝ) ^ k → φ₁ x = φ₂ x) :
    padicBallInt p k φ₁ = padicBallInt p k φ₂ := by
  unfold padicBallInt
  congr 1
  have heq : (fun t : Multiplicative ℤ_[p] => φ₁ ((p : ℚ_[p]) ^ (-k) * zpVal t)) =
      fun t : Multiplicative ℤ_[p] => φ₂ ((p : ℚ_[p]) ^ (-k) * zpVal t) := by
    funext t
    apply h
    rw [norm_mul, Padic.norm_p_zpow, neg_neg]
    exact mul_le_of_le_one_right (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
      (zpVal_norm_le t)
  rw [heq]

theorem padicBallInt_add_right (k : ℤ) {y : ℚ_[p]} (hy : ‖y‖ ≤ (p : ℝ) ^ k) (φ : ℚ_[p] → ℂ) :
    padicBallInt p k (fun x => φ (x + y)) = padicBallInt p k φ := by
  unfold padicBallInt
  congr 1
  have ha_le : ‖(p : ℚ_[p]) ^ k * y‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_zpow]
    calc (p : ℝ) ^ (-k) * ‖y‖ ≤ (p : ℝ) ^ (-k) * (p : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hy (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
      _ = 1 := by rw [← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), neg_add_cancel,
          zpow_zero]
  let a : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * y, ha_le⟩
  have heq : (fun t : Multiplicative ℤ_[p] => φ ((p : ℚ_[p]) ^ (-k) * zpVal t + y)) =
      fun t : Multiplicative ℤ_[p] => φ ((p : ℚ_[p]) ^ (-k) * zpVal (Multiplicative.ofAdd a * t)) := by
    funext t
    congr 1
    rw [zpVal_mul, zpVal_ofAdd, mul_add]
    have h1 : (p : ℚ_[p]) ^ (-k) * a.val = y := by
      change (p : ℚ_[p]) ^ (-k) * ((p : ℚ_[p]) ^ k * y) = y
      rw [← mul_assoc, ← zpow_add₀ (p_ne_zero' (p := p)), neg_add_cancel, zpow_zero, one_mul]
    rw [h1, add_comm]
  rw [heq]
  exact avg_left (Multiplicative.ofAdd a) (fun t => φ ((p : ℚ_[p]) ^ (-k) * zpVal t))

theorem padicBallInt_mul_scale (k : ℤ) {lam : ℚ_[p]} (hlam : lam ≠ 0) (φ : ℚ_[p] → ℂ) :
    padicBallInt p k (fun x => φ (lam * x)) =
      (p : ℂ) ^ lam.valuation * padicBallInt p (k - lam.valuation) φ := by
  obtain ⟨v, u, hu0, hu, hlu⟩ := exists_unit_pow hlam
  have hv : v = lam.valuation := by
    have h1 := congrArg norm hlu
    rw [norm_mul, hu, one_mul, Padic.norm_eq_zpow_neg_valuation hlam, Padic.norm_p_zpow] at h1
    have h2 := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective h1
    omega
  subst hv
  let ui : ℤ_[p] := ⟨u, hu.le⟩
  let uinv : ℤ_[p] := ⟨u⁻¹, show ‖u⁻¹‖ ≤ 1 by rw [norm_inv, hu, inv_one]⟩
  let e : Multiplicative ℤ_[p] ≃* Multiplicative ℤ_[p] := {
    toFun := fun t => Multiplicative.ofAdd (ui * Multiplicative.toAdd t)
    invFun := fun t => Multiplicative.ofAdd (uinv * Multiplicative.toAdd t)
    left_inv := fun t => by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change u⁻¹ * (u * zpVal t) = zpVal t
      rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    right_inv := fun t => by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change u * (u⁻¹ * zpVal t) = zpVal t
      rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    map_mul' := fun a b => by
      apply Multiplicative.toAdd.injective
      change ui * (Multiplicative.toAdd a + Multiplicative.toAdd b) =
        ui * Multiplicative.toAdd a + ui * Multiplicative.toAdd b
      rw [mul_add] }
  have hc_to : Continuous e := by
    change Continuous (fun t : ℤ_[p] => ui * t)
    fun_prop
  have hc_inv : Continuous e.symm := by
    change Continuous (fun t : ℤ_[p] => uinv * t)
    fun_prop
  unfold padicBallInt
  have heq : (fun t : Multiplicative ℤ_[p] => φ (lam * ((p : ℚ_[p]) ^ (-k) * zpVal t))) =
      fun t : Multiplicative ℤ_[p] => φ ((p : ℚ_[p]) ^ (-(k - lam.valuation)) * zpVal (e t)) := by
    funext t
    congr 1
    have hev : zpVal (e t) = u * zpVal t := rfl
    rw [hev]
    have hpz : (p : ℚ_[p]) ^ (-(k - lam.valuation)) = (p : ℚ_[p]) ^ lam.valuation * (p : ℚ_[p]) ^ (-k) := by
      rw [← zpow_add₀ (p_ne_zero' (p := p))]
      congr 1
      ring
    rw [hpz]
    conv_lhs => rw [hlu]
    ring
  rw [heq, avg_iso e hc_to hc_inv (fun t => φ ((p : ℚ_[p]) ^ (-(k - lam.valuation)) * zpVal t)),
    ← mul_assoc,
    ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)]
  congr 2
  ring

theorem padicBallInt_affine (k : ℤ) {lam y : ℚ_[p]} (hlam : lam ≠ 0)
    (hy : ‖y‖ ≤ (p : ℝ) ^ (k - lam.valuation)) (φ : ℚ_[p] → ℂ) :
    padicBallInt p k (fun x => φ (lam * x + y)) =
      (p : ℂ) ^ lam.valuation * padicBallInt p (k - lam.valuation) φ := by
  calc padicBallInt p k (fun x => φ (lam * x + y))
      = padicBallInt p k (fun x => (fun u => φ (u + y)) (lam * x)) := rfl
    _ = (p : ℂ) ^ lam.valuation * padicBallInt p (k - lam.valuation) (fun u => φ (u + y)) :=
        padicBallInt_mul_scale k hlam (fun u => φ (u + y))
    _ = (p : ℂ) ^ lam.valuation * padicBallInt p (k - lam.valuation) φ := by
        rw [padicBallInt_add_right (k - lam.valuation) hy φ]

theorem padic_norm_add_of_lt {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((Padic.nonarchimedean x y).trans (max_le le_rfl h.le)) ?_
  have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
    calc ‖x‖ = ‖(x + y) + (-y)‖ := by rw [add_neg_cancel_right]
      _ ≤ max ‖x + y‖ ‖-y‖ := Padic.nonarchimedean _ _
      _ = max ‖x + y‖ ‖y‖ := by rw [norm_neg]
  rcases max_choice ‖x + y‖ ‖y‖ with hm | hm
  · rwa [hm] at h1
  · rw [hm] at h1; exact absurd h1 h.not_ge

theorem padicBallInt_succ_of_shell_const (k : ℤ) (φ : ℚ_[p] → ℂ) (hφ : Continuous φ) (c : ℂ)
    (hc : ∀ x : ℚ_[p], ‖x‖ = (p : ℝ) ^ (k + 1) → φ x = c) :
    padicBallInt p (k + 1) φ =
      padicBallInt p k φ + (p : ℂ) ^ (k + 1) * (1 - (p : ℂ)⁻¹) * c := by
  let r : Fin p → Multiplicative ℤ_[p] := fun a => Multiplicative.ofAdd (a.val : ℤ_[p])
  let j : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := {
    toFun := fun t => Multiplicative.ofAdd ((p : ℤ_[p]) * Multiplicative.toAdd t)
    map_one' := by
      apply Multiplicative.toAdd.injective
      change (p : ℤ_[p]) * 0 = 0
      simp
    map_mul' := fun a b => by
      apply Multiplicative.toAdd.injective
      change (p : ℤ_[p]) * (Multiplicative.toAdd a + Multiplicative.toAdd b) =
        (p : ℤ_[p]) * Multiplicative.toAdd a + (p : ℤ_[p]) * Multiplicative.toAdd b
      rw [mul_add] }
  have hj_cont : Continuous j := by
    change Continuous (fun t : ℤ_[p] => (p : ℤ_[p]) * t)
    fun_prop
  have htiles : Tiles r j := by
    intro t
    let x : ℚ_[p] := zpVal t
    have hx : ‖x‖ ≤ 1 := zpVal_norm_le t
    let a : Fin p := digit x
    have hda : ‖x - (a.val : ℚ_[p])‖ ≤ q p := digit_spec hx
    have hv_le : ‖(x - (a.val : ℚ_[p])) / (p : ℚ_[p])‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (q_pos p)).mpr hda
    let v : ℤ_[p] := ⟨(x - (a.val : ℚ_[p])) / (p : ℚ_[p]), hv_le⟩
    refine ⟨a, ⟨Multiplicative.ofAdd v, ?_⟩, ?_⟩
    · apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change x = (a.val : ℚ_[p]) + (p : ℚ_[p]) * ((x - (a.val : ℚ_[p])) / (p : ℚ_[p]))
      rw [mul_div_cancel₀ _ (p_ne_zero' (p := p)), add_sub_cancel]
    · rintro a' ⟨v', hv'⟩
      have heq : x = (a'.val : ℚ_[p]) + (p : ℚ_[p]) * zpVal v' := congrArg zpVal hv'
      have hda' : ‖x - (a'.val : ℚ_[p])‖ ≤ q p := by
        rw [heq, add_sub_cancel_left, norm_mul]
        exact mul_le_of_le_one_right (q_pos p).le (zpVal_norm_le v')
      apply digit_sep
      exact sub_small (by rw [norm_sub_rev]; exact hda') hda
  let F : Multiplicative ℤ_[p] → ℂ := fun t => φ ((p : ℚ_[p]) ^ (-(k + 1)) * zpVal t)
  have hF_cont : Continuous F := hφ.comp (continuous_const.mul zpVal_cont)
  have hta := tile_avg htiles hj_cont F hF_cont
  rw [Fintype.card_fin] at hta
  let a0 : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  rw [← add_sum_erase _ _ (mem_univ a0)] at hta
  have ha0 : avg (fun v => F (r a0 * j v)) =
      avg (fun v : Multiplicative ℤ_[p] => φ ((p : ℚ_[p]) ^ (-k) * zpVal v)) := by
    congr 1
    funext v
    have hval : zpVal (r a0 * j v) = (p : ℚ_[p]) * zpVal v := by
      change ((0 : ℕ) : ℚ_[p]) + (p : ℚ_[p]) * zpVal v = _
      simp
    simp only [F, hval]
    congr 1
    rw [← mul_assoc, ← zpow_add_one₀ (p_ne_zero' (p := p))]
    congr 2
    ring
  have hane : ∀ a ∈ univ.erase a0, avg (fun v => F (r a * j v)) = c := by
    intro a ha
    have hne : a ≠ a0 := (mem_erase.mp ha).1
    have heq : (fun v => F (r a * j v)) = fun _ => c := by
      funext v
      apply hc
      have hval : zpVal (r a * j v) = (a.val : ℚ_[p]) + (p : ℚ_[p]) * zpVal v := rfl
      rw [hval, norm_mul, Padic.norm_p_zpow, neg_neg]
      have ha_norm : ‖(a.val : ℚ_[p])‖ = 1 := by
        have hle : ‖(a.val : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (a.val : ℤ)
        refine le_antisymm hle ?_
        by_contra! hlt
        have hd : ‖(a.val : ℚ_[p]) - ((a0.val : ℕ) : ℚ_[p])‖ ≤ q p := by
          simpa [a0] using small.mpr hlt
        exact hne (digit_sep hd)
      have hlt : ‖(p : ℚ_[p]) * zpVal v‖ < ‖(a.val : ℚ_[p])‖ := by
        rw [ha_norm, norm_mul]
        exact (mul_le_of_le_one_right (q_pos p).le (zpVal_norm_le v)).trans_lt (q_lt p)
      rw [padic_norm_add_of_lt hlt, ha_norm, mul_one]
    rw [heq, avg_const]
  rw [ha0, sum_congr rfl hane, sum_const, card_erase_of_mem (mem_univ a0), card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hta
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold padicBallInt
  have hp1 : (p : ℂ) ^ (k + 1) = (p : ℂ) ^ k * (p : ℂ) := zpow_add_one₀ hp0 k
  rw [hp1, mul_assoc]
  change (p : ℂ) ^ k * ((p : ℂ) * avg F) = _
  rw [hta, mul_add]
  congr 1
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  rw [hcast]
  field_simp [hp0]

end PadicIntIntegral

section RankOneIntertwine

variable {p n : ℕ} [Fact p.Prime]

def wAdj (i : Fin n) (hi : i.val + 1 < n) : G p n :=
  pGL (Equiv.swap i ⟨i.val + 1, hi⟩)

def uAdj (i : Fin n) (hi : i.val + 1 < n) (x : ℚ_[p]) : G p n :=
  tGL i ⟨i.val + 1, hi⟩ (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))) x

def lAdj (i : Fin n) (hi : i.val + 1 < n) (y : ℚ_[p]) : G p n :=
  tGL ⟨i.val + 1, hi⟩ i (Fin.ne_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))) y

theorem wAdj_mem_K (i : Fin n) (hi : i.val + 1 < n) : wAdj (p := p) i hi ∈ K p n :=
  pGL_mem_K _

theorem wAdj_sq (i : Fin n) (hi : i.val + 1 < n) : wAdj (p := p) i hi * wAdj i hi = 1 := by
  apply Units.ext
  ext r c
  rw [Units.val_mul, wAdj, pGL_mul_apply, coe_pGL, Units.val_one]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.swap_inv, Equiv.swap_apply_self, Matrix.one_apply]

theorem uAdj_mem_B (i : Fin n) (hi : i.val + 1 < n) (x : ℚ_[p]) : uAdj (p := p) i hi x ∈ B p n := by
  have hu := unip_transvection (p := p) (i := i) (j := ⟨i.val + 1, hi⟩)
    (Fin.lt_def.mpr (Nat.lt_succ_self i.val)) x
  intro r c hcr
  exact hu.2 r c hcr

theorem uAdj_mem_K (i : Fin n) (hi : i.val + 1 < n) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    uAdj (p := p) i hi x ∈ K p n :=
  ⟨near_transvection i ⟨i.val + 1, hi⟩ hx, near_transvection i ⟨i.val + 1, hi⟩ (by simpa using hx)⟩

theorem uAdj_mul (i : Fin n) (hi : i.val + 1 < n) (x y : ℚ_[p]) :
    uAdj (p := p) i hi x * uAdj i hi y = uAdj i hi (x + y) := by
  apply Units.ext
  exact transvection_mul_transvection_same i ⟨i.val + 1, hi⟩
    (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))) x y

theorem uAdj_zero (i : Fin n) (hi : i.val + 1 < n) : uAdj (p := p) i hi 0 = 1 := by
  apply Units.ext
  exact transvection_zero (R := ℚ_[p]) i ⟨i.val + 1, hi⟩

theorem lAdj_mem_K (i : Fin n) (hi : i.val + 1 < n) {y : ℚ_[p]} (hy : ‖y‖ ≤ 1) :
    lAdj (p := p) i hi y ∈ K p n :=
  ⟨near_transvection ⟨i.val + 1, hi⟩ i hy, near_transvection ⟨i.val + 1, hi⟩ i (by simpa using hy)⟩

theorem lAdj_zero (i : Fin n) (hi : i.val + 1 < n) : lAdj (p := p) i hi 0 = 1 := by
  apply Units.ext
  exact transvection_zero (R := ℚ_[p]) ⟨i.val + 1, hi⟩ i

theorem lAdj_cont (i : Fin n) (hi : i.val + 1 < n) : Continuous (lAdj (p := p) i hi) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · refine continuous_pi fun r => continuous_pi fun c => ?_
    change Continuous (fun y : ℚ_[p] => transvection ⟨i.val + 1, hi⟩ i y r c)
    simp only [transvection, Matrix.add_apply, single, of_apply]
    split_ifs <;> fun_prop
  · refine continuous_pi fun r => continuous_pi fun c => ?_
    change Continuous (fun y : ℚ_[p] => transvection ⟨i.val + 1, hi⟩ i (-y) r c)
    simp only [transvection, Matrix.add_apply, single, of_apply]
    split_ifs <;> fun_prop

theorem uAdj_cont (i : Fin n) (hi : i.val + 1 < n) : Continuous (uAdj (p := p) i hi) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · refine continuous_pi fun r => continuous_pi fun c => ?_
    change Continuous (fun x : ℚ_[p] => transvection i ⟨i.val + 1, hi⟩ x r c)
    simp only [transvection, Matrix.add_apply, single, of_apply]
    split_ifs <;> fun_prop
  · refine continuous_pi fun r => continuous_pi fun c => ?_
    change Continuous (fun x : ℚ_[p] => transvection i ⟨i.val + 1, hi⟩ (-x) r c)
    simp only [transvection, Matrix.add_apply, single, of_apply]
    split_ifs <;> fun_prop

def bAdjMat (i : Fin n) (hi : i.val + 1 < n) (a d : ℚ_[p]) : Mat p n :=
  Matrix.of fun r c =>
    if r = i ∧ c = i then a
    else if r = ⟨i.val + 1, hi⟩ ∧ c = ⟨i.val + 1, hi⟩ then d
    else if r = i ∧ c = ⟨i.val + 1, hi⟩ then 1
    else if r = c then 1
    else 0

theorem bAdjMat_mul (i : Fin n) (hi : i.val + 1 < n) {x : ℚ_[p]} (hx : x ≠ 0) :
    bAdjMat (p := p) i hi (-x⁻¹) x * bAdjMat i hi (-x) x⁻¹ = 1 := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hri : r = i
  · rw [hri, ← add_sum_erase _ _ (mem_univ i),
      sum_eq_single_of_mem i' (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
    · by_cases hci : c = i
      · rw [hci]
        simp [bAdjMat, i', hne, hne.symm, inv_mul_cancel₀ hx]
      · by_cases hci' : c = i'
        · rw [hci']
          simp [bAdjMat, i', hne, hne.symm]
        · simp [bAdjMat, i', hne, hne.symm, hci, hci', Ne.symm hci, Ne.symm hci']
    · intro k hk hki'
      have hki := (mem_erase.mp hk).1
      simp [bAdjMat, i', hki, hki', hki.symm]
  · by_cases hri' : r = i'
    · rw [hri', Fintype.sum_eq_single i']
      · by_cases hci' : c = i'
        · rw [hci']
          simp [bAdjMat, i', hne.symm, mul_inv_cancel₀ hx]
        · simp [bAdjMat, i', hne.symm, hci', Ne.symm hci']
      · intro k hki'
        simp [bAdjMat, i', hne.symm, hki', hki'.symm]
    · rw [Fintype.sum_eq_single r]
      · by_cases hrc : r = c
        · rw [← hrc]
          simp [bAdjMat, i', hri, hri']
        · simp [bAdjMat, i', hri, hri', hrc]
      · intro k hkr
        simp [bAdjMat, i', hri, hri', hkr.symm]

def bAdj (i : Fin n) (hi : i.val + 1 < n) (x : ℚ_[p]) (hx : x ≠ 0) : G p n where
  val := bAdjMat i hi (-x⁻¹) x
  inv := bAdjMat i hi (-x) x⁻¹
  val_inv := bAdjMat_mul i hi hx
  inv_val := by
    have h := bAdjMat_mul (p := p) i hi (inv_ne_zero hx)
    simpa only [inv_inv] using h

theorem bAdj_mem_B (i : Fin n) (hi : i.val + 1 < n) (x : ℚ_[p]) (hx : x ≠ 0) :
    bAdj (p := p) i hi x hx ∈ B p n := by
  intro r c hcr
  change bAdjMat i hi (-x⁻¹) x r c = 0
  have hne : r ≠ c := hcr.ne'
  have h1 : ¬ (r = i ∧ c = i) := fun h => hne (h.1.trans h.2.symm)
  have h2 : ¬ (r = ⟨i.val + 1, hi⟩ ∧ c = ⟨i.val + 1, hi⟩) := fun h => hne (h.1.trans h.2.symm)
  have h3 : ¬ (r = i ∧ c = ⟨i.val + 1, hi⟩) := by
    intro h
    rw [h.1, h.2] at hcr
    exact (Nat.lt_succ_self i.val).not_gt hcr
  simp [bAdjMat, h1, h2, h3, hne]

theorem wAdj_mul_uAdj_eq_bAdj_mul_lAdj (i : Fin n) (hi : i.val + 1 < n) {x : ℚ_[p]} (hx : x ≠ 0) :
    wAdj (p := p) i hi * uAdj i hi x = bAdj i hi x hx * lAdj i hi x⁻¹ := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  apply Units.ext
  ext r c
  rw [Units.val_mul, Units.val_mul, wAdj, pGL_mul_apply, Equiv.swap_inv]
  change transvection i i' x (Equiv.swap i i' r) c = (bAdjMat i hi (-x⁻¹) x * transvection i' i x⁻¹) r c
  rw [Matrix.mul_apply]
  have hrhs : (∑ k : Fin n, bAdjMat i hi (-x⁻¹) x r k * transvection i' i x⁻¹ k c) =
      bAdjMat i hi (-x⁻¹) x r c + if c = i then bAdjMat i hi (-x⁻¹) x r i' * x⁻¹ else 0 := by
    by_cases hci : c = i
    · rw [hci, ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ i),
        sum_eq_single_of_mem i' (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
      · simp [transvection, single, hne.symm]
      · intro k hk hki'
        have hki := (mem_erase.mp hk).1
        simp [transvection, single, hki, hki'.symm]
    · rw [ite_eq_right hci, add_zero, Fintype.sum_eq_single c]
      · simp [transvection, single, Ne.symm hci]
      · intro k hkc
        simp [transvection, single, hkc, Ne.symm hci]
  rw [hrhs]
  by_cases hri : r = i
  · rw [hri, Equiv.swap_apply_left]
    by_cases hci : c = i
    · rw [hci]
      simp [transvection, single, bAdjMat, i', hne, hne.symm]
    · by_cases hci' : c = i'
      · rw [hci']
        simp [transvection, single, bAdjMat, i', hne, hne.symm]
      · simp [transvection, single, bAdjMat, i', hne, hci, hci', Ne.symm hci, Ne.symm hci']
  · by_cases hri' : r = i'
    · rw [hri', Equiv.swap_apply_right]
      by_cases hci : c = i
      · rw [hci]
        simp [transvection, single, bAdjMat, i', hne, hne.symm, mul_inv_cancel₀ hx]
      · by_cases hci' : c = i'
        · rw [hci']
          simp [transvection, single, bAdjMat, i', hne, hne.symm]
        · simp [transvection, single, bAdjMat, i', hne.symm, hci, hci', Ne.symm hci, Ne.symm hci']
    · rw [Equiv.swap_apply_of_ne_of_ne hri hri']
      have hbi' : bAdjMat (p := p) i hi (-x⁻¹) x r i' = 0 := by
        simp [bAdjMat, i', hri, hri']
      rw [hbi', zero_mul, ite_self, add_zero]
      simp [transvection, single, bAdjMat, i', hri, hri', Ne.symm hri, Matrix.one_apply]

theorem valuation_neg_padic (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx)
    rw [norm_neg, Padic.norm_eq_zpow_neg_valuation hx] at h
    have h2 := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective h
    omega

theorem valuation_of_norm_eq {x : ℚ_[p]} {k : ℤ} (h : ‖x‖ = (p : ℝ) ^ k) :
    x.valuation = -k := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne')
  rw [Padic.norm_eq_zpow_neg_valuation hx] at h
  have h2 := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective h
  omega

theorem normChar_nz {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (j : Fin n) :
    normChar (fun _ => α) p j ≠ 0 :=
  mul_ne_zero (norm_ne_zero_iff.mp (by rw [hα j]; exact one_ne_zero))
    (zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Fact.out : p.Prime).pos)).ne'))

theorem value_bAdj {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n) (hi : i.val + 1 < n)
    (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) {x : ℚ_[p]} {k : ℤ} (hx : ‖x‖ = (p : ℝ) ^ k)
    (hx0 : x ≠ 0) :
    value (normChar (fun _ => α) p) (bAdj (p := p) i hi x hx0) =
      (p : ℂ) ^ (-k) * (α i) ^ (2 * k) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  have hvalx : x.valuation = -k := valuation_of_norm_eq hx
  have hvalnx : (-x⁻¹).valuation = k := by
    rw [valuation_neg_padic, Padic.valuation_inv, hvalx, neg_neg]
  unfold value
  rw [← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single_of_mem i' (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
  · have hdi : (bAdj (p := p) i hi x hx0).val i i = -x⁻¹ := by
      change bAdjMat i hi (-x⁻¹) x i i = -x⁻¹
      simp [bAdjMat]
    have hdi' : (bAdj (p := p) i hi x hx0).val i' i' = x := by
      change bAdjMat i hi (-x⁻¹) x i' i' = x
      simp [bAdjMat, i', hne.symm]
    rw [hdi, hdi', hvalnx, hvalx]
    unfold normChar
    dsimp only
    have hsq : ((Real.sqrt p : ℂ) ^ (2 : ℤ)) = (p : ℂ) := by
      rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
        Complex.ofReal_natCast]
    have hsq0 : (Real.sqrt p : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)).ne'
    have hαi' : α i' = (α i)⁻¹ := (inv_eq_of_mul_eq_one_right hpair).symm
    have hα0 : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero)
    have hinvk : ((α i)⁻¹) ^ (-k) = (α i) ^ k := by
      rw [_root_.inv_zpow, ← _root_.zpow_neg, neg_neg]
    rw [hαi', mul_zpow, mul_zpow, hinvk]
    rw [show (α i) ^ k * ((Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) ^ k *
          ((α i) ^ k * ((Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * (i'.val : ℤ)))) ^ (-k)) =
        (((Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) ^ k *
          ((Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * (i'.val : ℤ)))) ^ (-k)) *
          ((α i) ^ k * (α i) ^ k) by ring]
    rw [← zpow_add₀ hα0, show k + k = 2 * k by ring, ← _root_.zpow_mul, ← _root_.zpow_mul,
      ← zpow_add₀ hsq0]
    congr 1
    have hexp : -((n : ℤ) - 1 - 2 * (i.val : ℤ)) * k +
        -((n : ℤ) - 1 - 2 * (i'.val : ℤ)) * -k = 2 * (-k) := by
      simp only [i']
      push_cast
      ring
    rw [hexp, _root_.zpow_mul, hsq]
  · intro r hr hri'
    have hri := (mem_erase.mp hr).1
    have hdr : (bAdj (p := p) i hi x hx0).val r r = 1 := by
      change bAdjMat i hi (-x⁻¹) x r r = 1
      simp [bAdjMat, i', hri, hri']
    rw [hdr, Padic.valuation_one, zpow_zero]

theorem borel_comm_adj (i : Fin n) (hi : i.val + 1 < n) {b : G p n} (hb : b ∈ B p n) (x : ℚ_[p]) :
    let i' : Fin n := ⟨i.val + 1, hi⟩
    let lam : ℚ_[p] := (b.val i i)⁻¹ * b.val i' i'
    let y : ℚ_[p] := (b.val i i)⁻¹ * b.val i i'
    ∃ b' ∈ B p n,
      (∀ r : Fin n, b'.val r r = b.val (Equiv.swap i i' r) (Equiv.swap i i' r)) ∧
      wAdj (p := p) i hi * uAdj i hi x * b = b' * wAdj i hi * uAdj i hi (lam * x + y) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  let lam : ℚ_[p] := (b.val i i)⁻¹ * b.val i' i'
  let y : ℚ_[p] := (b.val i i)⁻¹ * b.val i i'
  let M : G p n := uAdj i hi x * b * uAdj i hi (-(lam * x + y))
  have hMB : M ∈ B p n :=
    (B p n).mul_mem ((B p n).mul_mem (uAdj_mem_B i hi x) hb) (uAdj_mem_B i hi _)
  have hMii' : M.val i i' = 0 := by
    have h1 : (uAdj (p := p) i hi x * b).val i i' = b.val i i' + x * b.val i' i' := by
      rw [Units.val_mul, Matrix.mul_apply]
      change (∑ k, transvection i i' x i k * b.val k i') = _
      rw [← add_sum_erase _ _ (mem_univ i),
        sum_eq_single_of_mem i' (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
      · simp [transvection, single, hne, hne.symm]
      · intro k hk hki'
        have hki := (mem_erase.mp hk).1
        simp [transvection, single, hki.symm, hki'.symm]
    have h2 : (uAdj (p := p) i hi x * b).val i i = b.val i i := by
      rw [diag_basic (uAdj_mem_B i hi x) hb i]
      change transvection i i' x i i * b.val i i = b.val i i
      simp [transvection, single, hne.symm]
    change ((uAdj (p := p) i hi x * b).val * transvection i i' (-(lam * x + y))) i i' = 0
    rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i'),
      sum_eq_single_of_mem i (mem_erase.mpr ⟨hne, mem_univ _⟩)]
    · have ht1 : transvection i i' (-(lam * x + y)) i' i' = 1 := by
        simp [transvection, single, hne]
      have ht2 : transvection i i' (-(lam * x + y)) i i' = -(lam * x + y) := by
        simp [transvection, single, hne]
      rw [ht1, ht2, mul_one, h1, h2]
      have hnz : b.val i i ≠ 0 := diag_nz hb i
      simp only [lam, y]
      field_simp [hnz]
      ring
    · intro k hk hki
      have hki' := (mem_erase.mp hk).1
      simp [transvection, single, hki.symm, hki']
  let b' : G p n := wAdj i hi * M * wAdj i hi
  have hb'B : b' ∈ B p n := by
    intro r c hcr
    change (wAdj (p := p) i hi * M * wAdj i hi).val r c = 0
    rw [Units.val_mul, Units.val_mul, wAdj, mul_pGL_apply, pGL_mul_apply, Equiv.swap_inv]
    by_cases hci : c = i ∧ r = i'
    · rcases hci with ⟨rfl, rfl⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hMii'
    · have hval : ∀ z : Fin n, (Equiv.swap i i' z).val =
          if z = i then i.val + 1 else if z = i' then i.val else z.val := by
        intro z
        by_cases h1 : z = i
        · rw [h1, ite_eq_left rfl, Equiv.swap_apply_left]
        · by_cases h2 : z = i'
          · rw [h2, ite_eq_right hne.symm, ite_eq_left rfl, Equiv.swap_apply_right]
          · rw [ite_eq_right h1, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hlt : Equiv.swap i i' c < Equiv.swap i i' r := by
        rw [Fin.lt_def, hval c, hval r]
        have hcr' : c.val < r.val := hcr
        by_cases hc1 : c = i <;> by_cases hc2 : c = i' <;>
          by_cases hr1 : r = i <;> by_cases hr2 : r = i'
        · exact absurd (hc1.symm.trans hc2) hne
        · exact absurd (hc1.symm.trans hc2) hne
        · exact absurd (hc1.symm.trans hc2) hne
        · exact absurd (hc1.symm.trans hc2) hne
        · exact absurd (hr1.symm.trans hr2) hne
        · rw [hc1, hr1] at hcr'; omega
        · exact (hci ⟨hc1, hr2⟩).elim
        · have h1 : r.val ≠ i.val := fun h => hr1 (Fin.ext h)
          have h2 : r.val ≠ i.val + 1 := fun h => hr2 (Fin.ext h)
          rw [hc1] at hcr'
          simp only [hc1, hr1, hr2, ↓reduceIte]
          omega
        · exact absurd (hr1.symm.trans hr2) hne
        · rw [hc2, hr1] at hcr'; simp only [i'] at hcr'; omega
        · rw [hc2, hr2] at hcr'; omega
        · have h1 : r.val ≠ i.val := fun h => hr1 (Fin.ext h)
          have h2 : r.val ≠ i.val + 1 := fun h => hr2 (Fin.ext h)
          rw [hc2] at hcr'; simp only [i'] at hcr'
          simp only [hc2, hr1, hr2, hne.symm, ↓reduceIte]
          omega
        · exact absurd (hr1.symm.trans hr2) hne
        · have h1 : c.val ≠ i.val := fun h => hc1 (Fin.ext h)
          have h2 : c.val ≠ i.val + 1 := fun h => hc2 (Fin.ext h)
          rw [hr1] at hcr'
          simp only [hc1, hc2, hr1, ↓reduceIte]
          omega
        · have h1 : c.val ≠ i.val := fun h => hc1 (Fin.ext h)
          have h2 : c.val ≠ i.val + 1 := fun h => hc2 (Fin.ext h)
          rw [hr2] at hcr'; simp only [i'] at hcr'
          simp only [hc1, hc2, hr2, hne.symm, ↓reduceIte]
          omega
        · simp only [hc1, hc2, hr1, hr2, ↓reduceIte]
          exact hcr'
      exact hMB hlt
  have hb'diag : ∀ r : Fin n, b'.val r r = b.val (Equiv.swap i i' r) (Equiv.swap i i' r) := by
    intro r
    change (wAdj (p := p) i hi * M * wAdj i hi).val r r = _
    rw [Units.val_mul, Units.val_mul, wAdj, mul_pGL_apply, pGL_mul_apply, Equiv.swap_inv]
    have hMdiag : ∀ s : Fin n, M.val s s = b.val s s := by
      intro s
      have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
      rw [diag_basic ((B p n).mul_mem (uAdj_mem_B i hi x) hb) (uAdj_mem_B i hi _),
        diag_basic (uAdj_mem_B i hi x) hb]
      have hu1 : (uAdj (p := p) i hi x).val s s = 1 := by
        change transvection i i' x s s = 1
        have h : ¬ (i = s ∧ i' = s) := fun h => hne (h.1.trans h.2.symm)
        simp [transvection, single, h]
      have hu2 : (uAdj (p := p) i hi (-(lam * x + y))).val s s = 1 := by
        change transvection i i' (-(lam * x + y)) s s = 1
        have h : ¬ (i = s ∧ i' = s) := fun h => hne (h.1.trans h.2.symm)
        simp [transvection, single, h]
      rw [hu1, hu2, one_mul, mul_one]
    exact hMdiag _
  refine ⟨b', hb'B, hb'diag, ?_⟩
  change wAdj i hi * uAdj i hi x * b =
    wAdj i hi * (uAdj i hi x * b * uAdj i hi (-(lam * x + y))) * wAdj i hi * wAdj i hi *
      uAdj i hi (lam * x + y)
  calc wAdj i hi * uAdj i hi x * b
      = wAdj i hi * (uAdj i hi x * b * (uAdj i hi (-(lam * x + y)) * uAdj i hi (lam * x + y))) := by
        rw [uAdj_mul, neg_add_cancel, uAdj_zero, mul_one, mul_assoc]
    _ = wAdj i hi * (uAdj i hi x * b * uAdj i hi (-(lam * x + y))) *
          ((wAdj i hi * wAdj i hi) * uAdj i hi (lam * x + y)) := by
        rw [wAdj_sq, one_mul]; group
    _ = wAdj i hi * (uAdj i hi x * b * uAdj i hi (-(lam * x + y))) * wAdj i hi * wAdj i hi *
          uAdj i hi (lam * x + y) := by group

theorem value_swap_normChar_b' {α : Fin n → ℂ} (i : Fin n)
    (hi : i.val + 1 < n) {b b' : G p n} (hb : b ∈ B p n)
    (hdiag : ∀ r : Fin n, b'.val r r = b.val (Equiv.swap i ⟨i.val + 1, hi⟩ r)
      (Equiv.swap i ⟨i.val + 1, hi⟩ r)) :
    value (normChar (fun _ => α) p) b' =
      value (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p) b *
        (p : ℂ) ^ (-((b.val i i)⁻¹ * b.val ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩).valuation) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let σ := Equiv.swap i i'
  have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  have hlam : -((b.val i i)⁻¹ * b.val i' i').valuation =
      (b.val i i).valuation - (b.val i' i').valuation := by
    rw [Padic.valuation_mul (inv_ne_zero (diag_nz hb i)) (diag_nz hb i'), Padic.valuation_inv]
    ring
  change value (normChar (fun _ => α) p) b' =
    value (normChar (fun _ => α ∘ σ) p) b * (p : ℂ) ^ (-((b.val i i)⁻¹ * b.val i' i').valuation)
  have hdiag' : ∀ r : Fin n, b'.val r r = b.val (σ r) (σ r) := hdiag
  have hσσ : ∀ r : Fin n, σ (σ r) = r := Equiv.swap_apply_self i i'
  rw [hlam]
  unfold value
  rw [← Equiv.prod_comp σ]
  simp only [hdiag', hσσ]
  have hsq : ((Real.sqrt p : ℂ) ^ (2 : ℤ)) = (p : ℂ) := by
    rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have hsq0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)).ne'
  have hratio : ∀ r : Fin n,
      normChar (fun _ => α) p (σ r) =
        normChar (fun _ => α ∘ σ) p r *
          (if r = i then (p : ℂ) else if r = i' then (p : ℂ)⁻¹ else 1) := by
    intro r
    unfold normChar
    simp only [Function.comp_apply]
    by_cases hri : r = i
    · rw [hri, ite_eq_left rfl, Equiv.swap_apply_left, mul_assoc, ← hsq, ← zpow_add₀ hsq0]
      congr 2
      simp only [i']
      push_cast
      ring
    · by_cases hri' : r = i'
      · rw [hri', ite_eq_right hne.symm, ite_eq_left rfl, Equiv.swap_apply_right, mul_assoc, ← hsq,
          ← _root_.zpow_neg, ← zpow_add₀ hsq0]
        congr 2
        simp only [i']
        push_cast
        ring
      · rw [ite_eq_right hri, ite_eq_right hri', Equiv.swap_apply_of_ne_of_ne hri hri', mul_one]
  simp_rw [hratio, mul_zpow]
  rw [prod_mul_distrib]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single_of_mem i' (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
  · simp only [↓reduceIte, hne.symm, _root_.inv_zpow, ← _root_.zpow_neg,
      ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), sub_eq_add_neg]
  · intro r hr hri'
    have hri := (mem_erase.mp hr).1
    simp [hri, hri']

theorem value_swap_normChar_b {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) {b : G p n} (hb : b ∈ B p n) :
    value (normChar (fun _ => α) p) b =
      value (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p) b *
        (α i) ^ (2 * (-((b.val i i)⁻¹ * b.val ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩).valuation)) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let σ := Equiv.swap i i'
  have hne : i ≠ i' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
  have hα0 : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero)
  have hαi' : α i' = (α i)⁻¹ := (inv_eq_of_mul_eq_one_right hpair).symm
  have hlam : -((b.val i i)⁻¹ * b.val i' i').valuation =
      (b.val i i).valuation - (b.val i' i').valuation := by
    rw [Padic.valuation_mul (inv_ne_zero (diag_nz hb i)) (diag_nz hb i'), Padic.valuation_inv]
    ring
  change value (normChar (fun _ => α) p) b =
    value (normChar (fun _ => α ∘ σ) p) b * (α i) ^ (2 * (-((b.val i i)⁻¹ * b.val i' i').valuation))
  rw [hlam]
  unfold value
  have hratio : ∀ r : Fin n,
      normChar (fun _ => α) p r =
        normChar (fun _ => α ∘ σ) p r *
          (if r = i then (α i) ^ (2 : ℤ) else if r = i' then (α i) ^ (-2 : ℤ) else 1) := by
    intro r
    unfold normChar
    simp only [Function.comp_apply]
    by_cases hri : r = i
    · rw [hri, ite_eq_left rfl, Equiv.swap_apply_left, hαi', zpow_two]
      field_simp [hα0]
    · by_cases hri' : r = i'
      · have hneg2 : (α i) ^ (-2 : ℤ) = ((α i) ^ 2)⁻¹ := by
          rw [_root_.zpow_neg, zpow_two, ← sq]
        rw [hri', ite_eq_right hne.symm, ite_eq_left rfl, Equiv.swap_apply_right, hαi', hneg2]
        field_simp [hα0]
      · rw [ite_eq_right hri, ite_eq_right hri', Equiv.swap_apply_of_ne_of_ne hri hri', mul_one]
  simp_rw [hratio, mul_zpow]
  rw [prod_mul_distrib]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single_of_mem i' (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
  · simp only [↓reduceIte, hne.symm, ← _root_.zpow_mul, ← zpow_add₀ hα0]
    congr 1
    ring
  · intro r hr hri'
    have hri := (mem_erase.mp hr).1
    simp [hri, hri']

def GoodCutoff (i : Fin n) (hi : i.val + 1 < n) (f : Fun p n) (g : G p n) (k₀ : ℤ) : Prop :=
  0 ≤ k₀ ∧ ∀ x : ℚ_[p], (p : ℝ) ^ k₀ < ‖x‖ → f (lAdj (p := p) i hi x⁻¹ * g) = f g

theorem goodCutoff_mono {i : Fin n} {hi : i.val + 1 < n} {f : Fun p n} {g : G p n}
    {k₀ k₁ : ℤ} (h : GoodCutoff i hi f g k₀) (hle : k₀ ≤ k₁) : GoodCutoff i hi f g k₁ :=
  ⟨h.1.trans hle, fun x hx =>
    h.2 x ((zpow_le_zpow_right₀ (one_lt_p (p := p)).le hle).trans_lt hx)⟩

theorem exists_goodCutoff {a : Fin n → ℂ} (ha : ∀ j, a j ≠ 0) (i : Fin n) (hi : i.val + 1 < n)
    {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector a)) (g : G p n) :
    ∃ k₀ : ℤ, GoodCutoff i hi f g k₀ := by
  have hloc := orbit_local ha hf
  rw [IsLocallyConstant.iff_eventually_eq] at hloc
  have hR1 : R (1 : G p n) f = f := by funext x; simp [R_apply]
  have h1 : ∀ᶠ h : G p n in 𝓝 (1 : G p n), R h f = f := by
    filter_upwards [hloc 1] with h hh
    rwa [hR1] at hh
  let ψ : ℚ_[p] → G p n := fun y => g⁻¹ * lAdj i hi y * g
  have hψc : Continuous ψ := (continuous_const.mul (lAdj_cont i hi)).mul continuous_const
  have hψ0 : ψ 0 = 1 := by simp [ψ, lAdj_zero]
  have hnh : ∀ᶠ y : ℚ_[p] in 𝓝 (0 : ℚ_[p]), R (ψ y) f = f := by
    have h2 : Tendsto ψ (𝓝 0) (𝓝 1) := hψ0 ▸ hψc.continuousAt
    exact h2.eventually h1
  rw [Metric.eventually_nhds_iff] at hnh
  obtain ⟨ε, hε, hball⟩ := hnh
  have htend : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (one_lt_p (p := p)))
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(m : ℤ), Nat.cast_nonneg m, fun x hx => ?_⟩
  have hxp : (0 : ℝ) < (p : ℝ) ^ (m : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hdist : dist x⁻¹ 0 < ε := by
    rw [dist_zero_right, norm_inv]
    calc ‖x‖⁻¹ < ((p : ℝ) ^ (m : ℤ))⁻¹ := inv_strictAnti₀ hxp hx
      _ = ((p : ℝ)⁻¹) ^ m := by rw [zpow_natCast, inv_pow]
      _ < ε := hm
  have hR := hball hdist
  have hev := congrFun hR g
  simpa only [R_apply, ψ, mul_assoc, mul_inv_cancel_left] using hev

def rawIntertwine (i : Fin n) (hi : i.val + 1 < n) (z : ℂ) (k : ℤ)
    (f : Fun p n) (g : G p n) : ℂ :=
  padicBallInt p k (fun x => f (wAdj i hi * uAdj i hi x * g)) +
    f g * (1 - (p : ℂ)⁻¹) * z ^ (2 * (k + 1)) / (1 - z ^ 2)

theorem rawIntertwine_succ {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p)))
    (g : G p n) {k : ℤ} (hk : GoodCutoff i hi f g k) :
    rawIntertwine i hi (α i) (k + 1) f g = rawIntertwine i hi (α i) k f g := by
  have ha := normChar_nz (p := p) hα
  have hcont : Continuous fun x : ℚ_[p] => f (wAdj i hi * uAdj i hi x * g) :=
    (eval_cont ha hf).comp ((continuous_const.mul (uAdj_cont i hi)).mul continuous_const)
  have hshell : ∀ x : ℚ_[p], ‖x‖ = (p : ℝ) ^ (k + 1) →
      f (wAdj i hi * uAdj i hi x * g) = (p : ℂ) ^ (-(k + 1)) * (α i) ^ (2 * (k + 1)) * f g := by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by
      rw [hx]; exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne')
    have hgt : (p : ℝ) ^ k < ‖x‖ := by
      rw [hx]
      exact zpow_right_strictMono₀ (one_lt_p (p := p)) (by omega)
    rw [wAdj_mul_uAdj_eq_bAdj_mul_lAdj i hi hx0, mul_assoc,
      transforms_cyclic (vector_left ha) hf _ (bAdj_mem_B i hi x hx0),
      value_bAdj hα i hi hpair hx hx0, hk.2 x hgt]
  unfold rawIntertwine
  rw [padicBallInt_succ_of_shell_const k _ hcont _ hshell]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hz1 : 1 - (α i) ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hz0 : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero)
  have hpc : (p : ℂ) ^ (k + 1) * (1 - (p : ℂ)⁻¹) *
      ((p : ℂ) ^ (-(k + 1)) * (α i) ^ (2 * (k + 1)) * f g) =
      f g * (1 - (p : ℂ)⁻¹) * (α i) ^ (2 * (k + 1)) := by
    calc (p : ℂ) ^ (k + 1) * (1 - (p : ℂ)⁻¹) *
          ((p : ℂ) ^ (-(k + 1)) * (α i) ^ (2 * (k + 1)) * f g)
        = ((p : ℂ) ^ (k + 1) * (p : ℂ) ^ (-(k + 1))) *
          (f g * (1 - (p : ℂ)⁻¹) * (α i) ^ (2 * (k + 1))) := by ring
      _ = f g * (1 - (p : ℂ)⁻¹) * (α i) ^ (2 * (k + 1)) := by
          rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
  have hzp : (α i) ^ (2 * (k + 1 + 1)) = (α i) ^ (2 * (k + 1)) * (α i) ^ 2 := by
    rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, zpow_add₀ hz0, zpow_two, ← sq]
  rw [hpc, add_assoc]
  congr 1
  rw [hzp]
  field_simp [hz1]
  ring

theorem rawIntertwine_eq_of_le {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p)))
    (g : G p n) {k₀ k₁ : ℤ} (hk₀ : GoodCutoff i hi f g k₀) (hle : k₀ ≤ k₁) :
    rawIntertwine i hi (α i) k₁ f g = rawIntertwine i hi (α i) k₀ f g := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : k₀ + ((d + 1 : ℕ) : ℤ) = (k₀ + (d : ℤ)) + 1 := by push_cast; ring
    rw [h1, rawIntertwine_succ hα i hi hpair hne hf g (goodCutoff_mono hk₀ (by omega))]
    exact ih (by omega)

open Classical in
def intertwineAdjFn (i : Fin n) (hi : i.val + 1 < n) (z : ℂ) (f : Fun p n) (g : G p n) : ℂ :=
  if h : ∃ k₀ : ℤ, GoodCutoff i hi f g k₀ then rawIntertwine i hi z h.choose f g else 0

theorem intertwineAdjFn_eq_rawIntertwine {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p)))
    (g : G p n) {k₀ : ℤ} (hk₀ : GoodCutoff i hi f g k₀) :
    intertwineAdjFn i hi (α i) f g = rawIntertwine i hi (α i) k₀ f g := by
  have hex : ∃ k : ℤ, GoodCutoff i hi f g k := ⟨k₀, hk₀⟩
  unfold intertwineAdjFn
  rw [dite_eq_left hex]
  let k₁ := hex.choose
  have hk₁ : GoodCutoff i hi f g k₁ := hex.choose_spec
  let km := max k₁ k₀
  calc rawIntertwine i hi (α i) k₁ f g
      = rawIntertwine i hi (α i) km f g :=
        (rawIntertwine_eq_of_le hα i hi hpair hne hf g hk₁ (le_max_left _ _)).symm
    _ = rawIntertwine i hi (α i) k₀ f g :=
        rawIntertwine_eq_of_le hα i hi hpair hne hf g hk₀ (le_max_right _ _)

def normFactor (p : ℕ) (z : ℂ) : ℂ := (1 - z ^ 2) / (1 - (p : ℂ)⁻¹ * z ^ 2)

def normIntertwineAdjFn (i : Fin n) (hi : i.val + 1 < n) (z : ℂ) (f : Fun p n) (g : G p n) : ℂ :=
  normFactor p z * intertwineAdjFn i hi z f g

theorem normIntertwineAdjFn_add {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    {f₁ f₂ : Fun p n} (hf₁ : f₁ ∈ cyclic (p := p) (vector (normChar (fun _ => α) p)))
    (hf₂ : f₂ ∈ cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    normIntertwineAdjFn i hi (α i) (f₁ + f₂) =
      normIntertwineAdjFn i hi (α i) f₁ + normIntertwineAdjFn i hi (α i) f₂ := by
  have ha := normChar_nz (p := p) hα
  funext g
  obtain ⟨k₁, hk₁⟩ := exists_goodCutoff ha i hi hf₁ g
  obtain ⟨k₂, hk₂⟩ := exists_goodCutoff ha i hi hf₂ g
  let k := max k₁ k₂
  have hk1 : GoodCutoff i hi f₁ g k := goodCutoff_mono hk₁ (le_max_left _ _)
  have hk2 : GoodCutoff i hi f₂ g k := goodCutoff_mono hk₂ (le_max_right _ _)
  have hks : GoodCutoff i hi (f₁ + f₂) g k :=
    ⟨hk1.1, fun x hx => by simp [Pi.add_apply, hk1.2 x hx, hk2.2 x hx]⟩
  simp only [Pi.add_apply, normIntertwineAdjFn]
  rw [intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne (Submodule.add_mem _ hf₁ hf₂) g hks,
    intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne hf₁ g hk1,
    intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne hf₂ g hk2]
  have hc1 : Continuous fun x : ℚ_[p] => f₁ (wAdj i hi * uAdj i hi x * g) :=
    (eval_cont ha hf₁).comp ((continuous_const.mul (uAdj_cont i hi)).mul continuous_const)
  have hc2 : Continuous fun x : ℚ_[p] => f₂ (wAdj i hi * uAdj i hi x * g) :=
    (eval_cont ha hf₂).comp ((continuous_const.mul (uAdj_cont i hi)).mul continuous_const)
  unfold rawIntertwine
  simp only [Pi.add_apply]
  rw [padicBallInt_add k hc1 hc2]
  ring

theorem normIntertwineAdjFn_smul {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    (c : ℂ) {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    normIntertwineAdjFn i hi (α i) (c • f) = c • normIntertwineAdjFn i hi (α i) f := by
  have ha := normChar_nz (p := p) hα
  funext g
  obtain ⟨k, hk⟩ := exists_goodCutoff ha i hi hf g
  have hkc : GoodCutoff i hi (c • f) g k :=
    ⟨hk.1, fun x hx => by simp [Pi.smul_apply, hk.2 x hx]⟩
  simp only [Pi.smul_apply, smul_eq_mul, normIntertwineAdjFn]
  rw [intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne (Submodule.smul_mem _ c hf) g hkc,
    intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne hf g hk]
  unfold rawIntertwine
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [padicBallInt_mul_left]
  ring

theorem normIntertwineAdjFn_R {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    (h : G p n) {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    normIntertwineAdjFn i hi (α i) (R h f) = R h (normIntertwineAdjFn i hi (α i) f) := by
  have ha := normChar_nz (p := p) hα
  funext g
  obtain ⟨k, hk⟩ := exists_goodCutoff ha i hi hf (g * h)
  have hkr : GoodCutoff i hi (R h f) g k :=
    ⟨hk.1, fun x hx => by simpa only [R_apply, mul_assoc] using hk.2 x hx⟩
  simp only [R_apply, normIntertwineAdjFn]
  rw [intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne (cyclic_R _ h hf) g hkr,
    intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne hf (g * h) hk]
  unfold rawIntertwine
  simp only [R_apply, mul_assoc]

theorem normIntertwineAdjFn_transforms {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    transforms (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p)
      (normIntertwineAdjFn i hi (α i) f) := by
  have ha := normChar_nz (p := p) hα
  intro b hb g
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let lam : ℚ_[p] := (b.val i i)⁻¹ * b.val i' i'
  let y : ℚ_[p] := (b.val i i)⁻¹ * b.val i i'
  have hlam : lam ≠ 0 := mul_ne_zero (inv_ne_zero (diag_nz hb i)) (diag_nz hb i')
  obtain ⟨k₁, hk₁⟩ := exists_goodCutoff ha i hi hf (b * g)
  obtain ⟨k₂, hk₂⟩ := exists_goodCutoff ha i hi hf g
  have hy_ex : ∃ k₃ : ℤ, ‖y‖ ≤ (p : ℝ) ^ (k₃ - lam.valuation) := by
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [hy0, norm_zero]; exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le⟩
    · refine ⟨-y.valuation + lam.valuation, ?_⟩
      rw [Padic.norm_eq_zpow_neg_valuation hy0]
      exact le_of_eq (by congr 1; ring)
  obtain ⟨k₃, hk₃⟩ := hy_ex
  let k := max (max k₁ (k₂ + lam.valuation)) k₃
  have hkb : GoodCutoff i hi f (b * g) k :=
    goodCutoff_mono hk₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hkg : GoodCutoff i hi f g (k - lam.valuation) :=
    goodCutoff_mono hk₂ (by
      have h1 : k₂ + lam.valuation ≤ k := (le_max_right _ _).trans (le_max_left _ _)
      omega)
  have hyk : ‖y‖ ≤ (p : ℝ) ^ (k - lam.valuation) :=
    hk₃.trans (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by
      have h1 : k₃ ≤ k := le_max_right _ _
      omega))
  simp only [normIntertwineAdjFn]
  rw [intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne hf (b * g) hkb,
    intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne hf g hkg, mul_left_comm]
  congr 1
  unfold rawIntertwine
  have hfun : (fun x : ℚ_[p] => f (wAdj i hi * uAdj i hi x * (b * g))) =
      fun x : ℚ_[p] =>
        (value (normChar (fun _ => α ∘ Equiv.swap i i') p) b * (p : ℂ) ^ (-lam.valuation)) *
          f (wAdj i hi * uAdj i hi (lam * x + y) * g) := by
    funext x
    obtain ⟨b', hb'B, hb'd, hcomm⟩ := borel_comm_adj i hi hb x
    rw [← mul_assoc (wAdj i hi * uAdj i hi x) b g, hcomm, mul_assoc b', mul_assoc b',
      transforms_cyclic (vector_left ha) hf b' hb'B, value_swap_normChar_b' i hi hb hb'd]
  rw [hfun, padicBallInt_mul_left, padicBallInt_affine k hlam hyk
    (fun u => f (wAdj i hi * uAdj i hi u * g))]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hz0 : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero)
  have hfirst : value (normChar (fun _ => α ∘ Equiv.swap i i') p) b * (p : ℂ) ^ (-lam.valuation) *
      ((p : ℂ) ^ lam.valuation *
        padicBallInt p (k - lam.valuation) (fun u => f (wAdj i hi * uAdj i hi u * g))) =
      value (normChar (fun _ => α ∘ Equiv.swap i i') p) b *
        padicBallInt p (k - lam.valuation) (fun u => f (wAdj i hi * uAdj i hi u * g)) := by
    rw [mul_assoc, ← mul_assoc ((p : ℂ) ^ (-lam.valuation)), ← zpow_add₀ hp0, neg_add_cancel,
      zpow_zero, one_mul]
  rw [hfirst, transforms_cyclic (vector_left ha) hf b hb g, value_swap_normChar_b hα i hi hpair hb]
  have hsecond : value (normChar (fun _ => α ∘ Equiv.swap i i') p) b *
        (α i) ^ (2 * -lam.valuation) * f g * (1 - (p : ℂ)⁻¹) * (α i) ^ (2 * (k + 1)) /
          (1 - (α i) ^ 2) =
      value (normChar (fun _ => α ∘ Equiv.swap i i') p) b *
        (f g * (1 - (p : ℂ)⁻¹) * (α i) ^ (2 * (k - lam.valuation + 1)) / (1 - (α i) ^ 2)) := by
    have hze : (α i) ^ (2 * -lam.valuation) * (α i) ^ (2 * (k + 1)) =
        (α i) ^ (2 * (k - lam.valuation + 1)) := by
      rw [← zpow_add₀ hz0]
      congr 1
      ring
    rw [← hze]
    ring
  rw [hsecond, ← mul_add]

theorem normIntertwineAdjFn_vector {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1) :
    normIntertwineAdjFn (p := p) i hi (α i) (vector (normChar (fun _ => α) p)) =
      vector (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p) := by
  have ha := normChar_nz (p := p) hα
  have hα' : ∀ j, ‖(α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) j‖ = 1 := fun j => hα _
  have ha' := normChar_nz (p := p) hα'
  have h1 : normIntertwineAdjFn (p := p) i hi (α i) (vector (normChar (fun _ => α) p)) 1 = 1 := by
    have hk0 : GoodCutoff i hi (vector (p := p) (normChar (fun _ => α) p)) 1 0 := by
      refine ⟨le_rfl, fun x hx => ?_⟩
      rw [zpow_zero] at hx
      have hle : ‖x⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact (inv_lt_one_of_one_lt₀ hx).le
      rw [mul_one, vector_K ha (lAdj_mem_K i hi hle), vector_K ha (K p n).one_mem]
    unfold normIntertwineAdjFn
    rw [intertwineAdjFn_eq_rawIntertwine hα i hi hpair hne (mem_cyclic _) 1 hk0]
    unfold rawIntertwine
    have hball : padicBallInt p 0 (fun x => vector (p := p) (normChar (fun _ => α) p)
        (wAdj i hi * uAdj i hi x * 1)) = 1 := by
      rw [padicBallInt_congr (p := p) 0 (φ₂ := fun _ => 1) fun x hx => ?_, padicBallInt_const,
        zpow_zero, one_mul]
      rw [zpow_zero] at hx
      rw [mul_one, vector_K ha ((K p n).mul_mem (wAdj_mem_K i hi) (uAdj_mem_K i hi hx))]
    rw [hball, vector_K ha (K p n).one_mem, one_mul, zero_add, mul_one, zpow_two, ← sq]
    unfold normFactor
    have hz1 : 1 - (α i) ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
    have hden : 1 - (p : ℂ)⁻¹ * (α i) ^ 2 ≠ 0 := by
      intro heq
      have h2 : (p : ℂ)⁻¹ * (α i) ^ 2 = 1 := (sub_eq_zero.mp heq).symm
      have hn := congrArg norm h2
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, hα i, one_pow, mul_one,
        norm_one] at hn
      have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_p (p := p))
      linarith
    have hstep1 : 1 + (1 - (p : ℂ)⁻¹) * (α i) ^ 2 / (1 - (α i) ^ 2) =
        (1 - (p : ℂ)⁻¹ * (α i) ^ 2) / (1 - (α i) ^ 2) := by
      field_simp [hz1]
      ring
    rw [hstep1, div_mul_div_comm, mul_comm (1 - (α i) ^ 2), div_self (mul_ne_zero hden hz1)]
  funext g
  obtain ⟨b, hb, k, hk, rfl⟩ := iw g
  rw [normIntertwineAdjFn_transforms hα i hi hpair hne (mem_cyclic _) b hb k,
    vector_iw ha' hb hk]
  have hk_eq : normIntertwineAdjFn (p := p) i hi (α i) (vector (normChar (fun _ => α) p)) k =
      normIntertwineAdjFn (p := p) i hi (α i) (vector (normChar (fun _ => α) p)) 1 := by
    have hR := congrFun (normIntertwineAdjFn_R hα i hi hpair hne k (mem_cyclic _)) 1
    have hvk : R k (vector (p := p) (normChar (fun _ => α) p)) =
        vector (normChar (fun _ => α) p) := by
      funext x; exact vector_right ha x hk
    rw [hvk] at hR
    simpa only [R_apply, one_mul] using hR.symm
  rw [hk_eq, h1, mul_one]

theorem normIntertwineAdjFn_mem_cyclic {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1)
    {f : Fun p n} (hf : f ∈ cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    normIntertwineAdjFn i hi (α i) f ∈
      cyclic (p := p) (vector (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨h, rfl⟩
    rw [normIntertwineAdjFn_R hα i hi hpair hne h (mem_cyclic _),
      normIntertwineAdjFn_vector hα i hi hpair hne]
    exact cyclic_R _ h (mem_cyclic _)
  · have h0 : normIntertwineAdjFn i hi (α i) (0 : Fun p n) = 0 := by
      have h := normIntertwineAdjFn_smul hα i hi hpair hne 0
        (Submodule.zero_mem (cyclic (p := p) (vector (normChar (fun _ => α) p))))
      simpa using h
    rw [h0]
    exact Submodule.zero_mem _
  · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂
    rw [normIntertwineAdjFn_add hα i hi hpair hne hf₁ hf₂]
    exact Submodule.add_mem _ ih₁ ih₂
  · intro c f₁ hf₁ ih₁
    rw [normIntertwineAdjFn_smul hα i hi hpair hne c hf₁]
    exact Submodule.smul_mem _ c ih₁

def normIntertwineAdj {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n) (hi : i.val + 1 < n)
    (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1) :
    cyclic (p := p) (vector (normChar (fun _ => α) p)) →ₗ[ℂ]
    cyclic (p := p) (vector (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p)) where
  toFun f := ⟨normIntertwineAdjFn i hi (α i) f.val,
    normIntertwineAdjFn_mem_cyclic hα i hi hpair hne f.2⟩
  map_add' f₁ f₂ := Subtype.ext (normIntertwineAdjFn_add hα i hi hpair hne f₁.2 f₂.2)
  map_smul' c f := Subtype.ext (normIntertwineAdjFn_smul hα i hi hpair hne c f.2)

theorem normIntertwineAdj_R {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n) (hi : i.val + 1 < n)
    (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1) (h : G p n)
    (f : cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    (normIntertwineAdj hα i hi hpair hne ⟨R h f.val, cyclic_R _ h f.2⟩).val =
      R h (normIntertwineAdj hα i hi hpair hne f).val :=
  normIntertwineAdjFn_R hα i hi hpair hne h f.2

theorem normIntertwineAdj_spherical {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (i : Fin n)
    (hi : i.val + 1 < n) (hpair : α i * α ⟨i.val + 1, hi⟩ = 1) (hne : (α i) ^ 2 ≠ 1) :
    (normIntertwineAdj hα i hi hpair hne
      ⟨vector (normChar (fun _ => α) p), mem_cyclic _⟩).val =
      vector (normChar (fun _ => α ∘ Equiv.swap i ⟨i.val + 1, hi⟩) p) :=
  normIntertwineAdjFn_vector hα i hi hpair hne

end RankOneIntertwine

section SelfDualPairing

variable {p n : ℕ} [Fact p.Prime]

def cyclicCast {f₁ f₂ : Fun p n} (h : f₁ = f₂) : cyclic f₁ →ₗ[ℂ] cyclic f₂ where
  toFun x := ⟨x.val, h ▸ x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def αStep (α : Fin n → ℂ) : ℕ → Fin n → ℂ
  | 0 => α
  | k + 1 =>
    if h : 2 * k + 1 < n then
      αStep α k ∘ Equiv.swap ⟨2 * k, by omega⟩ ⟨2 * k + 1, h⟩
    else αStep α k

theorem αStep_unit {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ = 1) (k : ℕ) (j : Fin n) :
    ‖αStep α k j‖ = 1 := by
  induction k generalizing j with
  | zero => exact hα j
  | succ k ih =>
    unfold αStep
    split_ifs
    · exact ih _
    · exact ih _

theorem αStep_ge {α : Fin n → ℂ} (k : ℕ) (j : Fin n) (hj : 2 * k ≤ j.val) :
    αStep α k j = α j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    unfold αStep
    split_ifs with h
    · simp only [Function.comp_apply]
      have hne1 : j ≠ ⟨2 * k, by omega⟩ := fun he => by
        have := congrArg Fin.val he; simp at this; omega
      have hne2 : j ≠ ⟨2 * k + 1, h⟩ := fun he => by
        have := congrArg Fin.val he; simp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih j (by omega)
    · exact ih j (by omega)

theorem αStep_eq_inv {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) :
    αStep α m = fun i => (α i)⁻¹ := by
  have haux : ∀ k (hk : k ≤ m) (j : Fin n),
      αStep α k j = if j.val < 2 * k then (α j)⁻¹ else α j := by
    intro k
    induction k with
    | zero =>
      intro _ j
      simp [αStep]
    | succ k ih =>
      intro hk j
      have h2k : 2 * k + 1 < n := by have := hp.hm; omega
      simp only [αStep, h2k, ↓reduceDIte, Function.comp_apply]
      by_cases hj1 : j = ⟨2 * k, by omega⟩
      · rw [hj1, Equiv.swap_apply_left, ih (by omega), ite_eq_right (by simp),
          ite_eq_left (show 2 * k < 2 * (k + 1) by omega)]
        exact (inv_eq_of_mul_eq_one_right (hp.pair_mul ⟨k, by omega⟩)).symm
      · by_cases hj2 : j = ⟨2 * k + 1, h2k⟩
        · rw [hj2, Equiv.swap_apply_right, ih (by omega), ite_eq_right (by simp),
            ite_eq_left (show 2 * k + 1 < 2 * (k + 1) by omega)]
          exact (inv_eq_of_mul_eq_one_left (hp.pair_mul ⟨k, by omega⟩)).symm
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, ih (by omega)]
          have h1 : j.val ≠ 2 * k := fun h => hj1 (Fin.ext h)
          have h2 : j.val ≠ 2 * k + 1 := fun h => hj2 (Fin.ext h)
          have hiff : j.val < 2 * k ↔ j.val < 2 * (k + 1) := by omega
          by_cases hlt : j.val < 2 * k
          · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (mt hiff.mpr hlt)]
  funext j
  rw [haux m le_rfl j]
  by_cases h : j.val < 2 * m
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact (hp.tail_inv j (not_lt.mp h)).symm

def selfDualPrefix {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) :
    ∀ k, k ≤ m →
      cyclic (p := p) (vector (normChar (fun _ => α) p)) →ₗ[ℂ]
      cyclic (p := p) (vector (normChar (fun _ => αStep α k) p))
  | 0, _ => LinearMap.id
  | k + 1, _ =>
    have h2k : 2 * k + 1 < n := by have := hp.hm; omega
    have hαk : ∀ j, ‖αStep α k j‖ = 1 := αStep_unit hp.unit k
    have he0 : αStep α k ⟨2 * k, by omega⟩ = α ⟨2 * k, by omega⟩ :=
      αStep_ge k ⟨2 * k, by omega⟩ le_rfl
    have he1 : αStep α k ⟨2 * k + 1, h2k⟩ = α ⟨2 * k + 1, h2k⟩ :=
      αStep_ge k ⟨2 * k + 1, h2k⟩ (by simp)
    have hpair : αStep α k ⟨2 * k, by omega⟩ * αStep α k ⟨2 * k + 1, h2k⟩ = 1 := by
      rw [he0, he1]; exact hp.pair_mul ⟨k, by omega⟩
    have hne : (αStep α k ⟨2 * k, by omega⟩) ^ 2 ≠ 1 := by
      rw [he0]; exact hp.pair_ne ⟨k, by omega⟩
    have hstep : αStep α (k + 1) =
        αStep α k ∘ Equiv.swap ⟨2 * k, by omega⟩ ⟨2 * k + 1, h2k⟩ := by
      simp [αStep, h2k]
    (cyclicCast (by rw [hstep])).comp
      ((normIntertwineAdj hαk ⟨2 * k, by omega⟩ h2k hpair hne).comp
        (selfDualPrefix hp k (by omega)))

theorem selfDualPrefix_R {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) :
    ∀ k (hk : k ≤ m) (g : G p n)
      (f : cyclic (p := p) (vector (normChar (fun _ => α) p))),
      (selfDualPrefix hp k hk ⟨R g f.val, cyclic_R _ g f.2⟩).val =
        R g (selfDualPrefix hp k hk f).val
  | 0, _, _, _ => rfl
  | k + 1, hk, g, f => by
    have ih := selfDualPrefix_R hp k (by omega) g f
    have hsub : selfDualPrefix hp k (by omega) ⟨R g f.val, cyclic_R _ g f.2⟩ =
        ⟨R g (selfDualPrefix hp k (by omega) f).val,
          cyclic_R _ g (selfDualPrefix hp k (by omega) f).2⟩ :=
      Subtype.ext ih
    simp only [selfDualPrefix, LinearMap.comp_apply, cyclicCast, LinearMap.coe_mk, AddHom.coe_mk, hsub]
    exact normIntertwineAdj_R _ _ _ _ _ g _

theorem selfDualPrefix_spherical {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) :
    ∀ k (hk : k ≤ m),
      (selfDualPrefix hp k hk ⟨vector (normChar (fun _ => α) p), mem_cyclic _⟩).val =
        vector (normChar (fun _ => αStep α k) p)
  | 0, _ => rfl
  | k + 1, _ => by
    have ih := selfDualPrefix_spherical hp k (by omega)
    have h2k : 2 * k + 1 < n := by have := hp.hm; omega
    have hstep : αStep α (k + 1) =
        αStep α k ∘ Equiv.swap ⟨2 * k, by omega⟩ ⟨2 * k + 1, h2k⟩ := by
      simp [αStep, h2k]
    have hsub : selfDualPrefix hp k (by omega)
        ⟨vector (normChar (fun _ => α) p), mem_cyclic _⟩ =
        ⟨vector (normChar (fun _ => αStep α k) p), mem_cyclic _⟩ :=
      Subtype.ext ih
    simp only [selfDualPrefix, LinearMap.comp_apply, cyclicCast, LinearMap.coe_mk, AddHom.coe_mk, hsub]
    rw [normIntertwineAdj_spherical]
    simp only [hstep]

def selfDualMap {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) :
    cyclic (p := p) (vector (normChar (fun _ => α) p)) →ₗ[ℂ]
    cyclic (p := p) (vector (normChar (fun _ => fun i => (α i)⁻¹) p)) :=
  (cyclicCast (by rw [αStep_eq_inv hp])).comp (selfDualPrefix hp m le_rfl)

theorem selfDualMap_R {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) (g : G p n)
    (f : cyclic (p := p) (vector (normChar (fun _ => α) p))) :
    (selfDualMap hp ⟨R g f.val, cyclic_R _ g f.2⟩).val = R g (selfDualMap hp f).val :=
  selfDualPrefix_R hp m le_rfl g f

theorem selfDualMap_spherical {α : Fin n → ℂ} {m : ℕ} (hp : IsPaired α m) :
    (selfDualMap (p := p) hp ⟨vector (normChar (fun _ => α) p), mem_cyclic _⟩).val =
      vector (normChar (fun _ => fun i => (α i)⁻¹) p) := by
  have h := selfDualPrefix_spherical (p := p) hp m le_rfl
  simpa only [selfDualMap, LinearMap.comp_apply, cyclicCast, LinearMap.coe_mk, AddHom.coe_mk, αStep_eq_inv hp] using h

theorem value_mul_inv_eq_modChar {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) (b : G p n) :
    value (normChar (fun _ => α) p) b *
      value (normChar (fun _ => fun i => (α i)⁻¹) p) b = (modChar p n b : ℂ) := by
  unfold value modChar
  rw [← prod_mul_distrib, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have hα0 : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero)
  have hsq : ((Real.sqrt p : ℂ) ^ (2 : ℤ)) = (p : ℂ) := by
    rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have hsq0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)).ne'
  rw [← mul_zpow]
  unfold normChar
  have hprod : (α i * (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) *
      ((α i)⁻¹ * (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) =
      (p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val)) := by
    calc (α i * (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) *
          ((α i)⁻¹ * (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val)))
        = (α i * (α i)⁻¹) *
          ((Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val)) *
            (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) := by ring
      _ = (Real.sqrt p : ℂ) ^ (2 * (-((n : ℤ) - 1 - 2 * i.val))) := by
          rw [mul_inv_cancel₀ hα0, one_mul, ← zpow_add₀ hsq0]
          congr 1; ring
      _ = (p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val)) := by rw [_root_.zpow_mul, hsq]
  rw [hprod, ← _root_.zpow_mul, Complex.ofReal_zpow, Complex.ofReal_natCast]
  congr 1
  ring

end SelfDualPairing

end Selberg.Induction.PadicModel
