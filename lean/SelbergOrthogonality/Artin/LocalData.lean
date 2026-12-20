module

public import SelbergDefinitions.Artin.LocalData
public import SelbergOrthogonality.Artin.LocalTypes
public import SelbergOrthogonality.Reflection.Setup

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped ComplexConjugate

namespace Selberg.Artin

open Prescription

theorem norm_recipPowerSum_le {P : ℂ[X]} (hP : UnitPoly P) (k : ℕ) :
    ‖recipPowerSum P k‖ ≤ P.natDegree := by
  unfold recipPowerSum
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    have hn := hP.unit_root r ((mem_roots hP.ne_zero).mp hr)
    simp [hn]
  · rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    exact_mod_cast card_roots' _

theorem recipPowerSum_conj {P : ℂ[X]} (h : P.roots.map (starRingEnd ℂ) = P.roots) (k : ℕ) :
    conj (recipPowerSum P k) = recipPowerSum P k := by
  unfold recipPowerSum
  conv_rhs => rw [← h]
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp [map_inv₀, map_pow]

namespace Types

variable {d : ℕ} (T : Types d)

theorem ε_cases (d : ℕ) : ε d = 1 ∨ ε d = -1 := by
  rcases neg_one_pow_eq_or ℂ d with h | h <;> simp [ε, h]

theorem n_ge (p : ℕ) : 4 ≤ T.n p := by
  have := T.len _ (T.mem p)
  unfold n
  omega

theorem n_add (p : ℕ) : T.n p + (T.Zf p).length + 1 = d := by
  have := T.len _ (T.mem p)
  unfold n
  omega

theorem W_norm (p : ℕ) {t : ℝ} (ht : |t| < 1) : ∀ w ∈ (t : ℂ) :: T.Zf p, ‖w‖ < 1 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
  · exact T.norm_lt _ (T.mem p) w hw

theorem unitPoly_Q (p : ℕ) {t : ℝ} (ht : |t| < 1) : UnitPoly (T.Q p t) :=
  unitPoly_bQ (by have := T.n_ge p; omega) (ε_cases d) (T.W_norm p ht)

theorem natDegree_Q (p : ℕ) (t : ℝ) : (T.Q p t).natDegree = d := by
  have hε0 : ε d ≠ 0 := by rcases ε_cases d with h | h <;> rw [h] <;> norm_num
  rw [Q, natDegree_bQ (by have := T.n_ge p; omega) hε0, List.length_cons]
  have := T.n_add p
  omega

theorem S_low (p : ℕ) (hp : p.Prime) (t : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    T.S p k t = (t : ℂ) ^ k + T.bpow p k := by
  rw [S, Q, recipPowerSum_bQ _ _ hk1 (by have := T.n_ge p; omega), List.map_cons, List.sum_cons]
  rw [bpow, ← T.psum_eq p hp k hk1 hk3]
  rfl

theorem bpow_real (p k : ℕ) : (T.bpow p k).im = 0 := by
  have h : conj (T.bpow p k) = T.bpow p k := by
    unfold bpow
    conv_rhs => rw [← T.B_conj p]
    rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    simp [map_pow]
  exact Complex.conj_eq_iff_im.mp h

theorem norm_bpow_le (p k : ℕ) : ‖T.bpow p k‖ ≤ 2 := by
  unfold bpow
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    simp only [Function.comp_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (T.B_norm p b hb)
  · rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    exact_mod_cast T.B_card p

theorem Q_roots_conj (p : ℕ) (t : ℝ) :
    (T.Q p t).roots.map (starRingEnd ℂ) = (T.Q p t).roots := by
  have hc : conj (ε d) = ε d := by rcases ε_cases d with h | h <;> rw [h] <;> simp
  refine bQ_roots_map_conj _ hc ?_
  rw [List.map_cons, Complex.conj_ofReal]
  exact (T.conj_perm _ (T.mem p)).cons _

theorem S_real (p k : ℕ) (t : ℝ) : (T.S p k t).im = 0 :=
  Complex.conj_eq_iff_im.mp (recipPowerSum_conj (T.Q_roots_conj p t) k)

theorem bK_le (p : ℕ) :
    bK (T.n p) (ε d) (T.Zf p) ≤ (T.Zs.map fun Z => bK (d - Z.length - 1) (ε d) Z).sum := by
  refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.mpr ⟨_, T.mem p, rfl⟩)
  obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hx
  exact bK_nonneg _ _ _

theorem sum_bK_nonneg : 0 ≤ (T.Zs.map fun Z => bK (d - Z.length - 1) (ε d) Z).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hx
    exact bK_nonneg _ _ _

theorem one_le_CLval : 1 ≤ T.CLval := by
  have := T.sum_bK_nonneg
  have h2 : (0 : ℝ) ≤ 2 ^ d + 1 := by positivity
  unfold CLval
  nlinarith

theorem S_lip (p : ℕ) {t t' : ℝ} (ht : |t| < 1) (ht' : |t'| < 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖T.S p k t - T.S p k t'‖ ≤ T.CLval * ((k : ℝ) + 1) ^ T.CLval * |t - t'| := by
  have h := recipPowerSum_bQ_lip (n := T.n p) (by have := T.n_ge p; omega) (ε_cases d)
    (T.norm_lt _ (T.mem p)) ht ht' hk
  rw [T.n_add p] at h
  refine h.trans ?_
  have hb := T.bK_le p
  have hb0 := bK_nonneg (T.n p) (ε d) (T.Zf p)
  have hs0 := T.sum_bK_nonneg
  have h2 : (0 : ℝ) ≤ 2 ^ d + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hC1 : bK (T.n p) (ε d) (T.Zf p) * (2 ^ d + 1) ≤ T.CLval := by
    unfold CLval
    have := mul_le_mul_of_nonneg_right hb h2
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hexp : (2 * d + 3 : ℝ) ≤ T.CLval := by
    unfold CLval
    have := mul_nonneg hs0 h2
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hpow : (k : ℝ) ^ (2 * d + 3) ≤ ((k : ℝ) + 1) ^ T.CLval := by
    calc (k : ℝ) ^ (2 * d + 3) ≤ ((k : ℝ) + 1) ^ (2 * d + 3) :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) _
      _ = ((k : ℝ) + 1) ^ ((2 * d + 3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((k : ℝ) + 1) ^ T.CLval := by
          apply Real.rpow_le_rpow_of_exponent_le hk1
          push_cast
          exact hexp
  have hta := abs_nonneg (t - t')
  have hkp : 0 ≤ (k : ℝ) ^ (2 * d + 3) := by positivity
  apply mul_le_mul_of_nonneg_right _ hta
  exact mul_le_mul hC1 hpow hkp (by linarith [T.one_le_CLval])

def local' (P : Reflection.Params) (hts : P.ts ≤ 1 / 2) (hCL : T.CLval ≤ P.CL) :
    Reflection.Local P where
  s p k t := (T.S p k t).re - (T.bpow p k).re
  s_low p k t hk1 hk3 _ := by
    rw [T.S_low p p.2 t hk1 hk3, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  s_bound p k t _ ht := by
    have ht1 : |t| < 1 := by linarith
    have h1 : ‖T.S p k t‖ ≤ d := by
      have := norm_recipPowerSum_le (T.unitPoly_Q p ht1) k
      rwa [T.natDegree_Q] at this
    have h2 := T.norm_bpow_le p k
    have h3 : |(T.S p k t).re| ≤ ‖T.S p k t‖ := Complex.abs_re_le_norm _
    have h4 := Complex.abs_re_le_norm (T.bpow p k)
    have h5 : (d + 2 : ℝ) ≤ T.CLval := by
      unfold CLval
      have := mul_nonneg T.sum_bK_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ d + 1)
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    calc |(T.S p k t).re - (T.bpow p k).re| ≤ |(T.S p k t).re| + |(T.bpow p k).re| :=
          abs_sub _ _
      _ ≤ d + 2 := by linarith
      _ ≤ P.CL := h5.trans hCL
  s_lip p k t t' hk ht ht' := by
    have ht1 : |t| < 1 := by linarith
    have ht1' : |t'| < 1 := by linarith
    have h := T.S_lip p ht1 ht1' (k := k) (by omega)
    have e : (T.S p k t).re - (T.bpow p k).re - ((T.S p k t').re - (T.bpow p k).re) =
        (T.S p k t - T.S p k t').re := by rw [Complex.sub_re]; ring
    rw [e]
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have hta := abs_nonneg (t - t')
    apply mul_le_mul_of_nonneg_right _ hta
    apply mul_le_mul hCL (Real.rpow_le_rpow_of_exponent_le hk1 hCL) (by positivity)
      (by linarith [T.one_le_CLval])

end Types

end Selberg.Artin
