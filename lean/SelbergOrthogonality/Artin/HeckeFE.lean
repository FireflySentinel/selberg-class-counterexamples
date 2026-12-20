module

public import SelbergOrthogonality.Artin.Hecke
public import SelbergOrthogonality.Artin.Coeff
public import SelbergOrthogonality.Artin.NonVanish
public import SelbergOrthogonality.Artin.Gauss
public import SelbergOrthogonality.Artin.LatticeSum
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace Complex Filter Topology Finset
open scoped ComplexConjugate nonZeroDivisors

namespace Selberg.Artin

lemma sq_le_two_Qf (p : ℤ × ℤ) : p.1 ^ 2 ≤ 2 * Qf p ∧ p.2 ^ 2 ≤ 2 * Qf p := by
  simp only [Qf]
  constructor <;> nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

lemma Qf_nonneg (p : ℤ × ℤ) : 0 ≤ Qf p := by
  simp only [Qf]
  nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

lemma elt_ne_zero {p : ℤ × ℤ} (hp : p ≠ 0) : elt p ≠ 0 := by
  intro h
  apply hp
  have := congrArg coords h
  rwa [coords_elt, show (0 : O) = elt 0 from elt_zero.symm, coords_elt] at this

lemma Qf_pos {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < (Qf p).natAbs := by
  rw [Int.natAbs_pos, ← nf_elt]
  exact mt nf_eq_zero.mp (elt_ne_zero hp)

lemma summable_Qf {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : ℤ × ℤ => ((Qf p).natAbs : ℝ) ^ (-σ) := by
  have hE := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)
  rw [← (finTwoArrowEquiv ℤ).summable_iff]
  refine (hE.mul_left (2 ^ σ)).of_nonneg_of_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun x => ?_
  simp only [Function.comp_apply]
  set p := finTwoArrowEquiv ℤ x
  by_cases hx : x = 0
  · have : p = 0 := by simp [p, hx]
    rw [this, show Qf 0 = 0 by simp [Qf], Int.natAbs_zero, Nat.cast_zero,
      Real.zero_rpow (by linarith)]
    positivity
  have hp : p ≠ 0 := by
    intro h
    exact hx ((finTwoArrowEquiv ℤ).injective (h.trans (by ext <;> simp)))
  have hn : ((Qf p).natAbs : ℝ) = (Qf p : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast Qf_nonneg p)]
  have hxle : ‖x‖ ≤ Real.sqrt (2 * Qf p) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Int.norm_eq_abs]
    apply Real.abs_le_sqrt
    have h := sq_le_two_Qf p
    fin_cases i
    · simpa [p] using (by exact_mod_cast h.1 : ((p.1 : ℝ)) ^ 2 ≤ 2 * Qf p)
    · simpa [p] using (by exact_mod_cast h.2 : ((p.2 : ℝ)) ^ 2 ≤ 2 * Qf p)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : ‖x‖ ^ 2 / 2 ≤ ((Qf p).natAbs : ℝ) := by
    rw [hn]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Qf p by positivity [Qf_nonneg p])
    nlinarith [pow_le_pow_left₀ (norm_nonneg x) hxle 2]
  calc ((Qf p).natAbs : ℝ) ^ (-σ) ≤ (‖x‖ ^ 2 / 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    _ = 2 ^ σ * ‖x‖ ^ (-(2 * σ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg x), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
          mul_comm]
        congr 2
        push_cast
        ring

variable (χ : PrimChar)

def latG (s : ℂ) (p : ℤ × ℤ) : ℂ := cc χ.χ (elt p) * ((Qf p).natAbs : ℂ) ^ (-s)

lemma latG_zero (s : ℂ) : latG χ s 0 = 0 := by simp [latG, elt_zero, cc_zero]

lemma norm_latG_le (s : ℂ) (p : ℤ × ℤ) : ‖latG χ s p‖ ≤ ((Qf p).natAbs : ℝ) ^ (-s.re) := by
  by_cases hp : p = 0
  · subst hp
    rw [latG_zero, norm_zero]
    positivity
  rw [latG, norm_mul, Complex.norm_natCast_cpow_of_pos (Qf_pos hp), neg_re]
  exact mul_le_of_le_one_left (by positivity) (norm_cc_le _ _)

lemma summable_latG {s : ℂ} (hs : 1 < s.re) : Summable (latG χ s) :=
  Summable.of_norm_bounded (summable_Qf hs) (norm_latG_le χ s)

lemma sum_latG (s : ℂ) (N : ℕ) : ∑ p ∈ Ell N, latG χ s p =
    U1.card • ∑ k ∈ Icc 1 N, LSeries.term (twist artinL χ) s k := by
  rw [← sum_erase _ (latG_zero χ s)]
  have e1 : ∑ p ∈ (Ell N).erase 0, latG χ s p =
      ∑ p ∈ (Ell N).erase 0, (fun a : O => cc χ.χ a * ((nf a).natAbs : ℂ) ^ (-s)) (elt p) := by
    refine sum_congr rfl fun p _ => ?_
    simp only [latG, nf_elt]
  rw [e1]
  refine (sum_erase_gen (fun a : O => cc χ.χ a * ((nf a).natAbs : ℂ) ^ (-s))
    (fun u a => ?_) N).trans ?_
  · simp only [cc_unit_mul, nf_mul, nf_unit u.isUnit, one_mul]
  rw [sum_Tset]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    have := (mem_Icc.mp hk).1
    omega
  rw [LSeries.term_of_ne_zero hk0]
  have e2 : ∀ I ∈ idealsOfNorm k, cc χ.χ (gen I) * ((nf (gen I)).natAbs : ℂ) ^ (-s) =
      ψI I * χ.χ k * (k : ℂ) ^ (-s) := by
    intro I hI
    have hn : (nf (gen I)).natAbs = k := by
      rw [← absNorm_eq_nf, Int.natAbs_natCast, mem_idealsOfNorm.mp hI]
    rw [hn, cc, ψI, ← absNorm_eq_nf, mem_idealsOfNorm.mp hI]
    simp
  rw [sum_congr rfl e2, ← sum_mul, ← sum_mul, ← bcoef, artinL_eq_bA, Complex.cpow_neg, div_eq_mul_inv]
  simp [twist, bA, hk0]

theorem hasSum_latG {s : ℂ} (hs : 1 < s.re) :
    HasSum (latG χ s) (U1.card * LSeries (twist artinL χ) s) := by
  have hsum := summable_latG χ hs
  have hmono : Monotone Ell := fun a b hab p hp =>
    mem_Ell.mpr ((mem_Ell.mp hp).trans (by exact_mod_cast hab))
  have hcov : ∀ p, ∃ N, p ∈ Ell N := fun p =>
    ⟨(Qf p).natAbs, mem_Ell.mpr (by rw [Int.natCast_natAbs]; exact le_abs_self _)⟩
  have h1 : Tendsto (fun N => ∑ p ∈ Ell N, latG χ s p) atTop (𝓝 (∑' p, latG χ s p)) :=
    (hsum.hasSum : Tendsto _ atTop _).comp (tendsto_atTop_finset_of_monotone hmono hcov)
  have hL := ((Automorphic.hasProd_twist (D := 2) (fun p _ => artinSatake_card p)
    (fun p _ => artinSatake_norm p) χ hs).1).hasSum
  have h2 : Tendsto (fun N => ∑ k ∈ Icc 1 N, LSeries.term (twist artinL χ) s k) atTop
      (𝓝 (LSeries (twist artinL χ) s)) := by
    refine (hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp only [Function.comp_apply]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), LSeries.term_zero,
      zero_add]
    rfl
  have h3 : Tendsto (fun N => ∑ p ∈ Ell N, latG χ s p) atTop
      (𝓝 (U1.card * LSeries (twist artinL χ) s)) := by
    refine (h2.const_mul (U1.card : ℂ)).congr fun N => ?_
    rw [sum_latG, nsmul_eq_mul]
  rw [← tendsto_nhds_unique h1 h3]
  exact hsum.hasSum

def wχ : Eis → ℂ := Function.extend (algebraMap O Eis) (cc χ.χ) 0

lemma wχ_coe (a : O) : wχ χ (a : Eis) = cc χ.χ a :=
  RingOfIntegers.coe_injective.extend_apply _ _ a

def Λ1 : FractionalIdeal (𝓞 Eis)⁰ Eis := 1

def Mq : FractionalIdeal (𝓞 Eis)⁰ Eis := ((Ideal.span {fc χ.q} : Ideal O) : FractionalIdeal (𝓞 Eis)⁰ Eis)

lemma mem_Λ1 {x : Eis} : x ∈ Λ1 ↔ ∃ y : O, (y : Eis) = x := FractionalIdeal.mem_one_iff _

lemma mem_Mq {x : Eis} : x ∈ Mq χ ↔ ∃ y : O, ((fc χ.q * y : O) : Eis) = x := by
  rw [Mq, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx'
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), rfl⟩

def latQ : Lat χ.q where
  Λ := (Λ1 : Submodule O Eis).toAddSubgroup
  M := (Mq χ : Submodule O Eis).toAddSubgroup
  hΛ x := by rw [Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe, mem_Λ1]
  hM x := by rw [Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe, mem_Mq]

lemma elt_inj {p p' : ℤ × ℤ} (h : elt p = elt p') : p = p' := by
  rw [← coords_elt p, ← coords_elt p', h]

lemma conj_natCast_cpow (n : ℕ) (z : ℂ) : conj ((n : ℂ) ^ z) = (n : ℂ) ^ conj z := by
  have h := Complex.conj_cpow (n : ℂ) z (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  rw [h, Complex.conj_conj]

lemma eqOn_of_re_gt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have hnear : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  have hev : ∀ᶠ z in 𝓝[≠] (2 : ℂ), f z = g z := by
    filter_upwards [nhdsWithin_le_nhds hnear] with z hz
    exact h z hz
  funext z
  exact (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2)
    hev.frequently (Set.mem_univ z)

lemma differentiable_conj_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun z => conj (f (conj z)) := fun z => by
  have h := (hf (conj z)).conj_conj
  rw [Complex.conj_conj] at h
  exact h

lemma U1_card_pos : 0 < U1.card := Finset.card_pos.mpr ⟨_, one_mem_U1⟩

end Selberg.Artin
