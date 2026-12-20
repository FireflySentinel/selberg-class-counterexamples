module

public import SelbergOrthogonality.Artin.CubicGRH
public import SelbergOrthogonality.Artin.Assemble

@[expose] public section

noncomputable section

open Complex PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection

lemma artinL_im (n : ℕ) : (artinL n).im = 0 := by
  have h : ∀ p, ∀ j, (coeff j (LParam.localFactor (artinSatake p))).im = 0 := by
    intro p j
    have := Automorphic.coeff_localFactor_conj (artinSatake p) j
    rw [show (artinSatake p).map (starRingEnd ℂ) = artinSatake p from (artinTypes 11 le_rfl).B_conj p] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  rw [artinL]
  by_cases hn : n = 0
  · subst hn; simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero _ hn, Finsupp.prod]
  induction n.factorization.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Complex.mul_im, ih, h, zero_mul, mul_zero, add_zero]

lemma twist_artinL_pbar (χ : PrimChar) (n : ℕ) :
    twist artinL (pbar χ) n = conj (twist artinL χ n) := by
  simp only [twist, ArithmeticFunction.coe_mk]
  rw [map_mul, Complex.conj_eq_iff_im.mpr (artinL_im n)]
  exact congrArg _ (val_inv χ n)

lemma conj_lseries (f : ℕ → ℂ) (s : ℂ) :
    conj (LSeries f (conj s)) = LSeries (fun n => conj (f n)) s := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, conj_natCast_cpow,
      Complex.conj_conj]

def ArtinCompletion (χ : PrimChar) : Prop :=
  ∃ ΛM : ℂ → ℂ, Differentiable ℂ ΛM ∧ QuadraticGrowth ΛM ∧
    (∀ s : ℂ, 1 < s.re → ΛM s = Jf χ.q s * LSeries (twist artinL χ) s) ∧
    (∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s : ℂ, ΛM s = v * conj (ΛM (1 - conj s))) ∧
    ∀ s : ℂ, ΛM s = 0 → s.re = 1 / 2

theorem heckeCompletion_of (h : ∀ χ, ArtinCompletion χ) : HeckeCompletion := by
  choose M hMd hMg hM1 hv hMz using h
  choose v hvn hvfe using hv
  refine ⟨M, v, fun χ => ⟨hMd χ, hMg χ, hM1 χ, hvn χ, ?_, hvfe χ, hMz χ⟩⟩
  have hq := χ.pos.ne'
  have e : M (pbar χ) = fun s => conj (M χ (conj s)) := by
    refine eqOn_of_re_gt (hMd _) (differentiable_conj_conj (hMd χ)) fun s hs => ?_
    have hs' : 1 < (conj s).re := by simpa using hs
    rw [hM1 _ s hs, hM1 χ _ hs', map_mul, Jf_conj hq, conj_lseries]
    congr 1
    exact LSeries_congr (fun {n} _ => twist_artinL_pbar χ n) s
  have h2 : M χ 2 ≠ 0 := fun h0 => by
    have := hMz χ 2 h0
    norm_num at this
  have h1 := hvfe (pbar χ) (-1)
  have h3 := hvfe χ (-1)
  simp only [e, map_neg, map_one, Complex.conj_conj, sub_neg_eq_add] at h1 h3
  norm_num at h1 h3
  rw [h3, map_mul, Complex.conj_conj, map_ofNat] at h1
  exact (mul_right_cancel₀ h2 h1).symm

theorem hecke_completion : HeckeCompletion :=
  heckeCompletion_of fun χ => by
    obtain ⟨ΛM, hd, hL, hg, hv, hz⟩ := artin_completion_rh χ
    exact ⟨ΛM, hd, hg, hL, hv, hz⟩

end Selberg.Artin
