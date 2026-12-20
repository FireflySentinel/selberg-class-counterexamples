module

public import SelbergOrthogonality.Automorphic.RS.Bridge
public import SelbergOrthogonality.Automorphic.RS.WhitArch
public import SelbergOrthogonality.Automorphic.RS.WhitBound
public import SelbergOrthogonality.Automorphic.JPSS.Coset
public import SelbergOrthogonality.Automorphic.JPSS.WInt

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal Selberg.Automorphic.Reduce
open Selberg.Automorphic.Eisenstein (Euc FinSB finPart ratToR)
open Selberg.Automorphic.JPSS (PosQ dP dPR dR dR_val iwInt_shift boxA unipSub mem_unipSub
  conj_mem_unipSub dPR_eq
  measurableSet_boxA integrableOn_domD integrableOn_boxA summable_boxA integral_fundH_tsum
  setIntegral_boxA Hj_zero_eq_unipSub)
open Selberg.Automorphic.Arch (iwInt UnipU psiR IsUnipR expDiag rhoB)
open scoped ENNReal SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

variable {r : ℕ}

def psiW (φ φ' : AdelicGL (r + 1) → ℂ) (Φ : 𝓢(Euc (r + 1), ℂ)) (Φf : FinSB (r + 1))
    (x : AdelicGL (r + 1)) : ℂ :=
  whit φ x * starRingEnd ℂ (whit φ' x) * (‖term Φ Φf x 1 (eLast (r + 1))‖ : ℂ)

theorem whit_smul_Hj {n : ℕ} {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ Hj (n := n) 0) (g : AdelicGL n) : whit φ (γ • g) = whit φ g := by
  refine Subgroup.closure_induction (p := fun γ _ => ∀ g : AdelicGL n, whit φ (γ • g) = whit φ g)
    ?_ ?_ ?_ ?_ (mem_closure_of_UT0 γ (mem_Hj.mp hγ)) g
  · rintro _ ⟨c, q, rfl⟩ g
    rw [smul_def, rationalPoint_colGL]
    have h1 := whit_real hφ c (fun r => (q r : ℝ))
      (g.1, colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2)
    have h2 := whit_rat hφ c q g
    change whit φ (colGL c (fun r => (q r : ℝ)) * g.1,
      colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2) = _
    rw [h1, h2, ← mul_assoc, ← chi_add, neg_add_cancel, chi_zero, one_mul]
  · intro g
    rw [one_smul]
  · intro a b _ _ ha hb g
    rw [mul_smul, ha, hb]
  · intro a _ ha g
    rw [← ha (a⁻¹ • g), smul_inv_smul]

theorem vecMul_eLast_unip {u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hu : u.IsUpperTriangular)
    (hd : ∀ i, u i i = 1) : Matrix.vecMul (ratToR (eLast (r + 1))) u = ratToR (eLast (r + 1)) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, ratToR, eLast]
  rw [Finset.sum_eq_single (Fin.last r)]
  · by_cases hj : j = Fin.last r
    · subst hj
      simp [hd]
    · have hlt : j < Fin.last r := lt_of_le_of_ne (Fin.le_last j) hj
      have hne : ¬ ((j : ℕ) = r) := fun h => hj (Fin.ext (by simp; omega))
      simp [hne]
      exact hu hlt
  · intro b _ hb
    have hne : ¬ ((b : ℕ) = r) := fun h => hb (Fin.ext (by simp; omega))
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem term_unip {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} {u : GL (Fin (r + 1)) ℝ}
    (hu : u ∈ unipSub ℝ (r + 1)) (y : GL (Fin (r + 1)) ℝ) (h : GL (Fin (r + 1)) FiniteAdeles) :
    term Φ Φf ((u * y, h) : AdelicGL (r + 1)) 1 (eLast (r + 1)) =
      term Φ Φf ((y, h) : AdelicGL (r + 1)) 1 (eLast (r + 1)) := by
  simp only [term, one_smul]
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, vecMul_eLast_unip hu.1 hu.2]

theorem psi_mul_conj (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    psiR (-(2 * Real.pi * I)) u * starRingEnd ℂ (psiR (-(2 * Real.pi * I)) u) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, psiR, Complex.norm_exp]
  have e : (-(2 * (Real.pi : ℂ) * I) * ∑ i : Fin r, ((u i.castSucc i.succ : ℝ) : ℂ)).re = 0 := by
    rw [← Complex.ofReal_sum]
    simp
  rw [e, Real.exp_zero]
  norm_num

theorem psiW_unip {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} {u : GL (Fin (r + 1)) ℝ}
    (hu : u ∈ unipSub ℝ (r + 1)) (y : GL (Fin (r + 1)) ℝ) (h : GL (Fin (r + 1)) FiniteAdeles) :
    psiW φ φ' Φ Φf (u * y, h) = psiW φ φ' Φ Φf (y, h) := by
  have hU : IsUnipR (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := ⟨hu.2, fun i j hij => hu.1 hij⟩
  have h1 := whit_Whit hφ h u y hU
  have h2 := whit_Whit hφ' h u y hU
  simp only at h1 h2
  rw [psiW, psiW, term_unip hu, h1, h2, map_mul]
  have := psi_mul_conj (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
  linear_combination (whit φ (y, h) * starRingEnd ℂ (whit φ' (y, h)) *
    (‖term Φ Φf ((y, h) : AdelicGL (r + 1)) 1 (eLast (r + 1))‖ : ℂ)) * this

theorem psiW_Hj {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} {γ : GL (Fin (r + 1)) ℚ}
    (hγ : γ ∈ Hj (n := r + 1) 0) (x : AdelicGL (r + 1)) :
    psiW φ φ' Φ Φf (γ • x) = psiW φ φ' Φ Φf x := by
  rw [psiW, psiW, whit_smul_Hj hφ hγ, whit_smul_Hj hφ' hγ, ← term_lastRow,
    mem_mira.mp (Hj_le_mira (Hj_mono (Nat.zero_le _) hγ))]

theorem psiW_dP_unip {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (t : PosQ (r + 1)) (u y : GL (Fin (r + 1)) ℝ)
    (κ : GL (Fin (r + 1)) FiniteAdeles) (hu : UnipU u) :
    psiW φ φ' Φ Φf (dP t • ((u * y, κ) : AdelicGL (r + 1))) =
      psiW φ φ' Φ Φf (dP t • ((y, κ) : AdelicGL (r + 1))) := by
  have hc : dPR t * u * (dPR t)⁻¹ ∈ unipSub ℝ (r + 1) := by
    rw [dPR_eq]
    exact conj_mem_unipSub (dR t) (mem_unipSub.mpr hu)
  have e : dPR t * (u * y) = (dPR t * u * (dPR t)⁻¹) * (dPR t * y) := by group
  change psiW φ φ' Φ Φf (dPR t * (u * y), _) = psiW φ φ' Φ Φf (dPR t * y, _)
  rw [e, psiW_unip hφ hφ' hc]

theorem adNorm_rat_smul {n : ℕ} (γ : GL (Fin n) ℚ) (x : AdelicGL n) : adNorm (γ • x) = adNorm x := by
  rw [smul_def, adNorm_mul, adNorm_rationalPoint, one_mul]

def rsF (φ φ' : AdelicGL (r + 1) → ℂ) (Φ : 𝓢(Euc (r + 1), ℂ)) (Φf : FinSB (r + 1)) (σ : ℝ)
    (x : AdelicGL (r + 1)) : ℂ :=
  psiW φ φ' Φ Φf x * ((adNorm x ^ σ : ℝ) : ℂ)

theorem rsF_smul {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (σ : ℝ) :
    ∀ γ ∈ unipSub ℚ (r + 1), ∀ x : AdelicGL (r + 1),
      rsF φ φ' Φ Φf σ (γ • x) = rsF φ φ' Φ Φf σ x := fun γ hγ x => by
  rw [← Hj_zero_eq_unipSub] at hγ
  rw [rsF, rsF, psiW_Hj hφ hφ' hγ, adNorm_rat_smul]

theorem rsF_boxA {φ φ' : AdelicGL (r + 1) → ℂ} {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)}
    (σ : ℝ) (t : PosQ (r + 1)) :
    EqOn (fun x => rsF φ φ' Φ Φf σ (dP t • x)) (fun x => psiW φ φ' Φ Φf (dP t • x) *
      Complex.exp ((σ : ℂ) * Real.log |((x.1 : GL (Fin (r + 1)) ℝ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det|)) (boxA (r + 1)) := by
  intro x hx
  have hpos : 0 < |((x.1 : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| :=
    abs_pos.mpr (Matrix.isUnits_det_units x.1).ne_zero
  simp only [rsF]
  rw [adNorm_rat_smul, adNorm_of_mem_Kf hx.2, Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
  push_cast
  ring_nf

def logT (t : PosQ (r + 1)) : Fin (r + 1) → ℝ := fun i => Real.log (t.1 i : ℝ)

theorem dPR_eq_expDiag (t : PosQ (r + 1)) : dPR t = expDiag (logT t) := by
  refine Units.ext ?_
  rw [dPR_eq]
  show Matrix.diagonal (fun i => ((dR t i : ℝˣ) : ℝ)) = Matrix.diagonal fun i => Real.exp (logT t i)
  congr 1
  funext i
  rw [dR_val, logT, Real.exp_log (by exact_mod_cast t.2 i)]

theorem iwInt_dP (t : PosQ (r + 1)) (G : AdelicGL (r + 1) → ℂ) (κ : GL (Fin (r + 1)) FiniteAdeles)
    (s : ℂ) :
    iwInt (r + 1) (fun y => G (dP t • ((y, κ) : AdelicGL (r + 1)))) s =
      Complex.exp (-(s * ((∑ i, logT t i : ℝ) : ℂ)) + (rhoB (logT t) : ℂ)) *
        iwInt (r + 1) (fun y => G (y, Reduce.ratGL (r + 1) (dP t) * κ)) s := by
  rw [← iwInt_shift (fun y => G (y, Reduce.ratGL (r + 1) (dP t) * κ)) (logT t) s,
    ← dPR_eq_expDiag]
  rfl

def boxT (φ φ' : AdelicGL (r + 1) → ℂ) (Φ : 𝓢(Euc (r + 1), ℂ)) (Φf : FinSB (r + 1)) (σ : ℝ)
    (t : PosQ (r + 1)) : ℂ :=
  Complex.exp (-((σ : ℂ) * ((∑ i, logT t i : ℝ) : ℂ)) + (rhoB (logT t) : ℂ)) *
    ∫ κ in (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)),
      ((iwC (haarB (r + 1)) : ℝ) : ℂ) *
        iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, Reduce.ratGL (r + 1) (dP t) * κ)) σ
      ∂haarF (r + 1)

theorem boxA_eq_boxT {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (σ : ℝ) (t : PosQ (r + 1))
    (hint : IntegrableOn (fun x => rsF φ φ' Φ Φf σ (dP t • x)) (boxA (r + 1)) (haarA (r + 1))) :
    ∫ x in boxA (r + 1), rsF φ φ' Φ Φf σ (dP t • x) ∂haarA (r + 1) = boxT φ φ' Φ Φf σ t := by
  rw [setIntegral_congr_fun measurableSet_boxA (rsF_boxA σ t),
    setIntegral_boxA (σ : ℂ) (fun u y κ hu => psiW_dP_unip hφ hφ' t u y κ hu)
      (hint.congr_fun (rsF_boxA σ t) measurableSet_boxA), boxT, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun κ => ?_)
  simp only
  rw [iwInt_dP]
  ring

theorem rsInt_eq_tsum_boxT {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {σ : ℝ} (hσ : 1 < σ) {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ') {τ τ' : ℝ}
    (hτ : UnitCentral τ φ) (hτ' : UnitCentral τ' φ')
    (hA1 : Admissible (rsMeasure (r + 1)) fun g => φ g * starRingEnd ℂ (φ g))
    (hA2 : Admissible (rsMeasure (r + 1)) fun g => φ' g * starRingEnd ℂ (φ' g)) :
    Summable (fun t => ‖boxT φ φ' Φ Φf σ t‖) ∧
    rsInt (rsMeasure (r + 1)) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf
      ((σ : ℂ) + ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ)) =
      ∑' t : PosQ (r + 1), boxT φ φ' Φ Φf σ t := by
  obtain ⟨hI, hE⟩ := rsInt_eq_haarA (n := r + 1) (by omega) hΦ hΦf hσ hφ hφ' hc hc' hτ hτ'
    hA1 hA2
  have hI' : IntegrableOn (rsF φ φ' Φ Φf σ) (fundH (unipSub ℚ (r + 1))) (haarA (r + 1)) := by
    rw [← Hj_zero_eq_unipSub]
    exact hI
  have hQ := rsF_smul hφ hφ' (Φ := Φ) (Φf := Φf) σ
  have hD := integrableOn_domD hQ hI'
  have ht : ∀ t, ∫ x in boxA (r + 1), rsF φ φ' Φ Φf σ (dP t • x) ∂haarA (r + 1) =
      boxT φ φ' Φ Φf σ t := fun t => boxA_eq_boxT hφ hφ' σ t (integrableOn_boxA hD t)
  refine ⟨by simpa only [ht] using summable_boxA hD, ?_⟩
  rw [hE]
  change ∫ x in fundH (Hj (n := r + 1) 0), rsF φ φ' Φ Φf σ x ∂haarA (r + 1) = _
  rw [Hj_zero_eq_unipSub, integral_fundH_tsum hQ hI']
  exact tsum_congr ht

end Selberg.Automorphic.RS
