module

public import SelbergOrthogonality.Automorphic.RS.GoodPlace
public import SelbergOrthogonality.Automorphic.RS.Box
public import SelbergOrthogonality.Automorphic.RS.PosQFin
public import SelbergOrthogonality.Automorphic.RS.Euler4
public import SelbergOrthogonality.Automorphic.Mult.Cauchy

@[expose] public section

noncomputable section

open Finset Matrix MvPolynomial MeasureTheory Selberg.Automorphic.Local Selberg.Automorphic.Reduce
  Selberg.Automorphic.Cusp Selberg.Automorphic.Measure Rat.HeightOneSpectrum
open Selberg.Automorphic.Eisenstein (FinSB finPart Euc)
open Selberg.Automorphic.JPSS (PosQ SPos dP coe_dP toP_locG_dP wP_mem setIntegral_Kf_mul_left
  iwInt_const_mul mem_Kf_iff_local rhoB_add rhoB_eq_sum pr_symm)
open Selberg.Automorphic.Arch (iwInt rhoB)
open scoped ComplexConjugate SchwartzMap ENNReal

namespace Selberg.Automorphic.RS

variable {n r : ℕ}

open Classical in
def goodW (p : ℕ) (β : Fin n → ℂ) (μ : Fin n → ℤ) : ℂ :=
  if (∀ i, 0 ≤ μ i) ∧ Antitone μ then
    ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw fun i => (μ i).toNat) * aeval β (schur fun i => (μ i).toNat)
  else 0

theorem natZ_toNat {μ : Fin n → ℤ} (h : ∀ i, 0 ≤ μ i) : natZ (fun i => (μ i).toNat) = μ :=
  funext fun i => Int.toNat_of_nonneg (h i)

theorem antitone_natZ {l : Fin n → ℕ} : Antitone (natZ l) ↔ Antitone l :=
  ⟨fun h _ _ hab => by simpa [natZ] using h hab, fun h _ _ hab => by
    simp only [natZ]
    exact_mod_cast h hab⟩

theorem goodW_natZ (p : ℕ) (β : Fin n → ℂ) {l : Fin n → ℕ} (hl : Antitone l) :
    goodW p β (natZ l) = ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) * aeval β (schur l) := by
  have e : (fun i => (natZ l i).toNat) = l := funext fun i => by simp [natZ]
  rw [goodW, ite_eq_left ⟨fun i => by simp [natZ], antitone_natZ.mpr hl⟩, e]

theorem goodW_zero (p : ℕ) (β : Fin n → ℂ) : goodW p β 0 = 1 := by
  have h := goodW_natZ p β (l := 0) antitone_const
  rw [natZ_zero] at h
  rw [h, schur_zero, map_one, mul_one]
  have : cw (0 : Fin n → ℕ) = 0 := by simp [cw]
  rw [this, neg_zero, zpow_zero]

theorem goodW_of_not_antitone (p : ℕ) (β : Fin n → ℂ) {μ : Fin n → ℤ} (h : ¬ Antitone μ) :
    goodW p β μ = 0 := by
  rw [goodW, ite_eq_right fun h' => h h'.2]

theorem goodW_of_neg (p : ℕ) (β : Fin n → ℂ) {μ : Fin n → ℤ} (h : ¬ ∀ i, 0 ≤ μ i) :
    goodW p β μ = 0 := by
  rw [goodW, ite_eq_right fun h' => h h'.1]

theorem psiW_good {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} {v : Place} {β γ : Fin (r + 1) → ℂ}
    (hE : ExactAt φ (pr v) β) (hE' : ExactAt φ' (pr v) γ) (hΦ : GoodPhi Φf v)
    (y : GL (Fin (r + 1)) ℝ) {h k : GL (Fin (r + 1)) FiniteAdeles}
    (hh : localComponent v h = 1) (hk : k ∈ Kf (r + 1)) (μ : Fin (r + 1) → ℤ) :
    psiW φ φ' Φ Φf (y, h * adD {v} (fun _ => μ) * k) =
      goodW (pr v) β μ * conj (goodW (pr v) γ μ) * psiW φ φ' Φ Φf (y, h * k) := by
  obtain ⟨w1, w2⟩ := whit_good hφ hE y hh hk
  obtain ⟨w1', -⟩ := whit_good hφ' hE' y hh hk
  obtain ⟨f1, f2⟩ := finPart_good hΦ (Nat.succ_pos r) hh hk μ
  simp only [psiW, term, norm_mul]
  by_cases ha : Antitone μ
  · by_cases h0 : 0 ≤ μ ⟨r + 1 - 1, by omega⟩
    · have hnn : ∀ i, 0 ≤ μ i := fun i => le_trans h0 (ha (Fin.mk_le_mk.mpr (by omega)))
      rw [f1 h0]
      obtain ⟨l, rfl⟩ : ∃ l, μ = natZ l := ⟨_, (natZ_toNat hnn).symm⟩
      have hla := antitone_natZ.mp ha
      rw [w1 l hla, w1' l hla, goodW_natZ _ _ hla, goodW_natZ _ _ hla]
      simp only [map_mul, map_zpow₀, Complex.conj_ofReal]
      ring
    · rw [f2 (not_le.mp h0), goodW_of_neg _ _ fun h' => h0 (h' _)]
      simp
  · rw [w2 μ ha, goodW_of_not_antitone _ _ ha]
    simp

def powQ (v : Place) (μ : Fin n → ℤ) : PosQ n :=
  ⟨fun i => (pr v : ℚ) ^ μ i,
    fun i => zpow_pos (by exact_mod_cast (Fact.out : (pr v).Prime).pos) _⟩

def mulP (t : PosQ n) (v : Place) (μ : Fin n → ℤ) : PosQ n :=
  ⟨fun i => t.1 i * (powQ v μ).1 i, fun i => mul_pos (t.2 i) ((powQ v μ).2 i)⟩

theorem dP_mulP (t : PosQ n) (v : Place) (μ : Fin n → ℤ) :
    dP (mulP t v μ) = dP t * dP (powQ v μ) := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_dP, coe_dP, coe_dP, diagonal_mul_diagonal]
  rfl

def epsP (v : Place) (μ : Fin n → ℤ) : GL (Fin n) FiniteAdeles :=
  (adD {v} fun _ => μ)⁻¹ * ratGL n (dP (powQ v μ))

theorem epsP_mem (v : Place) (μ : Fin n → ℤ) : epsP v μ ∈ Kf n := by
  refine mem_Kf_iff_local.mpr fun w => ?_
  rw [epsP, map_mul, map_mul, map_inv, map_inv, toP_locG_dP]
  by_cases hw : w = v
  · subst hw
    have e : (fun i => padicValRat (pr w) ((powQ w μ).1 i)) = μ := funext fun i => by
      simp only [powQ]
      rw [padicValRat.zpow, padicValRat.self (Fact.out : (pr w).Prime).one_lt, mul_one]
    rw [e, toP_locG_adD _ _ (mem_singleton_self w)]
    change (pD μ)⁻¹ * (pD μ * _) ∈ _
    rw [inv_mul_cancel_left]
    exact wP_mem w _
  · have h1 : locG w (adD {v} fun _ => μ) = 1 :=
      Units.ext (by rw [val_locG, localComponent_adD_of_notMem _ _ (by simpa using hw),
        Units.val_one])
    have hne : pr w ≠ pr v := fun h => hw (Selberg.Automorphic.JPSS.pr_injective h)
    have e : (fun i => padicValRat (pr w) ((powQ v μ).1 i)) = 0 := funext fun i => by
      simp only [powQ, Pi.zero_apply]
      rw [padicValRat.zpow, padicValRat.of_nat, padicValNat_primes hne, Nat.cast_zero, mul_zero]
    rw [h1, map_one, inv_one, one_mul, e, pD_zero, one_mul]
    exact wP_mem w _

theorem ratGL_mulP (t : PosQ n) (v : Place) (μ : Fin n → ℤ) :
    ratGL n (dP (mulP t v μ)) = ratGL n (dP t) * adD {v} (fun _ => μ) * epsP v μ := by
  rw [dP_mulP, map_mul, epsP]
  group

theorem coe_toP_locG_dP (v : Place) (t : PosQ n) :
    ((toP v (locG v (ratGL n (dP t))) : GL (Fin n) ℚ_[pr v]) : Matrix (Fin n) (Fin n) ℚ_[pr v]) =
      diagonal fun i => ((t.1 i : ℚ) : ℚ_[pr v]) := by
  ext i j
  rw [Selberg.Automorphic.JPSS.toP_locG_ratGL_apply, coe_dP, diagonal_apply, diagonal_apply]
  split_ifs <;> simp

theorem commute_toP_dP (v : Place) (t : PosQ n) (μ : Fin n → ℤ) :
    Commute (toP v (locG v (ratGL n (dP t)))) (pD (p := pr v) μ) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_toP_locG_dP, coe_pD, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem toP_dP_mem (v : Place) {t : PosQ n} (ht : ∀ i, padicValRat (pr v) (t.1 i) = 0) :
    toP v (locG v (ratGL n (dP t))) ∈ congr (p := pr v) n 0 := by
  rw [toP_locG_dP]
  have e : (fun i => padicValRat (pr v) (t.1 i)) = 0 := funext ht
  rw [e, pD_zero, one_mul]
  exact wP_mem v t

theorem good_split {v : Place} {h : GL (Fin n) FiniteAdeles}
    (hK : toP v (locG v h) ∈ congr (p := pr v) n 0)
    (hc : ∀ μ : Fin n → ℤ, Commute (toP v (locG v h)) (pD μ)) {k : GL (Fin n) FiniteAdeles}
    (hk : k ∈ Kf n) :
    ∃ h' k', localComponent v h' = 1 ∧ k' ∈ Kf n ∧ h * k = h' * k' ∧
      ∀ μ : Fin n → ℤ, h * adD {v} (fun _ => μ) * k = h' * adD {v} (fun _ => μ) * k' := by
  obtain ⟨h', hh', hh'v, -⟩ := peel v h
  have hL : liftGL v (locG v h) ∈ Kf n := localMaximalCompact_le_Kf v (by
    rw [← ofP_toP v (locG v h)]
    exact liftGL_mem_Kv v hK)
  refine ⟨h', liftGL v (locG v h) * k, hh'v, mul_mem hL hk, ?_, fun μ => ?_⟩
  · conv_lhs => rw [hh']
    rw [mul_assoc]
  · have hcomm : liftGL v (locG v h) * adD {v} (fun _ => μ) =
        adD {v} (fun _ => μ) * liftGL v (locG v h) := by
      rw [adD_single, ← map_mul, ← map_mul]
      congr 1
      rw [← ofP_toP v (locG v h), ← map_mul, ← map_mul]
      exact congrArg (ofP v) (hc μ).eq
    conv_lhs => rw [hh']
    rw [mul_assoc h', hcomm]
    simp only [mul_assoc]

theorem psiW_mulP {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} {v : Place} {β γ : Fin (r + 1) → ℂ}
    (hE : ExactAt φ (pr v) β) (hE' : ExactAt φ' (pr v) γ) (hΦ : GoodPhi Φf v)
    {t : PosQ (r + 1)} (ht : ∀ i, padicValRat (pr v) (t.1 i) = 0) (μ : Fin (r + 1) → ℤ)
    (y : GL (Fin (r + 1)) ℝ) {κ : GL (Fin (r + 1)) FiniteAdeles} (hκ : κ ∈ Kf (r + 1)) :
    psiW φ φ' Φ Φf (y, ratGL (r + 1) (dP (mulP t v μ)) * κ) =
      goodW (pr v) β μ * conj (goodW (pr v) γ μ) *
        psiW φ φ' Φ Φf (y, ratGL (r + 1) (dP t) * (epsP v μ * κ)) := by
  obtain ⟨h', k', hh', hk', e0, e1⟩ := good_split (toP_dP_mem v ht) (commute_toP_dP v t)
    (mul_mem (epsP_mem v μ) hκ)
  rw [ratGL_mulP, mul_assoc _ (epsP v μ), e1 μ, e0, psiW_good hφ hφ' hE hE' hΦ y hh' hk']

open Classical in
def cR (n : ℕ) (p : ℕ) (σ : ℝ) (μ : Fin n → ℤ) : ℝ :=
  if ∀ i, 0 ≤ μ i then
    Real.exp ((∑ i, (μ i : ℝ) * ((n : ℝ) - 1 - 2 * (i : ℕ) - σ)) * Real.log p)
  else 0

theorem expo_eq (σ : ℝ) (z : Fin (r + 1) → ℝ) :
    -(σ * ∑ i, z i) + rhoB z = ∑ i, z i * (((r + 1 : ℕ) : ℝ) - 1 - 2 * (i : ℕ) - σ) := by
  rw [rhoB_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem logT_mulP (t : PosQ (r + 1)) (v : Place) (μ : Fin (r + 1) → ℤ) :
    logT (mulP t v μ) = fun i => logT t i + (μ i : ℝ) * Real.log (pr v) := by
  funext i
  have hp : ((pr v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : (pr v).Prime).ne_zero
  simp only [logT, mulP, powQ]
  push_cast
  rw [Real.log_mul (by exact_mod_cast (t.2 i).ne') (zpow_ne_zero _ hp), Real.log_zpow]

theorem pre_mulP (σ : ℝ) (t : PosQ (r + 1)) (v : Place) (μ : Fin (r + 1) → ℤ) :
    Complex.exp (-((σ : ℂ) * ((∑ i, logT (mulP t v μ) i : ℝ) : ℂ)) +
        (rhoB (logT (mulP t v μ)) : ℂ)) =
      Complex.exp (-((σ : ℂ) * ((∑ i, logT t i : ℝ) : ℂ)) + (rhoB (logT t) : ℂ)) *
        ((Real.exp ((∑ i, (μ i : ℝ) * (((r + 1 : ℕ) : ℝ) - 1 - 2 * (i : ℕ) - σ)) *
          Real.log (pr v)) : ℝ) : ℂ) := by
  have h1 : ∀ z : Fin (r + 1) → ℝ, -((σ : ℂ) * ((∑ i, z i : ℝ) : ℂ)) + (rhoB z : ℂ) =
      ((-(σ * ∑ i, z i) + rhoB z : ℝ) : ℂ) := fun z => by push_cast; ring
  rw [h1, h1, expo_eq, expo_eq, Complex.ofReal_exp, ← Complex.exp_add, logT_mulP]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem boxT_mulP {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} {v : Place} {β γ : Fin (r + 1) → ℂ}
    (hE : ExactAt φ (pr v) β) (hE' : ExactAt φ' (pr v) γ) (hΦ : GoodPhi Φf v) (σ : ℝ)
    {t : PosQ (r + 1)} (ht : ∀ i, padicValRat (pr v) (t.1 i) = 0) (μ : Fin (r + 1) → ℤ) :
    boxT φ φ' Φ Φf σ (mulP t v μ) =
      (cR (r + 1) (pr v) σ μ : ℂ) * (goodW (pr v) β μ * conj (goodW (pr v) γ μ)) *
        boxT φ φ' Φ Φf σ t := by
  have hK : MeasurableSet (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)) :=
    isOpen_Kf.measurableSet
  set G : GL (Fin (r + 1)) FiniteAdeles → ℂ := fun κ => ((iwC (haarB (r + 1)) : ℝ) : ℂ) *
    iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, ratGL (r + 1) (dP t) * κ)) σ with hG
  have key : ∀ κ ∈ (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)),
      ((iwC (haarB (r + 1)) : ℝ) : ℂ) *
        iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, ratGL (r + 1) (dP (mulP t v μ)) * κ)) σ =
      (goodW (pr v) β μ * conj (goodW (pr v) γ μ)) * G (epsP v μ * κ) := by
    intro κ hκ
    have e : (fun y => psiW φ φ' Φ Φf (y, ratGL (r + 1) (dP (mulP t v μ)) * κ)) = fun y =>
        (goodW (pr v) β μ * conj (goodW (pr v) γ μ)) *
          psiW φ φ' Φ Φf (y, ratGL (r + 1) (dP t) * (epsP v μ * κ)) :=
      funext fun y => psiW_mulP hφ hφ' hE hE' hΦ ht μ y hκ
    rw [e, iwInt_const_mul, hG]
    ring
  unfold boxT
  rw [setIntegral_congr_fun hK key, integral_const_mul, setIntegral_Kf_mul_left (f := G) (epsP_mem v μ),
    pre_mulP]
  by_cases h0 : ∀ i, 0 ≤ μ i
  · rw [cR, ite_eq_left h0]
    ring
  · rw [goodW_of_neg _ _ h0]
    simp

theorem cR_natZ (p : ℕ) (hp : 0 < p) (σ : ℝ) (l : Fin n → ℕ) :
    cR n p σ (natZ l) = √(p : ℝ) ^ (2 * cw l) * ((p : ℝ) ^ (-σ)) ^ (∑ i, l i) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [cR, ite_eq_left (fun i => by simp [natZ]), _root_.zpow_mul,
    show √(p : ℝ) ^ (2 : ℤ) = p by rw [zpow_two, Real.mul_self_sqrt hp'.le],
    ← Real.rpow_intCast, Real.rpow_def_of_pos hp', Real.rpow_def_of_pos hp', ← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 1
  simp only [natZ, cw]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cR_zero (p : ℕ) (σ : ℝ) : cR n p σ 0 = 1 := by
  simp [cR]

theorem cR_nonneg (p : ℕ) (σ : ℝ) (μ : Fin n → ℤ) : 0 ≤ cR n p σ μ := by
  rw [cR]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem cR_of_neg (p : ℕ) (σ : ℝ) {μ : Fin n → ℤ} (h : ∃ i, μ i < 0) : cR n p σ μ = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [cR, ite_eq_right fun h' => absurd (h' i) (not_le.mpr hi)]

def fRS (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (v : Place) (μ : Fin n → ℤ) : ℂ :=
  (cR n (pr v) σ μ : ℂ) * (goodW (pr v) (β (pr v)) μ * conj (goodW (pr v) (γ (pr v)) μ))

theorem fRS_zero (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (v : Place) : fRS σ β γ v 0 = 1 := by
  rw [fRS, cR_zero, goodW_zero, goodW_zero]
  simp

theorem hasSum_fRS (S T : ParameterSystem) (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (v : Place)
    (hS : S (pr v) = univ.val.map (β (pr v))) (hT : T (pr v) = univ.val.map (γ (pr v)))
    (hβ : ∀ i, ‖β (pr v) i‖ ^ 2 * (pr v : ℝ) ^ (-σ) < 1)
    (hγ : ∀ i, ‖γ (pr v) i‖ ^ 2 * (pr v : ℝ) ^ (-σ) < 1) :
    Summable (fun μ => ‖fRS σ β γ v μ‖) ∧ HasSum (fRS σ β γ v) (rankinFactor S T (pr v) σ) := by
  have hp := (Fact.out : (pr v).Prime).pos
  have h := good_local_pair S T hp hS hT (goodW (pr v) (β (pr v))) (goodW (pr v) (γ (pr v)))
    (fun l hl => by rw [goodW_natZ _ _ hl, goodW_zero, mul_one])
    (fun t ht => goodW_of_not_antitone _ _ ht)
    (fun l hl => by rw [goodW_natZ _ _ hl, goodW_zero, mul_one])
    (cR n (pr v) σ) (fun l _ => cR_natZ _ hp σ l) (fun t _ ht => cR_of_neg _ σ ht) hβ hγ
  rw [goodW_zero, goodW_zero, map_one, one_mul, one_mul] at h
  exact h

theorem enorm_fRS_diag (σ : ℝ) (β : ℕ → Fin n → ℂ) (v : Place) (μ : Fin n → ℤ) :
    ‖fRS σ β β v μ‖ₑ = ENNReal.ofReal (cR n (pr v) σ μ) * ‖goodW (pr v) (β (pr v)) μ‖ₑ ^ 2 := by
  rw [fRS, enorm_mul, enorm_mul, RCLike.enorm_conj, ← sq, ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg (cR_nonneg _ _ _)]

theorem tsum_enorm_fRS_diag (S : ParameterSystem) (σ : ℝ) (β : ℕ → Fin n → ℂ) (v : Place)
    (hS : S (pr v) = univ.val.map (β (pr v)))
    (hβ : ∀ i, ‖β (pr v) i‖ ^ 2 * (pr v : ℝ) ^ (-σ) < 1) :
    ∑' μ, ‖fRS σ β β v μ‖ₑ = ‖rankinFactor S S (pr v) σ‖ₑ := by
  have hp := (Fact.out : (pr v).Prime).pos
  simp_rw [enorm_fRS_diag]
  rw [good_local S hp hS (goodW (pr v) (β (pr v)))
    (fun l hl => by rw [goodW_natZ _ _ hl, goodW_zero, mul_one])
    (fun t ht => goodW_of_not_antitone _ _ ht) (fun μ => ENNReal.ofReal (cR n (pr v) σ μ))
    (fun l _ => by rw [cR_natZ _ hp σ l]) (fun t _ ht => by rw [cR_of_neg _ σ ht, ENNReal.ofReal_zero])
    hβ, goodW_zero, enorm_one, one_pow, one_mul]

theorem posQEquiv_mulP (t : PosQ n) (v : Place) (μ : Fin n → ℤ) :
    posQEquiv (mulP t v μ) = posQEquiv t + Finsupp.single v μ := by
  classical
  refine Finsupp.ext fun w => funext fun i => ?_
  rw [Finsupp.add_apply, Pi.add_apply, posQEquiv_apply, posQEquiv_apply, Finsupp.single_apply]
  change padicValRat (pr w) (t.1 i * (pr v : ℚ) ^ μ i) = _
  rw [padicValRat.mul (t.2 i).ne'
    (zpow_ne_zero _ (by exact_mod_cast (Fact.out : (pr v).Prime).ne_zero)), padicValRat.zpow,
    padicValRat.of_nat]
  split_ifs with h
  · subst h
    rw [padicValNat_self]
    simp
  · rw [padicValNat_primes fun e => h (Selberg.Automorphic.JPSS.pr_injective e).symm]
    simp

theorem posQEquiv_symm_add (l : Place →₀ (Fin n → ℤ)) (v : Place) (μ : Fin n → ℤ) :
    posQEquiv.symm (l + Finsupp.single v μ) = mulP (posQEquiv.symm l) v μ := by
  rw [Equiv.symm_apply_eq, posQEquiv_mulP, Equiv.apply_symm_apply]

theorem padicValRat_posQEquiv_symm (l : Place →₀ (Fin n → ℤ)) (v : Place) (i : Fin n) :
    padicValRat (pr v) ((posQEquiv.symm l).1 i) = l v i := by
  rw [← posQEquiv_apply, Equiv.apply_symm_apply]

theorem boxT_hmul {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (σ : ℝ) (β γ : ℕ → Fin (r + 1) → ℂ)
    (S0 : Finset Place) (hE : ∀ v ∉ S0, ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v ∉ S0, ExactAt φ' (pr v) (γ (pr v))) (hΦ : ∀ v ∉ S0, GoodPhi Φf v) :
    ∀ v ∉ S0, ∀ l : Place →₀ (Fin (r + 1) → ℤ), l v = 0 → ∀ μ,
      boxT φ φ' Φ Φf σ (posQEquiv.symm (l + Finsupp.single v μ)) =
        boxT φ φ' Φ Φf σ (posQEquiv.symm l) * fRS σ β γ v μ := by
  intro v hv l hl μ
  rw [posQEquiv_symm_add, boxT_mulP hφ hφ' (hE v hv) (hE' v hv) (hΦ v hv) σ
    (fun i => by rw [padicValRat_posQEquiv_symm, hl]; rfl) μ, fRS]
  ring

theorem boxT_split {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (σ : ℝ) (β γ : ℕ → Fin (r + 1) → ℂ)
    (S0 : Finset Place) (hE : ∀ v ∉ S0, ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v ∉ S0, ExactAt φ' (pr v) (γ (pr v))) (hΦ : ∀ v ∉ S0, GoodPhi Φf v)
    (hA : Summable fun t => ‖boxT φ φ' Φ Φf σ t‖)
    (hP : Summable fun l : {v // v ∉ S0} →₀ (Fin (r + 1) → ℤ) =>
      ‖l.prod fun v μ => fRS σ β γ v.1 μ‖) :
    HasProd (fun v : {v // v ∉ S0} => ∑' μ, fRS σ β γ v μ)
        (∏' v : {v // v ∉ S0}, ∑' μ, fRS σ β γ v μ) ∧
      ∑' t, boxT φ φ' Φ Φf σ t =
        (∑' l : Supp (Fin (r + 1) → ℤ) S0, boxT φ φ' Φ Φf σ (posQEquiv.symm l)) *
          ∏' v : {v // v ∉ S0}, ∑' μ, fRS σ β γ v μ := by
  classical
  rw [tsum_posQ]
  exact hasProd_split_complex (fun l => boxT φ φ' Φ Φf σ (posQEquiv.symm l)) (fRS σ β γ) S0
    (fun v _ => fRS_zero σ β γ v) (boxT_hmul hφ hφ' σ β γ S0 hE hE' hΦ)
    ((summable_posQ_iff fun t => ‖boxT φ φ' Φ Φf σ t‖).mpr hA) hP

theorem boxT_split_ennreal {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (σ : ℝ) (β γ : ℕ → Fin (r + 1) → ℂ)
    (S0 : Finset Place) (hE : ∀ v ∉ S0, ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v ∉ S0, ExactAt φ' (pr v) (γ (pr v))) (hΦ : ∀ v ∉ S0, GoodPhi Φf v) :
    ∑' t, ‖boxT φ φ' Φ Φf σ t‖ₑ =
      (∑' l : Supp (Fin (r + 1) → ℤ) S0, ‖boxT φ φ' Φ Φf σ (posQEquiv.symm l)‖ₑ) *
        ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β γ v μ‖ₑ := by
  classical
  rw [tsum_posQ]
  refine (hasProd_split_ennreal (fun l => ‖boxT φ φ' Φ Φf σ (posQEquiv.symm l)‖ₑ)
    (fun v μ => ‖fRS σ β γ v μ‖ₑ) S0 (fun v _ => by rw [fRS_zero, enorm_one])
    fun v hv l hl μ => ?_).2
  rw [boxT_hmul hφ hφ' σ β γ S0 hE hE' hΦ v hv l hl μ, enorm_mul]

theorem boxT_euler {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (S T : ParameterSystem) (σ : ℝ)
    (β γ : ℕ → Fin (r + 1) → ℂ) (S0 : Finset Place)
    (hE : ∀ v ∉ S0, ExactAt φ (pr v) (β (pr v))) (hE' : ∀ v ∉ S0, ExactAt φ' (pr v) (γ (pr v)))
    (hΦ : ∀ v ∉ S0, GoodPhi Φf v)
    (hS : ∀ v ∉ S0, S (pr v) = univ.val.map (β (pr v)))
    (hT : ∀ v ∉ S0, T (pr v) = univ.val.map (γ (pr v)))
    (hβ : ∀ v ∉ S0, ∀ i, ‖β (pr v) i‖ ^ 2 * (pr v : ℝ) ^ (-σ) < 1)
    (hγ : ∀ v ∉ S0, ∀ i, ‖γ (pr v) i‖ ^ 2 * (pr v : ℝ) ^ (-σ) < 1)
    (hA : Summable fun t => ‖boxT φ φ' Φ Φf σ t‖)
    (hP : Summable fun l : {v // v ∉ S0} →₀ (Fin (r + 1) → ℤ) =>
      ‖l.prod fun v μ => fRS σ β γ v.1 μ‖) :
    ∃ L', HasProd (fun v : {v // v ∉ S0} => rankinFactor S T (pr v) σ) L' ∧
      ∑' t, boxT φ φ' Φ Φf σ t =
        (∑' l : Supp (Fin (r + 1) → ℤ) S0, boxT φ φ' Φ Φf σ (posQEquiv.symm l)) * L' := by
  obtain ⟨h1, h2⟩ := boxT_split hφ hφ' σ β γ S0 hE hE' hΦ hA hP
  have e : (fun v : {v // v ∉ S0} => ∑' μ, fRS σ β γ v μ) =
      fun v : {v // v ∉ S0} => rankinFactor S T (pr v) σ := funext fun v =>
    (hasSum_fRS S T σ β γ v (hS v v.2) (hT v v.2) (hβ v v.2) (hγ v v.2)).2.tsum_eq
  rw [e] at h1 h2
  exact ⟨_, h1, h2⟩

theorem two_mul_enorm_fRS_le (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (v : Place) (μ : Fin n → ℤ) :
    2 * ‖fRS σ β γ v μ‖ₑ ≤ ‖fRS σ β β v μ‖ₑ + ‖fRS σ γ γ v μ‖ₑ := by
  have hc := cR_nonneg (n := n) (pr v) σ μ
  have key : 2 * ‖fRS σ β γ v μ‖ ≤ ‖fRS σ β β v μ‖ + ‖fRS σ γ γ v μ‖ := by
    simp only [fRS, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.norm_conj]
    have := mul_nonneg hc (sq_nonneg (‖goodW (pr v) (β (pr v)) μ‖ - ‖goodW (pr v) (γ (pr v)) μ‖))
    nlinarith
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal key

theorem one_le_tsum_enorm_fRS (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (v : Place) :
    1 ≤ ∑' μ, ‖fRS σ β γ v μ‖ₑ :=
  (le_of_eq (by rw [fRS_zero, enorm_one])).trans (ENNReal.le_tsum 0)

theorem tsum_enorm_fRS_le (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (v : Place) :
    ∑' μ, ‖fRS σ β γ v μ‖ₑ ≤ (∑' μ, ‖fRS σ β β v μ‖ₑ) * ∑' μ, ‖fRS σ γ γ v μ‖ₑ := by
  set X := ∑' μ, ‖fRS σ β γ v μ‖ₑ
  set A := ∑' μ, ‖fRS σ β β v μ‖ₑ
  set B := ∑' μ, ‖fRS σ γ γ v μ‖ₑ
  have h2 : 2 * X ≤ A + B := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun μ => two_mul_enorm_fRS_le σ β γ v μ
  have hA : 1 ≤ A := one_le_tsum_enorm_fRS σ β β v
  have hB : 1 ≤ B := one_le_tsum_enorm_fRS σ γ γ v
  have h3 : A + B ≤ 2 * (A * B) := by
    rw [two_mul]
    exact add_le_add (le_of_eq_of_le (mul_one A).symm (mul_le_mul' le_rfl hB))
      (le_of_eq_of_le (one_mul B).symm (mul_le_mul' hA le_rfl))
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp (h2.trans h3)

theorem summable_fRS_prod (σ : ℝ) (β γ : ℕ → Fin n → ℂ) (S0 : Finset Place)
    (hβ : ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (hγ : ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ γ γ v μ‖ₑ ≠ ⊤) :
    Summable fun l : {v // v ∉ S0} →₀ (Fin n → ℤ) => ‖l.prod fun v μ => fRS σ β γ v.1 μ‖ := by
  classical
  have h1 : ∀ (β γ : ℕ → Fin n → ℂ) (v : {v // v ∉ S0}), ‖fRS σ β γ v.1 0‖ₑ = 1 :=
    fun β γ v => by rw [fRS_zero, enorm_one]
  have hX := hasProd_finsupp_ennreal (M := Fin n → ℤ)
    (fun (v : {v // v ∉ S0}) (μ : Fin n → ℤ) => ‖fRS σ β γ v.1 μ‖ₑ) (h1 β γ)
  have hA := hasProd_finsupp_ennreal (M := Fin n → ℤ)
    (fun (v : {v // v ∉ S0}) (μ : Fin n → ℤ) => ‖fRS σ β β v.1 μ‖ₑ) (h1 β β)
  have hB := hasProd_finsupp_ennreal (M := Fin n → ℤ)
    (fun (v : {v // v ∉ S0}) (μ : Fin n → ℤ) => ‖fRS σ γ γ v.1 μ‖ₑ) (h1 γ γ)
  have key : ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β γ v μ‖ₑ ≠ ⊤ := by
    rw [hA.tprod_eq] at hβ
    rw [hB.tprod_eq] at hγ
    rw [hX.tprod_eq]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hβ hγ) (hasProd_le_mul_ennreal hX hA hB
      (fun v => one_le_tsum_enorm_fRS σ β β v.1) (fun v => one_le_tsum_enorm_fRS σ γ γ v.1)
      fun v => tsum_enorm_fRS_le σ β γ v.1)
  exact summable_norm_finsupp_prod (ι := {v // v ∉ S0}) (M := Fin n → ℤ)
    (fun v μ => fRS σ β γ v.1 μ) (fun v => fRS_zero σ β γ v.1) key

def placesBelow (N : ℕ) : Finset Place :=
  (Finset.range N).preimage pr Selberg.Automorphic.JPSS.pr_injective.injOn

theorem mem_placesBelow {N : ℕ} {v : Place} : v ∈ placesBelow N ↔ pr v < N := by
  simp [placesBelow]

def primesFromEquiv (N : ℕ) : {v // v ∉ placesBelow N} ≃ primesFrom N where
  toFun v := ⟨pr v.1, Fact.out, not_lt.mp fun h => v.2 (mem_placesBelow.mpr h)⟩
  invFun p := ⟨primesEquiv.symm ⟨p.1, p.2.1⟩, fun h => by
    rw [mem_placesBelow, pr_symm] at h
    exact absurd p.2.2 (not_le.mpr h)⟩
  left_inv v := Subtype.ext (primesEquiv.symm_apply_eq.mpr (Subtype.ext rfl))
  right_inv p := Subtype.ext (pr_symm _ _)

theorem boxT_hsplit {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (S T : ParameterSystem) (N : ℕ) (σ : ℝ)
    (β γ : ℕ → Fin (r + 1) → ℂ)
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (hΦ : ∀ v : Place, N ≤ pr v → GoodPhi Φf v)
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p))
    (hβ : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1)
    (hγ : ∀ p ∈ primesFrom N, ∀ i, ‖γ p i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1)
    (hA : Summable fun t => ‖boxT φ φ' Φ Φf σ t‖)
    (hdβ : ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (hdγ : ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ γ γ v μ‖ₑ ≠ ⊤) :
    HasProd (fun p : primesFrom N => rankinFactor S T p σ)
        (∏' p : primesFrom N, rankinFactor S T p σ) ∧
      ∑' t : PosQ (r + 1), boxT φ φ' Φ Φf σ t =
        (∏' p : primesFrom N, rankinFactor S T p σ) *
          ∑' a : SPos (r + 1) N, boxT φ φ' Φ Φf σ a.1 := by
  have hn : ∀ v, v ∉ placesBelow N → N ≤ pr v := fun v hv =>
    not_lt.mp fun h => hv (mem_placesBelow.mpr h)
  have hp : ∀ v, v ∉ placesBelow N → pr v ∈ primesFrom N := fun v hv => ⟨Fact.out, hn v hv⟩
  obtain ⟨L', h1, h2⟩ := boxT_euler hφ hφ' S T σ β γ (placesBelow N)
    (fun v hv => hE v (hn v hv)) (fun v hv => hE' v (hn v hv)) (fun v hv => hΦ v (hn v hv))
    (fun v hv => hS _ (hp v hv)) (fun v hv => hT _ (hp v hv)) (fun v hv => hβ _ (hp v hv))
    (fun v hv => hγ _ (hp v hv)) hA (summable_fRS_prod σ β γ (placesBelow N) hdβ hdγ)
  have h1' : HasProd (fun p : primesFrom N => rankinFactor S T p σ) L' :=
    ((primesFromEquiv N).hasProd_iff (f := fun p : primesFrom N => rankinFactor S T p σ)).mp h1
  have eS : (∑' l : Supp (Fin (r + 1) → ℤ) (placesBelow N),
      boxT φ φ' Φ Φf σ (posQEquiv.symm l)) = ∑' a : SPos (r + 1) N, boxT φ φ' Φ Φf σ a.1 := by
    rw [tsum_spos N (fun t => boxT φ φ' Φ Φf σ t)]
    exact (Equiv.subtypeEquivRight (p := fun l : Place →₀ (Fin (r + 1) → ℤ) =>
      l.support ⊆ placesBelow N) (q := fun l => ∀ v ∈ l.support, pr v < N) fun l =>
      ⟨fun h v hv => mem_placesBelow.mp (h hv), fun h v hv => mem_placesBelow.mpr (h v hv)⟩).tsum_eq
      (fun l => boxT φ φ' Φ Φf σ (posQEquiv.symm l.1))
  rw [h1'.tprod_eq]
  refine ⟨h1', ?_⟩
  rw [h2, eS, mul_comm]

theorem enorm_fRS_partZ (s : ℝ) (β : ℕ → Fin n → ℂ) (v : Place) (μ : PartIdx n) :
    ‖fRS s β β v (partZ μ)‖ₑ =
      ENNReal.ofReal (‖aeval (β (pr v)) (schur μ.2.1)‖ ^ 2 * ((pr v : ℝ) ^ (-s)) ^ μ.1) := by
  obtain ⟨D, l, hl⟩ := μ
  have hla : Antitone l := (mem_filter.mp hl).2
  have hD : ∑ i, l i = D := (mem_piAntidiag.mp (mem_filter.mp hl).1).1
  have hp := (Fact.out : (pr v).Prime).pos
  have hq : (0 : ℝ) < √(pr v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  show ‖fRS s β β v (natZ l)‖ₑ = _
  rw [enorm_fRS_diag, cR_natZ _ hp s l, goodW_natZ _ _ hla, hD, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have e : √(pr v : ℝ) ^ (2 * cw l) * (√(pr v : ℝ) ^ (-cw l)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hq.ne']
    ring_nf
    exact zpow_zero _
  linear_combination (((pr v : ℝ) ^ (-s)) ^ D * ‖aeval (β (pr v)) (schur l)‖ ^ 2) * e

theorem summable_schur_of_fin (s : ℝ) (β : ℕ → Fin n → ℂ) (v : Place)
    (h : ∑' μ, ‖fRS s β β v μ‖ₑ ≠ ⊤) :
    Summable fun μ : PartIdx n =>
      ‖aeval (β (pr v)) (schur μ.2.1)‖ ^ 2 * ((pr v : ℝ) ^ (-s)) ^ μ.1 := by
  rw [← partZ_injective.tsum_eq (Function.support_subset_iff'.mpr (zero_off_range
    (fun t ht => by rw [fRS, goodW_of_not_antitone _ _ ht]; simp)
    (fun t _ hn => by rw [fRS, cR_of_neg _ _ hn]; simp)))] at h
  simp_rw [enorm_fRS_partZ] at h
  refine (ENNReal.summable_toReal h).congr fun μ => ?_
  exact ENNReal.toReal_ofReal (by positivity)

theorem hβ_of_diag (N : ℕ) (β : ℕ → Fin n → ℂ)
    (hd : ∀ s : ℝ, 1 < s → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS s β β v μ‖ₑ ≠ ⊤) :
    ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 ≤ p := by
  classical
  intro p hp i
  obtain ⟨v, rfl⟩ : ∃ v : Place, pr v = p := ⟨_, pr_symm p hp.1⟩
  have hvN : v ∉ placesBelow N := fun h => absurd hp.2 (not_le.mpr (mem_placesBelow.mp h))
  refine sq_norm_le_of_schur (β (pr v)) hp.1.one_lt (fun s hs => ?_) i
  refine summable_schur_of_fin s β v ?_
  have hX := hasProd_finsupp_ennreal (M := Fin n → ℤ)
    (fun (w : {v // v ∉ placesBelow N}) (μ : Fin n → ℤ) => ‖fRS s β β w.1 μ‖ₑ)
    (fun w => by rw [fRS_zero, enorm_one])
  have h := hd s hs
  rw [hX.tprod_eq] at h
  exact ne_top_of_le_ne_top h (le_of_hasProd_ennreal hX
    (fun w => one_le_tsum_enorm_fRS s β β w.1) ⟨v, hvN⟩)

theorem hβ_strict {N : ℕ} {β : ℕ → Fin n → ℂ} (h : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 ≤ p)
    {σ : ℝ} (hσ : 1 < σ) : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1 := by
  intro p hp i
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  calc ‖β p i‖ ^ 2 * (p : ℝ) ^ (-σ) ≤ (p : ℝ) * (p : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (h p hp i) (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ (1 + -σ) := by rw [Real.rpow_add hp0, Real.rpow_one]
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

end Selberg.Automorphic.RS
