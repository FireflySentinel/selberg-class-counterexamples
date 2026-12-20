module

public import SelbergOrthogonality.Automorphic.RS.Fourier
public import SelbergOrthogonality.Automorphic.RS.ExpCoset
public import SelbergOrthogonality.Automorphic.RS.ExpZero

@[expose] public section

noncomputable section

open Complex Matrix MeasureTheory Selberg.Automorphic.Cusp QuotientGroup
open Selberg.Automorphic.Measure
open scoped ENNReal NNReal
open Selberg.Automorphic.Eisenstein (dotR)

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem single_vecMul_leviGL (i : Fin n) {h : GL (Fin n) ℚ} (hh : h ∈ Hj ((i : ℕ) + 1)) :
    Pi.single i 1 ᵥ* ((leviGL h hh : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = rowJ i h := by
  funext c
  have e : (Pi.single i (1 : ℚ) ᵥ* ((leviGL h hh : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)) c =
      leviM ((i : ℕ) + 1) (h : Matrix (Fin n) (Fin n) ℚ) i c := by
    simp [vecMul, dotProduct, Pi.single_apply]
    rfl
  rw [e]
  simp only [leviM, of_apply, rowJ, maskLe]
  by_cases hc : c ≤ i
  · rw [ite_eq_left ⟨by omega, by have := Fin.le_def.mp hc; omega⟩, ite_eq_left hc]
  · have hc' : ¬ (c : ℕ) < (i : ℕ) + 1 := by
      have := Fin.not_le.mp hc
      rw [Fin.lt_def] at this
      omega
    rw [ite_eq_right (fun h' => hc' h'.2), ite_eq_right hc, ite_eq_right]
    intro h'
    exact hc (h' ▸ le_rfl)

theorem sA_succ_mem {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d : ℕ} (i : Fin n)
    (hi : (i : ℕ) + d + 2 = n) {h : GL (Fin n) ℚ} (hh : h ∈ Hj ((i : ℕ) + 1)) (g : AdelicGL n) :
    sA φ (d + 1) (h • g) = fc φ d (rowJ i h) g := by
  set a := leviGL h hh with ha
  have e : h • g = (h * a⁻¹) • (a • g) := by rw [← mul_smul, inv_mul_cancel_right]
  have hj : n - 1 - d = (i : ℕ) + 1 := by omega
  have hl : Levi (n - 1 - d) ((a : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) := by
    rw [hj]
    exact levi_leviGL h hh
  have hli : Levi (n - 1 - d) (((a⁻¹ : GL (Fin n) ℚ)) : Matrix (Fin n) (Fin n) ℚ) := by
    rw [hj]
    exact levi_inv h hh
  rw [e, sA_closure hφ (by omega) (mem_closure_of_UT0 _ (UT_decomp h hh)), ← fc_single i hi,
    fc_levi hφ (by omega) a hl hli, ha, single_vecMul_leviGL i hh]

def rowCos (i : Fin n) (c : Quotient (rightRel ((Hj (n := n) (i : ℕ)).subgroupOf (Hj ((i : ℕ) + 1))))) :
    Freq i :=
  ⟨rowJ i ((c.out : Hj ((i : ℕ) + 1)) : GL (Fin n) ℚ), rowJ_masked i _, rowJ_ne_zero i (c.out).2⟩

theorem rowCos_bijective (i : Fin n) : Function.Bijective (rowCos (n := n) i) := by
  constructor
  · intro c c' h
    have h1 := congrArg Subtype.val h
    have h2 := (rowJ_eq_iff i (c.out).2 (c'.out).2).mp h1
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    refine Quotient.sound (rightRel_apply.mpr ?_)
    rw [Subgroup.mem_subgroupOf]
    simpa using h2
  · rintro ⟨ξ, hm, hξ⟩
    obtain ⟨γ, hγ, hr⟩ := exists_rowJ i hm hξ
    refine ⟨Quotient.mk _ ⟨γ, hγ⟩, Subtype.ext ?_⟩
    have h1 := out_rel_mk (S := (Hj (n := n) (i : ℕ)).subgroupOf (Hj ((i : ℕ) + 1)))
      (⟨γ, hγ⟩ : Hj (n := n) ((i : ℕ) + 1))
    rw [Subgroup.mem_subgroupOf] at h1
    show rowJ i (((Quotient.mk _ (⟨γ, hγ⟩ : Hj (n := n) ((i : ℕ) + 1))).out :
      Hj (n := n) ((i : ℕ) + 1)) : GL (Fin n) ℚ) = ξ
    set o := (Quotient.mk (rightRel ((Hj (n := n) (i : ℕ)).subgroupOf (Hj ((i : ℕ) + 1))))
      (⟨γ, hγ⟩ : Hj (n := n) ((i : ℕ) + 1))).out with ho
    have e : (o : GL (Fin n) ℚ) =
        (((⟨γ, hγ⟩ : Hj (n := n) ((i : ℕ) + 1)) * o⁻¹ : Hj (n := n) ((i : ℕ) + 1)) :
          GL (Fin n) ℚ)⁻¹ * γ := by
      simp
    rw [e, rowJ_mul_mem i (inv_mem h1) hγ, hr]

theorem sA_last {φ : AdelicGL n → ℂ} (hn : 0 < n) (x : AdelicGL n) :
    sA φ n x = sA φ (n - 1) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show mstage _ (m + 1) x.1 = mstage _ (m + 1 - 1) x.1
  rw [Nat.add_sub_cancel]
  show (mean fun z => mstage _ m (colGL (m + 1 - 1 - m) z * x.1) * chi (m + 1 - 1 - m) z) = _
  have e0 : m + 1 - 1 - m = 0 := by omega
  have hcol : ∀ z : Fin (m + 1) → ℝ, colGL 0 z = 1 := by
    intro z
    rw [← colGL_mask 0 z]
    have : mask 0 z = 0 := by
      funext r
      simp [mask]
    rw [this, colGL_zero]
  have hchi : ∀ z : Fin (m + 1) → ℝ, chi 0 z = 1 := by
    intro z
    simp [chi, lin]
  simp only [e0, hcol, hchi, one_mul, mul_one]
  rw [mean_eq continuous_const one_pos (fun _ _ => rfl)]
  rw [torusAvg, integral_const]
  have hv : (volume : Measure (UnitAddTorus (Fin (m + 1)))).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]
  rw [hv, one_smul]

open Classical in
def lev (φ : AdelicGL n → ℂ) (g : AdelicGL n) (i : ℕ) (γ : GL (Fin n) ℚ) : ℂ :=
  if γ ∈ Hj (n := n) (n - 1) then sA φ (n - 1 - i) (γ • g) else 0

theorem lev_inv {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hn : 0 < n) (g : AdelicGL n) {i : ℕ}
    (hi : i ≤ n - 1) : ∀ h ∈ Hj (n := n) i, ∀ γ, lev φ g i (h * γ) = lev φ g i γ := by
  intro h hh γ
  have hhP : h ∈ Hj (n := n) (n - 1) := Hj_mono hi hh
  unfold lev
  by_cases hγ : γ ∈ Hj (n := n) (n - 1)
  · rw [ite_eq_left (mul_mem hhP hγ), ite_eq_left hγ, mul_smul, sA_Hj hφ (by omega) hh]
  · have : h * γ ∉ Hj (n := n) (n - 1) := fun h' => hγ (by
      have := mul_mem (inv_mem hhP) h'
      rwa [inv_mul_cancel_left] at this)
    rw [ite_eq_right this, ite_eq_right hγ]

theorem lev_top {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (g : AdelicGL n) :
    HasSum (fun c : Quotient (rightRel (Hj (n := n) (n - 1))) => lev φ g (n - 1) c.out) (φ g) := by
  classical
  have hc : ∀ c : Quotient (rightRel (Hj (n := n) (n - 1))),
      lev φ g (n - 1) c.out = if c = Quotient.mk _ 1 then φ g else 0 := by
    intro c
    unfold lev
    by_cases hc : c.out ∈ Hj (n := n) (n - 1)
    · have hc1 : c = Quotient.mk _ 1 := by
        rw [← Quotient.out_eq c]
        refine Quotient.sound (rightRel_apply.mpr ?_)
        simpa using inv_mem hc
      rw [ite_eq_left hc, ite_eq_left hc1, Nat.sub_self]
      show φ (rationalPoint c.out * g) = φ g
      exact hφ.rat _ _
    · have hc1 : c ≠ Quotient.mk _ 1 := by
        intro h1
        apply hc
        have h2 := out_rel_mk (S := Hj (n := n) (n - 1)) (1 : GL (Fin n) ℚ)
        rw [← h1] at h2
        simpa using inv_mem h2
      rw [ite_eq_right hc, ite_eq_right hc1]
  simp_rw [hc]
  exact hasSum_ite_eq _ _

theorem lev_fib {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) (g : AdelicGL n) {i : ℕ} (hi : i + 2 ≤ n)
    (γ : GL (Fin n) ℚ) :
    HasSum (fun c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))) =>
      lev φ g i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ)) (lev φ g (i + 1) γ) ∧
    Summable (fun c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))) =>
      ‖lev φ g i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ)‖) := by
  by_cases hγ : γ ∈ Hj (n := n) (n - 1)
  · set i' : Fin n := ⟨i, by omega⟩ with hi'
    have hi2 : (i' : ℕ) + (n - 2 - i) + 2 = n := by
      simp only [hi']
      omega
    have hterm : ∀ c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))),
        lev φ g i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ) =
          fc φ (n - 2 - i) (rowCos i' c) (γ • g) := by
      intro c
      have hP : ((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) ∈ Hj (n := n) (n - 1) :=
        Hj_mono (by omega) (c.out).2
      unfold lev
      rw [ite_eq_left (mul_mem hP hγ), mul_smul]
      have e : n - 1 - i = n - 2 - i + 1 := by omega
      rw [e]
      exact sA_succ_mem hφ i' hi2 (c.out).2 (γ • g)
    have hrhs : lev φ g (i + 1) γ = sA φ (n - 2 - i) (γ • g) := by
      unfold lev
      rw [ite_eq_left hγ]
      congr 1
      omega
    obtain ⟨H1, H2⟩ := hasSum_fc hφ hsm i' hi2 (γ • g) (hz _ _ (by omega))
    set E := Equiv.ofBijective _ (rowCos_bijective (n := n) i') with hE
    refine ⟨?_, ?_⟩
    · rw [hrhs]
      have := (E.hasSum_iff).mpr H1
      refine this.congr_fun fun c => ?_
      rw [hterm]
      rfl
    · have := (E.summable_iff).mpr H2
      refine this.congr fun c => ?_
      rw [hterm]
      rfl
  · have h0 : ∀ c : Quotient (rightRel ((Hj (n := n) i).subgroupOf (Hj (i + 1)))),
        lev φ g i (((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) * γ) = 0 := by
      intro c
      have hP : ((c.out : Hj (n := n) (i + 1)) : GL (Fin n) ℚ) ∈ Hj (n := n) (n - 1) :=
        Hj_mono (by omega) (c.out).2
      unfold lev
      rw [ite_eq_right]
      intro h'
      apply hγ
      have := mul_mem (inv_mem hP) h'
      rwa [inv_mul_cancel_left] at this
    have hr : lev φ g (i + 1) γ = 0 := by
      unfold lev
      rw [ite_eq_right hγ]
    simp_rw [h0, hr, norm_zero]
    exact ⟨hasSum_zero, summable_zero⟩

theorem lev_summable {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) (hn : 0 < n) (g : AdelicGL n)
    (hs : Summable fun c : Quotient (rightRel (Hj (n := n) 0)) => ‖lev φ g 0 c.out‖) :
    ∀ i, i ≤ n - 1 → Summable fun c : Quotient (rightRel (Hj (n := n) i)) => ‖lev φ g i c.out‖
  | 0, _ => hs
  | i + 1, hi => by
    have ih := lev_summable hφ hsm hz hn g hs i (by omega)
    refine summable_tower_base (Hj_mono (Nat.le_succ i)) (lev_inv hφ hn g (by omega))
      (fun γ => (lev_fib hφ hsm hz g (by omega) γ).2) (fun γ => ?_) ih
    obtain ⟨H1, H2⟩ := lev_fib hφ hsm hz g (i := i) (by omega) γ
    rw [← H1.tsum_eq]
    exact norm_tsum_le_tsum_norm H2

theorem lev_hasSum {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) (hn : 0 < n) (g : AdelicGL n)
    (hs : Summable fun c : Quotient (rightRel (Hj (n := n) 0)) => ‖lev φ g 0 c.out‖) :
    ∀ k i, i + k = n - 1 →
      HasSum (fun c : Quotient (rightRel (Hj (n := n) i)) => lev φ g i c.out) (φ g)
  | 0, i, hk => by
    obtain rfl : i = n - 1 := by omega
    exact lev_top hφ g
  | k + 1, i, hk => by
    have ih := lev_hasSum hφ hsm hz hn g hs k (i + 1) (by omega)
    exact hasSum_tower (Hj_mono (Nat.le_succ i)) (lev_inv hφ hn g (by omega)) ih
      (fun γ => (lev_fib hφ hsm hz g (by omega) γ).1)
      (lev_summable hφ hsm hz hn g hs i (by omega))

theorem whit_expansion' {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ)
    (hz : ∀ d g, d + 1 < n → fc φ d 0 g = 0) (hn : 0 < n) (g : AdelicGL n)
    (hs : Summable fun c : {c : Cos (Hj (n := n) 0) // rep c ∈ Hj (n := n) (n - 1)} =>
      ‖whit φ (rep c.1 • g)‖) :
    HasSum (fun c : {c : Cos (Hj (n := n) 0) // rep c ∈ Hj (n := n) (n - 1)} =>
      whit φ (rep c.1 • g)) (φ g) := by
  classical
  have hw : ∀ c : Cos (Hj (n := n) 0), lev φ g 0 c.out =
      if rep c ∈ Hj (n := n) (n - 1) then whit φ (rep c • g) else 0 := by
    intro c
    unfold lev
    show (if rep c ∈ Hj (n := n) (n - 1) then sA φ (n - 1 - 0) (rep c • g) else 0) = _
    split_ifs
    · rw [whit_eq_sA hφ, sA_last hn, Nat.sub_zero]
    · rfl
  set s : Set (Cos (Hj (n := n) 0)) := {c | rep c ∈ Hj (n := n) (n - 1)} with hsdef
  have hsupp : Function.support (fun c : Cos (Hj (n := n) 0) => lev φ g 0 c.out) ⊆ s := by
    intro c hc
    by_contra h'
    apply hc
    show lev φ g 0 c.out = 0
    rw [hw, ite_eq_right (show ¬ rep c ∈ Hj (n := n) (n - 1) from h')]
  have hs0 : Summable fun c : Cos (Hj (n := n) 0) => ‖lev φ g 0 c.out‖ := by
    refine ((Subtype.val_injective (p := fun c : Cos (Hj (n := n) 0) =>
      rep c ∈ Hj (n := n) (n - 1))).summable_iff (f := fun c : Cos (Hj (n := n) 0) =>
      ‖lev φ g 0 c.out‖) (fun c hc => ?_)).mp ?_
    · have : c ∉ s := fun h' => hc ⟨⟨c, h'⟩, rfl⟩
      rw [norm_eq_zero]
      by_contra h''
      exact this (hsupp h'')
    · refine hs.congr fun c => ?_
      simp only [Function.comp_apply]
      rw [hw, ite_eq_left c.2]
  have H := lev_hasSum hφ hsm hz hn g hs0 (n - 1) 0 (by omega)
  have H2 := (hasSum_subtype_iff_of_support_subset hsupp).mpr H
  refine H2.congr_fun fun c => ?_
  simp only [Function.comp_apply]
  rw [hw, ite_eq_left (show rep c.1 ∈ Hj (n := n) (n - 1) from c.2)]

theorem fc_zero {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hcusp : IsCuspForm φ) {d : ℕ}
    (hd : d + 1 < n) (g : AdelicGL n) : fc φ d 0 g = 0 := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  obtain ⟨hKc, hKp⟩ := kern_stage hM hP (hφ.cont g.2) (d := d) (by omega) g.1
  have he : ∀ z : Fin n → ℝ, eR (ratV (0 : Fin n → ℚ)) z = 1 := by
    intro z
    simp [eR, ratV, dotR]
  show (mean fun z => mstage (fun y => φ (y, g.2)) d (colGL (n - 1 - d) z * g.1) *
    eR (ratV 0) z) = 0
  simp only [he, mul_one]
  rw [mean_eq hKc hM hKp, mstage_eq hM hP (hφ.cont g.2) d (by omega)]
  exact torusAvg_stage_col_eq_zero hφ hcusp hd g.2 hM hP g.1

theorem whit_expansion {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hcusp : IsCuspForm φ)
    (hsm : RealSmooth φ) (hn : 0 < n) (g : AdelicGL n)
    (hs : Summable fun c : {c : Cos (Hj (n := n) 0) // rep c ∈ Hj (n := n) (n - 1)} =>
      ‖whit φ (rep c.1 • g)‖) :
    HasSum (fun c : {c : Cos (Hj (n := n) 0) // rep c ∈ Hj (n := n) (n - 1)} =>
      whit φ (rep c.1 • g)) (φ g) :=
  whit_expansion' hφ hsm (fun _ g hd => fc_zero hφ hcusp hd g) hn g hs

end Selberg.Automorphic.RS
