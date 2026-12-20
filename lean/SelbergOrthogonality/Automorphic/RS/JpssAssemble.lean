module

public import SelbergOrthogonality.Automorphic.RS.RSInput
public import SelbergOrthogonality.Automorphic.RS.AbsConv
public import SelbergOrthogonality.Automorphic.JPSS.KirillovBad
public import SelbergOrthogonality.Automorphic.JPSS.Conv
public import SelbergOrthogonality.Automorphic.NonVanish.Hurwitz

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.Measure Selberg.Automorphic.Cusp Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce Selberg.Automorphic.JPSS

section JCls

variable {m r : ℕ} {v : Place} {J : ℕ} {φ' : AdelicGL m → ℂ}

theorem PLoc.zero : PLoc v J r (0 : AdelicGL (m + (r + 1)) → ℂ) φ' := by
  intro g g' _ _ h
  simp [whit_zero]

structure JCls (S : Finset Place) (J : Place → ℕ) (r : ℕ) (φ' : AdelicGL m → ℂ)
    (Φ : AdelicGL (m + (r + 1)) → ℂ) : Prop where
  whitOK : WhitOK Φ
  ploc : ∀ v ∈ S, PLoc v (J v) r Φ φ'
  kinv : ∀ v ∉ S, KInv v Φ

variable {S : Finset Place} {L : Place → ℕ}

theorem JCls.zero : JCls S L r φ' (0 : AdelicGL (m + (r + 1)) → ℂ) where
  whitOK := WhitOK.zero
  ploc _ _ := PLoc.zero
  kinv _ _ _ _ := rfl

end JCls

section Collapse

variable {m r : ℕ}

def jcst (N : ℕ) (J : Place → ℕ) : ℝ :=
  (haarF m).real ((Kf m : Set (GL (Fin m) FiniteAdeles)) ∩ badSet (smallS N) J)

theorem jcst_pos (N : ℕ) (J : Place → ℕ) : 0 < jcst (m := m) N J := by
  have hBo : IsOpen ((Kf m : Set (GL (Fin m) FiniteAdeles)) ∩ badSet (smallS N) J) :=
    isOpen_Kf.inter (isOpen_badSet _ J)
  have hB1 : (1 : GL (Fin m) FiniteAdeles) ∈
      (Kf m : Set (GL (Fin m) FiniteAdeles)) ∩ badSet (smallS N) J :=
    ⟨(Kf m).one_mem, one_mem_badSet _ J⟩
  have hpos := hBo.measure_pos (haarF m) ⟨1, hB1⟩
  have hfin := (measure_mono (μ := haarF m) (Set.inter_subset_left :
    (Kf m : Set (GL (Fin m) FiniteAdeles)) ∩ badSet (smallS N) J ⊆ _)).trans_lt
      (Cusp.isCompact_Kf (n := m)).measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

theorem jcls_tsum {N : ℕ} {J : Place → ℕ} {φ' : AdelicGL m → ℂ}
    {Φ : AdelicGL (m + (r + 1)) → ℂ} (hΦ : JCls (smallS N) J r φ' Φ) (hφ' : WhitOK φ')
    (hKφ' : ∀ v ∉ smallS N, KInv v φ') (s : ℂ) :
    ∑' a : SPos m N, jT m (r + 1) (whit Φ) (whit φ') s a.1 =
      ((iwC (haarB m) : ℝ) : ℂ) * (jcst (m := m) N J : ℂ) *
        Arch.iwInt m (fun y => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1)))
          (s - ((r + 1 : ℕ) : ℂ) / 2) := by
  have hSN : ∀ v, pr v < N → v ∈ smallS N := fun v hv => mem_smallS.mpr hv
  let a₁ : SPos m N := ⟨⟨fun _ => 1, fun _ => one_pos⟩, fun i p hp _ => by simp⟩
  rw [tsum_eq_single a₁ fun a ha => ?_]
  · rw [jT_bad hΦ.whitOK hφ' _ hSN J hΦ.ploc hΦ.kinv hKφ' a₁ s,
      ite_eq_left_of_eq_true _ _ (eq_true fun i => rfl)]
    rfl
  · rw [jT_bad hΦ.whitOK hφ' _ hSN J hΦ.ploc hΦ.kinv hKφ' a s]
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h1 => ha ?_)
    exact Subtype.ext (Subtype.ext (funext h1))

end Collapse

section Dir

variable {m : ℕ}

theorem norm_dterm_eq (a : ℂ) (n : ℕ) {s : ℂ} (hs : s.re ≠ 0) :
    ‖a * (n : ℂ) ^ (-s)‖ = ‖a‖ * (n : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using hs), Complex.neg_re]

theorem rpow_neg_le_of_le {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (n : ℝ) ^ (-b) ≤ (n : ℝ) ^ (-a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem dir_summable {a : (Fin m → ℕ) → ℂ}
    (ha : ∀ σ : ℝ, 1 < σ →
      Summable fun u : Fin m → ℕ => ‖a u * (((∏ i, u i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun u : Fin m → ℕ => ‖a u * (((∏ i, u i : ℕ) : ℂ) ^ (-s))‖ := by
  refine (ha s.re hs).congr fun u => ?_
  rw [norm_dterm_eq _ _ (by rw [Complex.ofReal_re]; linarith), norm_dterm_eq _ _ (by linarith),
    Complex.ofReal_re]

theorem dir_diffOn {a : (Fin m → ℕ) → ℂ}
    (ha : ∀ σ : ℝ, 1 < σ →
      Summable fun u : Fin m → ℕ => ‖a u * (((∏ i, u i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' u : Fin m → ℕ, a u * (((∏ i, u i : ℕ) : ℂ) ^ (-s)))
      {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 1 < s₀.re := hs₀
  have h1 : 1 < (1 + s₀.re) / 2 := by linarith
  have hU : IsOpen {s : ℂ | (1 + s₀.re) / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun s : ℂ => ∑' u : Fin m → ℕ, a u * (((∏ i, u i : ℕ) : ℂ) ^ (-s)))
      {s : ℂ | (1 + s₀.re) / 2 < s.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (ha _ h1) (fun u => ?_) hU (fun u w hw => ?_)
    · by_cases hn : (∏ i, u i : ℕ) = 0
      · have e : EqOn (fun w : ℂ => a u * (((∏ i, u i : ℕ) : ℂ) ^ (-w))) (fun _ => 0)
            {s | (1 + s₀.re) / 2 < s.re} := fun w hw => by
          have hw' : (1 + s₀.re) / 2 < w.re := hw
          have hw0 : -w ≠ 0 := fun h => by
            have := congrArg Complex.re h
            simp only [Complex.neg_re, Complex.zero_re] at this
            linarith
          simp only [hn, Nat.cast_zero, Complex.zero_cpow hw0, mul_zero]
        exact (differentiableOn_const 0).congr e
      · have hn' : ((∏ i, u i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact fun w _ => ((differentiableAt_const _).mul
          ((differentiableAt_id.neg).const_cpow (Or.inl hn'))).differentiableWithinAt
    · have hw' : (1 + s₀.re) / 2 < w.re := hw
      rw [norm_dterm_eq _ _ (by linarith), norm_dterm_eq _ _ (by rw [Complex.ofReal_re]; linarith),
        Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (rpow_neg_le_of_le (by linarith) hw'.le) (norm_nonneg _)
  exact (hd.differentiableAt (hU.mem_nhds (show (1 + s₀.re) / 2 < s₀.re by linarith))).differentiableWithinAt

theorem eqOn_re_gt_one {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s : ℂ | 1 < s.re})
    (hg : DifferentiableOn ℂ g {s : ℂ | 1 < s.re}) {σ₀ : ℝ} (hfg : ∀ s : ℂ, σ₀ ≤ s.re → f s = g s) :
    EqOn f g {s : ℂ | 1 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen {s : ℂ | max σ₀ 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : (((max σ₀ 1 + 1 : ℝ)) : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    show 1 < (((max σ₀ 1 + 1 : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [le_max_right σ₀ 1]
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt (r := 1)).isPreconnected hz ?_
  have hz' : (((max σ₀ 1 + 1 : ℝ)) : ℂ) ∈ {s : ℂ | max σ₀ 1 < s.re} := by
    show max σ₀ 1 < (((max σ₀ 1 + 1 : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  filter_upwards [hV.mem_nhds hz'] with s hs
  exact hfg s (le_trans (le_max_left _ _) (le_of_lt hs))

theorem sq_mul_cpow_lt {p : ℕ} (hp : p.Prime) {b : ℂ} (hb : ‖b‖ ^ 2 ≤ p) {s : ℂ}
    (hs : 1 < s.re) : ‖b‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (p : ℝ) * (p : ℝ) ^ (-s.re) < 1 := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hp1 (show 1 + -s.re < 0 by linarith)
    rwa [Real.rpow_add (by linarith), Real.rpow_one] at this
  calc ‖b‖ ^ 2 * (p : ℝ) ^ (-s.re) ≤ p * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by linarith) _)
    _ < 1 := h1

end Dir

section Hunf

variable {m r : ℕ}

theorem jpss_identity {N : ℕ} {J : Place → ℕ} {S T : ParameterSystem}
    {β : ℕ → Fin (m + (r + 1)) → ℂ} {γ : ℕ → Fin m → ℂ} {φ' : AdelicGL m → ℂ}
    {Φ : AdelicGL (m + (r + 1)) → ℂ} (hΦ : JCls (smallS N) J r φ' Φ) (hφ' : WhitOK φ')
    (hE : ∀ v : Place, N ≤ pr v → ExactAt Φ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (hSN : ∀ p ∈ primesFrom N, S p = Finset.univ.val.map (β p))
    (hTN : ∀ p ∈ primesFrom N, T p = Finset.univ.val.map (γ p))
    (hβb : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 ≤ p)
    (hγb : ∀ p ∈ primesFrom N, ∀ j, ‖γ p j‖ ^ 2 ≤ p)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun u : Fin m → ℕ =>
      ‖eulerCoef (jcoef (r + 1) N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖)
    (hI : Differentiable ℂ (jpssInt m (r + 1) Φ φ'))
    (hunf : ∃ σ0 : ℝ, ∀ s : ℂ, σ0 ≤ s.re →
      IntegrableOn (jF m (r + 1) (whit Φ) (whit φ') s) (fundH (unipSub ℚ m)) (haarA m) ∧
        jpssInt m (r + 1) Φ φ' s =
          ∫ h in fundH (unipSub ℚ m), jF m (r + 1) (whit Φ) (whit φ') s h ∂haarA m)
    (hA : DifferentiableOn ℂ (fun s : ℂ => Arch.iwInt m
      (fun y => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1)))
        (s - ((r + 1 : ℕ) : ℂ) / 2)) {s : ℂ | 1 < s.re}) :
    ∀ σ : ℝ, 1 < σ → ∃ L', HasProd (fun p : primesFrom N => rankinFactor S T p σ) L' ∧
      jpssInt m (r + 1) Φ φ' σ = ((iwC (haarB m) : ℝ) : ℂ) * (jcst (m := m) N J : ℂ) *
        Arch.iwInt m (fun y => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1)))
          ((σ : ℂ) - ((r + 1 : ℕ) : ℂ) / 2) * L' := by
  set A : ℂ → ℂ := fun s => Arch.iwInt m
    (fun y => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1)))
      (s - ((r + 1 : ℕ) : ℂ) / 2) with hAdef
  set D : ℂ → ℂ := fun s =>
    ∑' u : Fin m → ℕ, eulerCoef (jcoef (r + 1) N β γ) u * (((∏ i, u i : ℕ) : ℂ) ^ (-s)) with hDdef
  set K : ℂ := ((iwC (haarB m) : ℝ) : ℂ) * (jcst (m := m) N J : ℂ) with hKdef
  have hKφ' : ∀ v ∉ smallS N, KInv v φ' := fun v hv =>
    ((hE' v (le_of_not_gt fun h => hv (mem_smallS.mpr h))) v (asIdeal_eq_span_pr v)).1
  have hβ : ∀ {s : ℂ}, 1 < s.re → ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1 :=
    fun hs p hp i => sq_mul_cpow_lt hp.1 (hβb p hp i) hs
  have hγ : ∀ {s : ℂ}, 1 < s.re → ∀ p ∈ primesFrom N, ∀ j, ‖γ p j‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ < 1 :=
    fun hs p hp j => sq_mul_cpow_lt hp.1 (hγb p hp j) hs
  have hne : ∀ {s : ℂ}, 1 < s.re → s ≠ 0 := fun hs h => by
    rw [h, Complex.zero_re] at hs
    linarith
  have hprod : ∀ {s : ℂ}, 1 < s.re →
      HasProd (fun p : primesFrom N => rankinFactor S T p s) (D s) := fun hs =>
    hasProd_rankin_tuple S T (r + 1) N β γ hSN hTN (hne hs) (hβ hs) (hγ hs) (dir_summable hsum hs)
  obtain ⟨σ0, hσ0⟩ := hunf
  have hbig : ∀ s : ℂ, max σ0 2 ≤ s.re → jpssInt m (r + 1) Φ φ' s = K * A s * D s := by
    intro s hs
    have hs1 : 1 < s.re := by linarith [le_max_right σ0 2]
    obtain ⟨hint, heq⟩ := hσ0 s (le_trans (le_max_left _ _) hs)
    obtain ⟨L', hL', hEu⟩ := jpss_euler (Nat.succ_pos r) hΦ.whitOK hφ' S T N β γ hE hE' hSN hTN
      (hne hs1) (hβ hs1) (hγ hs1) (dir_summable hsum hs1) (whit_iota_unipSub hΦ.whitOK hφ')
      (whit_iota_unipU hΦ.whitOK hφ') hint
    rw [heq, hEu, jcls_tsum hΦ hφ' hKφ' s, hL'.unique (hprod hs1)]
  have hfg := eqOn_re_gt_one (f := jpssInt m (r + 1) Φ φ') (g := fun s => K * A s * D s)
    hI.differentiableOn ((hA.const_mul K).mul (dir_diffOn hsum)) hbig
  intro σ hσ
  have hσ' : 1 < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  exact ⟨D σ, hprod hσ', hfg hσ'⟩

end Hunf

section JPkg

variable {m r : ℕ}

theorem iota_one (m k : ℕ) (y : GL (Fin m) ℝ) :
    JPSS.iota m k (y, 1) = (Arch.blkGL m k y, 1) :=
  Prod.ext (Units.ext rfl) (by simp [JPSS.iota])

theorem iwInt_iota_eq {k : ℕ} {Φ G : AdelicGL (m + k) → ℂ} {φ' : AdelicGL m → ℂ} {M : ℂ}
    (hM : ∀ y, whit Φ (y, 1) = M * whit G (y, 1)) (s : ℂ) :
    Arch.iwInt m (fun y => whit Φ (JPSS.iota m k (y, 1)) * conj (whit φ' (y, 1)))
        (s - (k : ℂ) / 2) =
      M * Arch.jpssArch m k s (fun g => whit G (g, 1)) (fun g => conj (whit φ' (g, 1))) := by
  rw [Arch.jpssArch_eq_iwInt]
  unfold Arch.iwInt
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [iota_one, hM]
  ring

def DiagSum : Prop :=
  ∀ (n N : ℕ) (β : ℕ → Fin n → ℂ),
    (∀ s : ℝ, 1 < s → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS s β β v μ‖ₑ ≠ ⊤) →
    ∀ σ : ℝ, 1 < σ → Summable fun t : Fin n → ℕ =>
      ‖eulerCoef (jcoef 0 N β β) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖

theorem re_eulerCoef_diag {n N : ℕ} (δ : ℕ → Fin n → ℂ) (t : Fin n → ℕ) :
    (eulerCoef (jcoef 0 N δ δ) t).re = ‖eulerCoef (jcoef 0 N δ δ) t‖ := by
  rw [eulerCoef_diag, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun p _ => sq_nonneg _)]

theorem hsum_tuple {k N : ℕ} {β : ℕ → Fin (m + k) → ℂ} {γ : ℕ → Fin m → ℂ} {σ : ℝ}
    (hβ : Summable fun t : Fin (m + k) → ℕ =>
      ‖eulerCoef (jcoef 0 N β β) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖)
    (hγ : Summable fun t : Fin m → ℕ =>
      ‖eulerCoef (jcoef 0 N γ γ) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖) :
    Summable fun t : Fin m → ℕ =>
      ‖eulerCoef (jcoef k N β γ) t * (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
    (((hβ.comp_injective (pad1_injective k)).add hγ).div_const 2)
  have e : (((∏ i, pad1 k t i : ℕ) : ℂ)) = ((∏ i, t i : ℕ) : ℂ) := by rw [prod_pad1]
  have h := norm_eulerCoef_le k N β γ t
  rw [re_eulerCoef_diag, re_eulerCoef_diag] at h
  simp only [Function.comp_apply, norm_mul, e]
  have h0 := norm_nonneg (((∏ i, t i : ℕ) : ℂ) ^ (-(σ : ℂ)))
  nlinarith

theorem exists_surg {N : ℕ} {Φ₀ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hΦ₀ : WhitOK Φ₀) (hφ' : WhitOK φ') {β : ℕ → Fin (m + (r + 1)) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt Φ₀ (pr v) (β (pr v))) :
    ∃ Φ ∈ Fspan Φ₀, ∃ J : Place → ℕ, ∃ M : ℂ, M ≠ 0 ∧ JCls (smallS N) J r φ' Φ ∧
      (∀ v : Place, N ≤ pr v → ExactAt Φ (pr v) (β (pr v))) ∧
      ∀ y, whit Φ (y, 1) = M * whit Φ₀ (y, 1) := by
  classical
  have hnS : ∀ v ∉ smallS N, N ≤ pr v := fun v hv =>
    le_of_not_gt fun h => hv (mem_smallS.mpr h)
  have hK₀ : ∀ v ∉ smallS N, KInv v Φ₀ := fun v hv =>
    ((hE v (hnS v hv)) v (asIdeal_eq_span_pr v)).1
  by_cases hex : ∃ g : GL (Fin (m + (r + 1))) ℝ, whit Φ₀ (g, 1) ≠ 0
  · obtain ⟨g, hg⟩ := hex
    obtain ⟨Φ, hR, M, hM0, hM, hL⟩ := jpss_S (r := r) hΦ₀ hφ' (smallS N) (g₀ := (g, 1))
      (fun v _ => localComponent_one v) hg
    let J : Place → ℕ := fun v => if h : v ∈ smallS N then Classical.choose (hL v h) else 0
    refine ⟨Φ, hR.mem_Fspan, J, M, Nat.cast_ne_zero.mpr hM0,
      ⟨hR.whitOK hΦ₀, fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_,
      fun y => hM (y, 1) fun v _ => localComponent_one v⟩
    · have := (Classical.choose_spec (hL v hv)).2
      simp only [J, hv, ↓reduceDIte]
      exact this
    · exact Reach.kinv hR (Finset.mem_coe.not.mpr hv) (hK₀ v hv)
    · exact Reach.exactAt hR (hE v hv) fun w hw hwv => by
        have h1 : pr w = pr v := pr_eq hwv
        have h2 := mem_smallS.mp (Finset.mem_coe.mp hw)
        omega
  · push Not at hex
    refine ⟨0, Submodule.zero_mem _, fun _ => 0, 1, one_ne_zero, JCls.zero,
      fun v _ => ExactAt.zero, fun y => ?_⟩
    rw [hex y, mul_zero, whit_zero]

end JPkg

end Selberg.Automorphic.RS
