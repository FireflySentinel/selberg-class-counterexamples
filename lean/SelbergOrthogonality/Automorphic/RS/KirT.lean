module

public import SelbergOrthogonality.Automorphic.RS.KirHilb
public import SelbergOrthogonality.Automorphic.Arch.KirDense
public import SelbergOrthogonality.Automorphic.Arch.KirillovFourier
public import SelbergOrthogonality.Automorphic.RS.WhitArch
public import SelbergOrthogonality.Automorphic.RS.Polar
public import SelbergOrthogonality.Automorphic.Arch.WhitU
public import SelbergOrthogonality.Automorphic.Arch.KirRho

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Measure Selberg.Automorphic.Arch

section General

variable {n : ℕ} {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ} {τ : ℝ}

theorem KirHyp.whitOK (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    WhitOK ψ := by
  have h0 : WhitOK (0 : AdelicGL n → ℂ) := by
    have := (hK.rep.1 φ hK.mem).whitOK.smul 0
    rwa [zero_smul] at this
  refine Submodule.span_induction (p := fun ψ _ => WhitOK ψ) ?_ h0
    (fun _ _ _ _ ha hb => ha.add hb) (fun a _ _ h => h.smul a) hψ
  rintro _ ⟨g, χ, hχ, rfl⟩
  exact (hK.rep.1 χ (archSpan_le_ucSub hK.rep hK.mem hK.cent hχ).1).whitOK.rightReal g

theorem inner_kirE_self (hK : KirHyp V W φ τ) (ψ : TrSpan φ) :
    inner ℂ (kirE hK ψ) (kirE hK ψ) =
      ∫ x, (ψ : AdelicGL n → ℂ) x * starRingEnd ℂ ((ψ : AdelicGL n → ℂ) x) ∂rsMeasure n := by
  have e := inner_kirE_rtL hK 1 ψ
  rw [rtL_one] at e
  rw [e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rightReal_one]
  ring

end General

variable {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)} {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ}

def kirF (ψ : AdelicGL (r + 2) → ℂ) : GL (Fin (r + 1)) ℝ → ℂ :=
  fun h => whit ψ (Arch.blkGL (r + 1) 1 h, 1)

theorem whit_of_whitM {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Mackey.WhitM ε F) :
    Whit ε F := by
  intro u g hu
  rw [hF u g hu.1 hu.2, Mackey.psiS_castSucc, psiR]
  push_cast
  rfl

theorem whit_kirF {ψ : AdelicGL (r + 2) → ℂ} (hψ : WhitOK ψ) :
    Whit (-(2 * Real.pi * Complex.I)) (kirF ψ) := by
  have h2 := Mackey.whitM_blk (Mackey.whitM_of_whit (whit_Whit hψ 1)) 1
  simp only [mul_one] at h2
  exact whit_of_whitM h2

theorem continuous_kirF {ψ : AdelicGL (r + 2) → ℂ} (hψ : WhitOK ψ) : Continuous (kirF ψ) :=
  show Continuous fun h => whit ψ (Arch.blkGL (r + 1) 1 h, 1) from (continuous_whit' hψ).comp ((continuous_blkGL (r + 1) 1).prodMk continuous_const)

theorem kirF_rightReal {ψ : AdelicGL (r + 2) → ℂ} (hψ : WhitOK ψ) (g : GL (Fin (r + 1)) ℝ)
    (h : GL (Fin (r + 1)) ℝ) :
    kirF (rightReal (Arch.blkGL (r + 1) 1 g) ψ) h = kirF ψ (h * g) := by
  have e := congrFun (whit_rightReal hψ (Arch.blkGL (r + 1) 1 g) 1) (Arch.blkGL (r + 1) 1 h)
  simp only [rTr] at e
  rw [kirF, e, kirF, map_mul]

theorem kirF_uX {ψ : AdelicGL (r + 2) → ℂ} (hψ : WhitOK ψ) (X : Fin (r + 1) → ℝ)
    (h : GL (Fin (r + 1)) ℝ) :
    kirF (rightReal (uX X) ψ) h =
      Complex.exp (-(2 * Real.pi * Complex.I) *
        ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
        kirF ψ h := by
  have e := congrFun (whit_rightReal hψ (uX X) 1) (Arch.blkGL (r + 1) 1 h)
  simp only [rTr] at e
  rw [kirF, e, kirF]
  exact whit_emb_uX (whit_Whit hψ 1) h X

def kirT₀ (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) :
    TrSpan φ →ₗ[ℂ] Lp ℂ 2 (μK r) where
  toFun ψ := (hL ψ ψ.2).toLp _
  map_add' a b := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun p => ?_)
    show whit ((a + b : TrSpan φ) : AdelicGL (r + 2) → ℂ) _ =
      whit (a : AdelicGL (r + 2) → ℂ) _ + whit (b : AdelicGL (r + 2) → ℂ) _
    rw [Submodule.coe_add]
    exact whit_add (hK.whitOK a.2) (hK.whitOK b.2) _
  map_smul' c a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun p => ?_)
    show whit ((c • a : TrSpan φ) : AdelicGL (r + 2) → ℂ) _ = c • whit (a : AdelicGL (r + 2) → ℂ) _
    rw [Submodule.coe_smul, smul_eq_mul]
    exact whit_smul (hK.whitOK a.2) c _

theorem coe_kirT₀ (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) (ψ : TrSpan φ) :
    kirT₀ hK hL ψ = (hL ψ ψ.2).toLp _ := rfl

theorem norm_sq_toLp_eq {f : (Fin (r + 1) → ℝ) × Ksub (r + 1) → ℂ} (hf : MemLp f 2 (μK r)) :
    ‖hf.toLp f‖ ^ 2 = RCLike.re (∫ p, f p * starRingEnd ℂ (f p) ∂μK r) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (hf.toLp f), L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf] with p hp
  rw [hp, RCLike.inner_apply]

theorem norm_kirT₀ (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    (ψ : TrSpan φ) : ‖((Real.sqrt κ)⁻¹ : ℂ) • kirT₀ hK hL ψ‖ = ‖kirE hK ψ‖ := by
  have hsq : ‖kirT₀ hK hL ψ‖ ^ 2 = κ * ‖kirE hK ψ‖ ^ 2 := by
    rw [coe_kirT₀, norm_sq_toLp_eq, hK0 ψ ψ.2 ψ ψ.2, ← inner_kirE_self hK ψ,
      RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ) (kirE hK ψ)]
  have hs := Real.sqrt_pos.mpr hκ
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h1 : ‖kirT₀ hK hL ψ‖ = Real.sqrt κ * ‖kirE hK ψ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (kirT₀ hK hL ψ)), hsq, Real.sqrt_mul hκ.le,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

def kirT (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2)) :
    KirH φ →L[ℂ] Lp ℂ 2 (μK r) :=
  ((Real.sqrt κ : ℝ) : ℂ) • ((((Real.sqrt κ)⁻¹ : ℂ) • kirT₀ hK hL).extendOfIsometry
    (kirE_denseRange hK) (norm_kirT₀ hK hL hκ hK0)).toContinuousLinearMap

theorem kirT_kirE (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2)) (ψ : TrSpan φ) :
    kirT hK hL hκ hK0 (kirE hK ψ) = kirT₀ hK hL ψ := by
  have hs : ((Real.sqrt κ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hκ).ne'
  simp only [kirT, FunLike.coe_smul, Pi.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearMap.extendOfIsometry_eq, LinearMap.smul_apply]
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem norm_kirT (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2)) (v : KirH φ) :
    ‖kirT hK hL hκ hK0 v‖ = Real.sqrt κ * ‖v‖ := by
  simp only [kirT, FunLike.coe_smul, Pi.smul_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg κ),
    LinearIsometry.norm_map]

def kirSpan (φ : AdelicGL (r + 2) → ℂ) : Submodule ℂ (GL (Fin (r + 1)) ℝ → ℂ) :=
  Submodule.span ℂ {F | ∃ ψ ∈ TrSpan φ, F = kirF ψ}

theorem kirSpan_induction {P : (GL (Fin (r + 1)) ℝ → ℂ) → Prop}
    (hgen : ∀ ψ ∈ TrSpan φ, P (kirF ψ)) (h0 : P 0) (hadd : ∀ F G, P F → P G → P (F + G))
    (hsmul : ∀ (c : ℂ) F, P F → P (c • F)) {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : F ∈ kirSpan φ) :
    P F := by
  refine Submodule.span_induction (p := fun F _ => P F) ?_ h0
    (fun F G _ _ hF hG => hadd F G hF hG) (fun c F _ hF => hsmul c F hF) hF
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hgen ψ hψ

theorem kirT_surj (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    (hne : ∃ g : GL (Fin (r + 2)) ℝ, whit φ (g, 1) ≠ 0) :
    Function.Surjective (kirT hK hL hκ hK0) := by
  set ε : ℂ := -(2 * Real.pi * Complex.I) with hεd
  have hε0 : ε ≠ 0 := by
    simp [hεd, Real.pi_ne_zero, Complex.I_ne_zero]
  have hεre : ε.re = 0 := by simp [hεd]
  have hLK : ∀ F ∈ kirSpan φ, MemLp (fun p => F (iwPt p)) 2 (μK r) := fun F hF =>
    kirSpan_induction (P := fun F => MemLp (fun p => F (iwPt p)) 2 (μK r))
      (fun ψ hψ => hL ψ hψ) (MemLp.zero) (fun _ _ h1 h2 => h1.add h2)
      (fun c _ h => h.const_smul c) hF
  refine kir_surj hε0 hεre (kirSpan φ) ?_ ?_ hLK ?_ ?_ ?_ (kirT hK hL hκ hK0)
    (Real.sqrt_pos.mpr hκ) (norm_kirT hK hL hκ hK0) ?_
  · intro F hF
    exact kirSpan_induction (P := Continuous) (fun ψ hψ => continuous_kirF (hK.whitOK hψ))
      continuous_const (fun _ _ h1 h2 => h1.add h2) (fun c _ h => h.const_smul c) hF
  · intro F hF
    refine kirSpan_induction (P := Whit ε) (fun ψ hψ => whit_kirF (hK.whitOK hψ)) ?_ ?_ ?_ hF
    · intro u g _
      simp
    · intro F G h1 h2 u g hu
      simp only [Pi.add_apply]
      rw [h1 u g hu, h2 u g hu, mul_add]
    · intro c F h u g hu
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h u g hu]
      ring
  · intro F hF g
    refine kirSpan_induction (P := fun F => (fun h => F (h * g)) ∈ kirSpan φ) ?_ ?_ ?_ ?_ hF
    · intro ψ hψ
      refine Submodule.subset_span ⟨_, rightReal_mem_trSpan hψ (Arch.blkGL (r + 1) 1 g), ?_⟩
      funext h
      rw [kirF_rightReal (hK.whitOK hψ)]
    · exact (kirSpan φ).zero_mem
    · intro F G h1 h2
      exact (kirSpan φ).add_mem h1 h2
    · intro c F h
      exact (kirSpan φ).smul_mem c h
  · intro F hF X
    refine kirSpan_induction (P := fun F => (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
      ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) * F h) ∈
        kirSpan φ) ?_ ?_ ?_ ?_ hF
    · intro ψ hψ
      refine Submodule.subset_span ⟨_, rightReal_mem_trSpan hψ (uX X), ?_⟩
      funext h
      rw [kirF_uX (hK.whitOK hψ)]
    · simp only [Pi.zero_apply, mul_zero]
      exact (kirSpan φ).zero_mem
    · intro F G h1 h2
      have e : (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
          ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
            (F + G) h) = (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
          ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
            F h) + (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
          ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
            G h) := by
        funext h
        simp only [Pi.add_apply]
        ring
      rw [e]
      exact (kirSpan φ).add_mem h1 h2
    · intro c F h
      have e : (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
          ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
            (c • F) h) = c • (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
          ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
            F h) := by
        funext h
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact (kirSpan φ).smul_mem c h
  · obtain ⟨g₀, hg₀⟩ := hne
    have hφW : WhitOK φ := (hK.rep.1 φ hK.mem).whitOK
    have hmem : rightReal g₀ φ ∈ TrSpan φ :=
      Submodule.subset_span ⟨g₀, φ, self_mem_archSpan φ, rfl⟩
    rw [Submodule.ne_bot_iff]
    refine ⟨kirF (rightReal g₀ φ), Submodule.subset_span ⟨_, hmem, rfl⟩, fun h0 => hg₀ ?_⟩
    have e1 := congrFun h0 1
    have e2 := congrFun (whit_rightReal hφW g₀ 1) (Arch.blkGL (r + 1) 1 1)
    simp only [rTr, map_one, one_mul] at e2
    simp only [kirF, map_one, Pi.zero_apply] at e1
    rw [e2] at e1
    exact e1
  · intro F hF hF'
    have key := kirSpan_induction (P := fun F => ∃ hF : MemLp (fun p => F (iwPt p)) 2 (μK r),
      hF.toLp _ ∈ Set.range (kirT hK hL hκ hK0))
      (fun ψ hψ => ⟨hL ψ hψ, kirE hK ⟨ψ, hψ⟩, kirT_kirE hK hL hκ hK0 ⟨ψ, hψ⟩⟩)
      ⟨MemLp.zero, 0, by rw [map_zero]; exact (MemLp.toLp_zero _).symm⟩
      (fun F G ⟨h1, v1, hv1⟩ ⟨h2, v2, hv2⟩ => ⟨h1.add h2, v1 + v2, by
        rw [map_add, hv1, hv2]; exact (MemLp.toLp_add h1 h2).symm⟩)
      (fun c F ⟨h, v, hv⟩ => ⟨h.const_smul c, c • v, by
        rw [map_smul, hv]; exact (MemLp.toLp_const_smul c h).symm⟩) hF
    obtain ⟨_, v, hv⟩ := key
    exact ⟨v, hv⟩

theorem re_eps : (-(2 * (Real.pi : ℂ) * Complex.I)).re = 0 := by simp

theorem kirF_mul_iwPt {ψ : AdelicGL (r + 2) → ℂ} (hψ : WhitOK ψ) (g : GL (Fin (r + 1)) ℝ)
    (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) :
    kirF ψ (iwPt p * g) = psiR (-(2 * Real.pi * Complex.I)) (nMatU (KirR.coc g p)) *
      kirF ψ (iwPt (KirR.act g p)) := by
  have hu : IsUnipR ((nU (KirR.coc g p) : GL (Fin (r + 1)) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
    rw [KirR.coe_nU]
    exact KirR.isUnipR_nMatU _
  rw [KirR.iwPt_mul, whit_kirF hψ _ _ hu, KirR.coe_nU]

end Selberg.Automorphic.RS
