module

public import SelbergOrthogonality.Automorphic.RS.KirT

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Measure Selberg.Automorphic.Arch

section Pair

variable {n : ℕ}

theorem rightReal_scal {τ : ℝ} {ψ : AdelicGL n → ℂ} (hu : UnitCentral τ ψ) {c : ℝ} (hc : 0 < c)
    (P : GL (Fin n) ℝ) :
    rightReal (scal c P) ψ = ((c : ℂ) ^ ((τ : ℂ) * Complex.I)) • rightReal P ψ := by
  funext x
  show ψ (x.1 * scal c P, x.2) = _ * ψ (x.1 * P, x.2)
  rw [← scal_mul_left]
  exact hu c hc (x.1 * P, x.2)

theorem mul_conj_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem integral_rightReal_pair {τ : ℝ} {f₁ f₂ : AdelicGL n → ℂ} (hl₁ : LeftInv f₁)
    (hl₂ : LeftInv f₂) (hu₁ : UnitCentral τ f₁) (hu₂ : UnitCentral τ f₂) (hn : 0 < n)
    (g : GL (Fin n) ℝ) :
    ∫ x, rightReal g f₁ x * starRingEnd ℂ (rightReal g f₂ x) ∂rsMeasure n =
      ∫ x, f₁ x * starRingEnd ℂ (f₂ x) ∂rsMeasure n := by
  obtain ⟨c, hc0, g', hg', rfl⟩ := exists_unimodular hn g
  have h1 := mul_conj_eq_one (norm_unitCentral_pow hc0 τ)
  have e : ∀ x : AdelicGL n,
      rightReal (scal c g') f₁ x * starRingEnd ℂ (rightReal (scal c g') f₂ x) =
        f₁ (x * ((g', 1) : AdelicGL n)) * starRingEnd ℂ (f₂ (x * ((g', 1) : AdelicGL n))) := by
    intro x
    rw [rightReal_scal hu₁ hc0, rightReal_scal hu₂ hc0]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    show _ = f₁ (x.1 * g', x.2 * 1) * starRingEnd ℂ (f₂ (x.1 * g', x.2 * 1))
    rw [mul_one]
    calc _ = ((c : ℂ) ^ ((τ : ℂ) * Complex.I) *
          starRingEnd ℂ ((c : ℂ) ^ ((τ : ℂ) * Complex.I))) *
          (rightReal g' f₁ x * starRingEnd ℂ (rightReal g' f₂ x)) := by ring
      _ = _ := by
        rw [h1, one_mul]
        rfl
  simp_rw [e]
  refine integral_rsMeasure_mul_right (F := fun x => f₁ x * starRingEnd ℂ (f₂ x)) ?_ ?_
  · rw [Reduce.adNorm_real, hg']
  · intro γ x
    show f₁ _ * _ = f₁ _ * _
    rw [hl₁ γ x, hl₂ γ x]

end Pair

theorem integrable_mul_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * starRingEnd ℂ (g x)) μ := by
  have hg' : MemLp (fun x => starRingEnd ℂ (g x)) 2 μ :=
    hg.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  exact hf.integrable_mul hg'

section Dec

variable {r : ℕ}

theorem det_blkM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (blkM A x).det = A.det := by
  simp [blkM, Matrix.coe_reindexAlgEquiv]

theorem exists_dec (g : GL (Fin (r + 2)) ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ X : Fin (r + 1) → ℝ, ∃ A : GL (Fin (r + 1)) ℝ, ∃ k : GL (Fin (r + 2)) ℝ,
      IsOrthogonal k ∧ g = scal c (uX X * Arch.blkGL (r + 1) 1 A) * k := by
  obtain ⟨⟨⟨y, k⟩, u⟩, hq⟩ : ∃ q, iwPsi (r + 2) q = g := ⟨_, iwPsi_iwCoord g⟩
  have hgb : g = (nU u * expDiag y) * (k : GL (Fin (r + 2)) ℝ) := by
    rw [← hq]
    show nU u * (expDiag y * (k : GL (Fin (r + 2)) ℝ)) = _
    rw [mul_assoc]
  set B : GL (Fin (r + 2)) ℝ := nU u * expDiag y with hB
  have hBm : (B : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) =
      nMatU u * Matrix.diagonal fun i => Real.exp (y i) := by
    rw [hB, Units.val_mul, KirR.coe_nU]
    rw [show ((expDiag y : GL (Fin (r + 2)) ℝ) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) =
      Matrix.diagonal fun i => Real.exp (y i) from IsUnit.unit_spec _]
  set c := Real.exp (y (Fin.last (r + 1))) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hlast : ∀ j, (B : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) (Fin.last (r + 1)) j =
      if j = Fin.last (r + 1) then c else 0 := by
    intro j
    rw [hBm, Matrix.mul_diagonal]
    by_cases hj : j = Fin.last (r + 1)
    · subst hj
      simp only [↓reduceIte, nMatU_diag, one_mul, hc]
    · simp only [hj, ↓reduceIte]
      rw [KirR.nMatU_lower u _ _ (lt_of_le_of_ne (Fin.le_last j) hj), zero_mul]
  set M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := c⁻¹ • (B : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ)
    with hMd
  set A' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j => M i.castSucc j.castSucc
    with hA'
  set X : Fin (r + 1) → ℝ := fun i => M i.castSucc (Fin.last (r + 1)) with hX
  have hM : M = blkM A' X := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun d => ?_) j
    · rw [blkM_ll, hMd, Matrix.smul_apply, hlast]
      simp only [↓reduceIte, smul_eq_mul]
      exact inv_mul_cancel₀ hc0.ne'
    · rw [blkM_lc, hMd, Matrix.smul_apply, hlast]
      simp [Fin.castSucc_ne_last]
    · rw [blkM_cl]
    · rw [blkM_cc]
      rfl
  have hdetM : M.det ≠ 0 := by
    rw [hMd, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc0.ne')) (isUnit_det_GL B).ne_zero
  have hdetA : IsUnit A' := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← det_blkM A' X, ← hM]
    exact hdetM
  refine ⟨c, hc0, X, hdetA.unit, k, k.2, ?_⟩
  rw [hgb]
  congr 1
  apply Units.ext
  rw [val_scal hc0.ne', Units.val_mul (uX X), coe_uX, coe_emb, IsUnit.unit_spec, blkM_mul,
    Matrix.one_mul, Matrix.mulVec_zero, zero_add, ← hM, hMd, smul_smul, mul_inv_cancel₀ hc0.ne',
    one_smul]

end Dec

section Kir

variable {r : ℕ}

def thet (τ c : ℝ) (X : Fin (r + 1) → ℝ) (A : GL (Fin (r + 1)) ℝ)
    (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) : ℂ :=
  (c : ℂ) ^ ((τ : ℂ) * Complex.I) *
    (Complex.exp (-(2 * Real.pi * Complex.I) *
      ((∑ j, ((iwPt p : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
        (Fin.last r) j * X j : ℝ) : ℂ)) *
      psiR (-(2 * Real.pi * Complex.I)) (nMatU (KirR.coc A p)))

theorem norm_thet {τ c : ℝ} (hc : 0 < c) (X : Fin (r + 1) → ℝ) (A : GL (Fin (r + 1)) ℝ)
    (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) : ‖thet τ c X A p‖ = 1 := by
  rw [thet, norm_mul, norm_mul, norm_unitCentral_pow hc, KirR.norm_phaseU re_eps,
    KirR.norm_psiR re_eps]
  norm_num

theorem kirF_dec {τ : ℝ} {F : AdelicGL (r + 2) → ℂ} (hW : WhitOK F) (hu : UnitCentral τ F)
    {c : ℝ} (hc : 0 < c) (X : Fin (r + 1) → ℝ) (A : GL (Fin (r + 1)) ℝ)
    (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) :
    kirF (rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A)) F) (iwPt p) =
      thet τ c X A p * kirF F (iwPt (KirR.act A p)) := by
  have hW1 : WhitOK (rightReal (Arch.blkGL (r + 1) 1 A) F) := hW.rightReal _
  have hW2 : WhitOK (rightReal (uX X) (rightReal (Arch.blkGL (r + 1) 1 A) F)) := hW1.rightReal _
  rw [rightReal_scal hu hc, ← rightReal_rightReal]
  have e1 : kirF (((c : ℂ) ^ ((τ : ℂ) * Complex.I)) •
      rightReal (uX X) (rightReal (Arch.blkGL (r + 1) 1 A) F)) (iwPt p) =
      (c : ℂ) ^ ((τ : ℂ) * Complex.I) *
        kirF (rightReal (uX X) (rightReal (Arch.blkGL (r + 1) 1 A) F)) (iwPt p) :=
    whit_smul hW2 _ _
  rw [e1, kirF_uX hW1, kirF_rightReal hW, kirF_mul_iwPt hW, thet]
  ring

def actE (A : GL (Fin (r + 1)) ℝ) :
    ((Fin (r + 1) → ℝ) × Ksub (r + 1)) ≃ᵐ ((Fin (r + 1) → ℝ) × Ksub (r + 1)) where
  toFun := KirR.act A
  invFun := KirR.act A⁻¹
  left_inv := KirR.act_inv A
  right_inv p := by simpa using KirR.act_inv A⁻¹ p
  measurable_toFun := KirR.measurable_act A
  measurable_invFun := KirR.measurable_act A⁻¹

theorem integral_act (A : GL (Fin (r + 1)) ℝ) (H : (Fin (r + 1) → ℝ) × Ksub (r + 1) → ℂ) :
    ∫ p, H (KirR.act A p) ∂μK r = ∫ p, H p ∂μK r :=
  MeasurePreserving.integral_comp' (f := actE A) (KirR.mp_act r A) H

theorem mem_trSpan_of_archSpan {n : ℕ} {φ ψ : AdelicGL n → ℂ} (h : ψ ∈ ArchSpan φ) :
    ψ ∈ TrSpan φ :=
  Submodule.subset_span ⟨1, ψ, h, (rightReal_one ψ).symm⟩

variable {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)} {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ}

theorem gen_eq {a : AdelicGL (r + 2) → ℂ} (ha : a ∈ ArchSpan φ) (g : GL (Fin (r + 2)) ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ X : Fin (r + 1) → ℝ, ∃ A : GL (Fin (r + 1)) ℝ, ∃ a' ∈ ArchSpan φ,
      rightReal g a = rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A)) a' := by
  obtain ⟨c, hc, X, A, k, hk, rfl⟩ := exists_dec g
  exact ⟨c, hc, X, A, rightReal k a, rightReal_mem_archSpan ha hk,
    (rightReal_rightReal _ _ _).symm⟩

theorem hL_of_archSpan (hK : KirHyp V W φ τ)
    (hA : ∀ ψ ∈ ArchSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) :
    ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r) := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, a, ha, rfl⟩ := hx
    obtain ⟨c, hc, X, A, a', ha', e⟩ := gen_eq ha g
    have hT : a' ∈ TrSpan φ := mem_trSpan_of_archSpan ha'
    have hWg : WhitOK (rightReal g a) := hK.whitOK (Submodule.subset_span ⟨g, a, ha, rfl⟩)
    refine ((hA a' ha').comp_measurePreserving (KirR.mp_act r A)).of_le
      ((continuous_kirF hWg).comp (continuous_iwPt _)).aestronglyMeasurable
      (Eventually.of_forall fun p => le_of_eq ?_)
    show ‖kirF (rightReal g a) (iwPt p)‖ = ‖kirF a' (iwPt (KirR.act A p))‖
    rw [e, kirF_dec (hK.whitOK hT) (hK.good hT).cent hc, norm_mul, norm_thet hc, one_mul]
  | zero =>
    have e : (fun p => kirF (0 : AdelicGL (r + 2) → ℂ) (iwPt p)) = fun _ => 0 :=
      funext fun p => whit_zero _
    rw [e]
    exact MemLp.zero'
  | add x y hx hy ihx ihy =>
    have e : (fun p => kirF (x + y) (iwPt p)) = fun p => kirF x (iwPt p) + kirF y (iwPt p) :=
      funext fun p => whit_add (hK.whitOK hx) (hK.whitOK hy) _
    rw [e]
    exact ihx.add ihy
  | smul c x hx ih =>
    have e : (fun p => kirF (c • x) (iwPt p)) = fun p => c * kirF x (iwPt p) :=
      funext fun p => whit_smul (hK.whitOK hx) c _
    rw [e]
    exact ih.const_mul c

theorem hK0_of_core (hK : KirHyp V W φ τ) {κ : ℝ}
    (hcore : ∀ a ∈ ArchSpan φ, ∀ ψ ∈ TrSpan φ,
      ∫ p, kirF a (iwPt p) * starRingEnd ℂ (kirF ψ (iwPt p)) ∂μK r =
        κ * ∫ g, a g * starRingEnd ℂ (ψ g) ∂rsMeasure (r + 2))
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r)) :
    ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2) := by
  have hgen : ∀ a' ∈ ArchSpan φ, ∀ ψ' ∈ TrSpan φ, ∀ c : ℝ, 0 < c →
      ∀ (X : Fin (r + 1) → ℝ) (A : GL (Fin (r + 1)) ℝ),
      ∫ p, kirF (rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A)) a') (iwPt p) *
          starRingEnd ℂ (kirF (rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A)) ψ')
            (iwPt p)) ∂μK r =
        κ * ∫ g, rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A)) a' g *
          starRingEnd ℂ (rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A)) ψ' g)
            ∂rsMeasure (r + 2) := by
    intro a' ha' ψ' hψ' c hc X A
    have hT := mem_trSpan_of_archSpan ha'
    rw [integral_rightReal_pair (hK.good hT).left (hK.good hψ').left (hK.good hT).cent
      (hK.good hψ').cent (by omega), ← hcore a' ha' ψ' hψ']
    simp_rw [kirF_dec (hK.whitOK hT) (hK.good hT).cent hc,
      kirF_dec (hK.whitOK hψ') (hK.good hψ').cent hc]
    have e : ∀ p, thet τ c X A p * kirF a' (iwPt (KirR.act A p)) *
        starRingEnd ℂ (thet τ c X A p * kirF ψ' (iwPt (KirR.act A p))) =
        kirF a' (iwPt (KirR.act A p)) * starRingEnd ℂ (kirF ψ' (iwPt (KirR.act A p))) := by
      intro p
      have h1 := mul_conj_eq_one (norm_thet (τ := τ) hc X A p)
      rw [map_mul]
      calc _ = (thet τ c X A p * starRingEnd ℂ (thet τ c X A p)) *
            (kirF a' (iwPt (KirR.act A p)) *
              starRingEnd ℂ (kirF ψ' (iwPt (KirR.act A p)))) := by ring
        _ = _ := by rw [h1, one_mul]
    simp_rw [e]
    exact integral_act A fun q => kirF a' (iwPt q) * starRingEnd ℂ (kirF ψ' (iwPt q))
  intro ψ₁ hψ₁ ψ₂ hψ₂
  induction hψ₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, a, ha, rfl⟩ := hx
    obtain ⟨c, hc, X, A, a', ha', e⟩ := gen_eq ha g
    have h := hgen a' ha' (rightReal (scal c (uX X * Arch.blkGL (r + 1) 1 A))⁻¹ ψ₂)
      (rightReal_mem_trSpan hψ₂ _) c hc X A
    rw [rightReal_rightReal, mul_inv_cancel, rightReal_one] at h
    rw [e]
    exact h
  | zero =>
    have e : ∀ p, kirF (0 : AdelicGL (r + 2) → ℂ) (iwPt p) = 0 := fun p => whit_zero _
    simp [e]
  | add x y hx hy ihx ihy =>
    have hx1 := integrable_mul_conj (hL x hx) (hL ψ₂ hψ₂)
    have hy1 := integrable_mul_conj (hL y hy) (hL ψ₂ hψ₂)
    have hx2 := integrable_mul_conj (hK.memLp hx) (hK.memLp hψ₂)
    have hy2 := integrable_mul_conj (hK.memLp hy) (hK.memLp hψ₂)
    have e : ∀ p, kirF (x + y) (iwPt p) = kirF x (iwPt p) + kirF y (iwPt p) :=
      fun p => whit_add (hK.whitOK hx) (hK.whitOK hy) _
    simp only [e, Pi.add_apply, add_mul]
    rw [integral_add hx1 hy1, integral_add hx2 hy2, ihx, ihy, mul_add]
  | smul c x hx ih =>
    have e : ∀ p, kirF (c • x) (iwPt p) = c * kirF x (iwPt p) :=
      fun p => whit_smul (hK.whitOK hx) c _
    simp only [e, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, integral_const_mul, ih]
    ring

end Kir

end Selberg.Automorphic.RS
