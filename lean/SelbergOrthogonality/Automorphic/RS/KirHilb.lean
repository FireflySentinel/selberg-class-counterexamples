module

public import SelbergOrthogonality.Automorphic.RS.Orth
public import SelbergOrthogonality.Automorphic.RS.ConvFin
public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp
public import SelbergOrthogonality.Automorphic.Reduce.HCCore
public import SelbergOrthogonality.Automorphic.Arch.KirAct

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Measure Cusp Reduce

variable {n : ℕ}

def ArchSpan (φ : AdelicGL n → ℂ) : Submodule ℂ (AdelicGL n → ℂ) :=
  sInf {U | φ ∈ U ∧ (∀ ψ ∈ U, ∀ X, lieDeriv X ψ ∈ U) ∧
    ∀ ψ ∈ U, ∀ k, IsOrthogonal k → rightReal k ψ ∈ U}

theorem self_mem_archSpan (φ : AdelicGL n → ℂ) : φ ∈ ArchSpan φ :=
  Submodule.mem_sInf.mpr fun _ hU => hU.1

theorem lieDeriv_mem_archSpan {φ ψ : AdelicGL n → ℂ} (hψ : ψ ∈ ArchSpan φ)
    (X : Matrix (Fin n) (Fin n) ℝ) : lieDeriv X ψ ∈ ArchSpan φ :=
  Submodule.mem_sInf.mpr fun U hU => hU.2.1 ψ (Submodule.mem_sInf.mp hψ U hU) X

theorem rightReal_mem_archSpan {φ ψ : AdelicGL n → ℂ} (hψ : ψ ∈ ArchSpan φ)
    {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) : rightReal k ψ ∈ ArchSpan φ :=
  Submodule.mem_sInf.mpr fun U hU => hU.2.2 ψ (Submodule.mem_sInf.mp hψ U hU) k hk

theorem archSpan_le {φ : AdelicGL n → ℂ} {U : Submodule ℂ (AdelicGL n → ℂ)} (hφ : φ ∈ U)
    (hL : ∀ ψ ∈ U, ∀ X, lieDeriv X ψ ∈ U)
    (hK : ∀ ψ ∈ U, ∀ k, IsOrthogonal k → rightReal k ψ ∈ U) : ArchSpan φ ≤ U :=
  sInf_le ⟨hφ, hL, hK⟩

def TrSpan (φ : AdelicGL n → ℂ) : Submodule ℂ (AdelicGL n → ℂ) :=
  Submodule.span ℂ {f | ∃ g : GL (Fin n) ℝ, ∃ ψ ∈ ArchSpan φ, f = rightReal g ψ}

theorem rightReal_rightReal (g₁ g₂ : GL (Fin n) ℝ) (ψ : AdelicGL n → ℂ) :
    rightReal g₁ (rightReal g₂ ψ) = rightReal (g₁ * g₂) ψ := by
  funext x
  simp only [rightReal, mul_assoc]

theorem rightReal_one (ψ : AdelicGL n → ℂ) : rightReal (1 : GL (Fin n) ℝ) ψ = ψ := by
  funext x
  simp [rightReal]

def rightRealL (g : GL (Fin n) ℝ) : (AdelicGL n → ℂ) →ₗ[ℂ] (AdelicGL n → ℂ) where
  toFun := rightReal g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rightReal_mem_trSpan {φ ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) (g : GL (Fin n) ℝ) :
    rightReal g ψ ∈ TrSpan φ := by
  change rightRealL g ψ ∈ TrSpan φ
  refine Submodule.span_induction (p := fun ψ _ => rightRealL g ψ ∈ TrSpan φ) ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨h, χ, hχ, rfl⟩
    refine Submodule.subset_span ⟨g * h, χ, hχ, ?_⟩
    exact rightReal_rightReal g h χ
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

theorem lintegral_rsMeasure_mul_right {a : AdelicGL n} (ha : adNorm a = 1)
    {F : AdelicGL n → ENNReal} (hF : ∀ (γ : GL (Fin n) ℚ) (x : AdelicGL n),
      F (rationalPoint γ * x) = F x) :
    ∫⁻ x, F (x * a) ∂rsMeasure n = ∫⁻ x, F x ∂rsMeasure n := by
  have hmp : MeasurePreserving (· * a) (haar1 n) (haar1 n) :=
    ⟨measurable_mul_const a, map_mul_right_haar1 ha⟩
  have hemb : MeasurableEmbedding (· * a : AdelicGL n → AdelicGL n) :=
    (MeasurableEquiv.mulRight a).measurableEmbedding
  have hfd : IsFundamentalDomain (GL (Fin n) ℚ) ((· * a) ⁻¹' fundA n) (haar1 n) :=
    isFundamentalDomain_haar1.preimage_of_equiv hmp.quasiMeasurePreserving
      Function.bijective_id fun γ x => by simp only [id, smul_def, mul_assoc]
  rw [rsMeasure, ← hmp.setLIntegral_comp_preimage_emb hemb F (fundA n)]
  refine (hfd.setLIntegral_eq isFundamentalDomain_haar1 _ fun γ x => ?_).symm
  show F (γ • x * a) = F (x * a)
  rw [smul_def, mul_assoc, hF]

theorem norm_unitCentral_pow {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    ‖(c : ℂ) ^ ((τ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
  simp

theorem scal_scal_inv {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) : scal c (scal c⁻¹ g) = g := by
  ext1
  rw [val_scal hc, val_scal (inv_ne_zero hc), smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem norm_unitCentral {τ : ℝ} {ψ : AdelicGL n → ℂ} (hψ : UnitCentral τ ψ) {c : ℝ} (hc : 0 < c)
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) : ‖ψ (scal c y, h)‖ = ‖ψ (y, h)‖ := by
  rw [hψ c hc (y, h), norm_mul, norm_unitCentral_pow hc, one_mul]

theorem exists_unimodular (hn : 0 < n) (g : GL (Fin n) ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ g' : GL (Fin n) ℝ, |(g' : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧
      g = scal c g' := by
  set d := |(g : Matrix (Fin n) (Fin n) ℝ).det| with hd
  have hd0 : 0 < d := abs_pos.mpr (isUnit_det_GL g).ne_zero
  set c := d ^ ((n : ℝ)⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hd0 _
  refine ⟨c, hc0, scal c⁻¹ g, ?_, (scal_scal_inv hc0.ne' g).symm⟩
  rw [det_scal (inv_ne_zero hc0.ne'), abs_mul, abs_pow, abs_inv, abs_of_pos hc0, ← hd, inv_pow,
    hc, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, inv_mul_cancel₀ (by exact_mod_cast hn.ne'),
    Real.rpow_one, inv_mul_cancel₀ hd0.ne']

theorem UnitCentral.lieDeriv {τ : ℝ} {ψ : AdelicGL n → ℂ} (hψ : UnitCentral τ ψ)
    (X : Matrix (Fin n) (Fin n) ℝ) : UnitCentral τ (Selberg.lieDeriv X ψ) := fun c hc x => by
  show deriv (fun t : ℝ => ψ (scal c x.1 * expGL (t • X), x.2)) 0 =
    _ * deriv (fun t : ℝ => ψ (x.1 * expGL (t • X), x.2)) 0
  have e : (fun t : ℝ => ψ (scal c x.1 * expGL (t • X), x.2)) =
      fun t => (c : ℂ) ^ ((τ : ℂ) * Complex.I) * ψ (x.1 * expGL (t • X), x.2) := by
    funext t
    rw [← scal_mul_right]
    exact hψ c hc (x.1 * expGL (t • X), x.2)
  rw [e, deriv_const_mul_field']

def ucSub (V : Submodule ℂ (AdelicGL n → ℂ)) (τ : ℝ) : Submodule ℂ (AdelicGL n → ℂ) where
  carrier := {ψ | ψ ∈ V ∧ UnitCentral τ ψ}
  add_mem' ha hb := ⟨V.add_mem ha.1 hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨V.zero_mem, UnitCentral.zero τ⟩
  smul_mem' c _ ha := ⟨V.smul_mem c ha.1, ha.2.smul c⟩

theorem archSpan_le_ucSub {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    {φ : AdelicGL n → ℂ} (hφ : φ ∈ V) {τ : ℝ} (hτ : UnitCentral τ φ) :
    ArchSpan φ ≤ ucSub V τ :=
  archSpan_le ⟨hφ, hτ⟩ (fun ψ hψ X => ⟨hVW.2.1.2.2 ψ hψ.1 X, hψ.2.lieDeriv X⟩)
    (fun ψ hψ k hk => ⟨hVW.2.1.2.1 ψ hψ.1 k hk, hψ.2.rightReal k⟩)

theorem bdd_of_mem {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) (hc : IsCuspForm ψ) {τ : ℝ} (hu : UnitCentral τ ψ) :
    ∃ B : ℝ, ∀ x, ‖ψ x‖ ≤ B := by
  obtain ⟨C, hC⟩ := RSGlobal.siegelRapid_mul hVW hn hψ hc (hVW.1 ψ hψ).toSmoothAuto 0
  refine ⟨Real.sqrt (max C 0), fun x => ?_⟩
  obtain ⟨γ, hγ, -⟩ := existsUnique_smul_mem_fundA x
  have hx : ψ x = ψ (γ • x) := by
    rw [smul_def]
    exact ((hVW.1 ψ hψ).rational γ x).symm
  obtain ⟨hz1, hz2⟩ := hγ
  obtain ⟨c, hc0, y, hy, hzy⟩ := exists_unimodular (by omega) (γ • x).1
  have hys : y ∈ siegel n := (scal_mem_siegel_iff hc0 y).mp (hzy ▸ hz1.1)
  have key := hC y hys hy (γ • x).2 hz2
  rw [pow_zero, inv_one, mul_one, norm_mul, Complex.norm_conj] at key
  have e : ‖ψ x‖ = ‖ψ (y, (γ • x).2)‖ := by
    rw [hx, show γ • x = ((γ • x).1, (γ • x).2) from rfl, hzy, norm_unitCentral hu hc0]
  rw [e, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by nlinarith [le_max_left C 0])

theorem isSmoothAuto_one : RSGlobal.IsSmoothAuto (fun _ : AdelicGL n => (1 : ℂ)) where
  rational _ _ := rfl
  smooth _ := (contDiffOn_const (c := (1 : ℂ))).congr fun M hM => by
    simp [show IsUnit (Matrix.of M) from hM]
  locallyConstant := ⟨⊤, isOpen_univ, fun _ _ => funext fun _ => rfl⟩
  moderate _ := ⟨1, 0, fun g => by simp⟩

structure Good (τ : ℝ) (ψ : AdelicGL n → ℂ) : Prop where
  cont : Continuous ψ
  left : LeftInv ψ
  cent : UnitCentral τ ψ
  bdd : ∃ B : ℝ, ∀ x, ‖ψ x‖ ≤ B
  int : Integrable ψ (rsMeasure n)

theorem good_of_mem {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) (hc : IsCuspForm ψ) {τ : ℝ} (hu : UnitCentral τ ψ) :
    Good τ ψ where
  cont := RSGlobal.continuous_of_isAutomorphicForm (hVW.1 ψ hψ)
  left := (hVW.1 ψ hψ).rational
  cent := hu
  bdd := bdd_of_mem hVW hn hψ hc hu
  int := by
    have h := (RSGlobal.admissible_cusp hVW hn hψ hc isSmoothAuto_one).integrable
    simpa using h

theorem Good.zero (τ : ℝ) : Good τ (0 : AdelicGL n → ℂ) where
  cont := continuous_const
  left _ _ := rfl
  cent := UnitCentral.zero τ
  bdd := ⟨0, fun _ => by simp⟩
  int := integrable_zero _ _ _

theorem Good.add {τ : ℝ} {ψ χ : AdelicGL n → ℂ} (h₁ : Good τ ψ) (h₂ : Good τ χ) :
    Good τ (ψ + χ) where
  cont := h₁.cont.add h₂.cont
  left γ x := by simp only [Pi.add_apply, h₁.left γ x, h₂.left γ x]
  cent := h₁.cent.add h₂.cent
  bdd := by
    obtain ⟨B₁, hB₁⟩ := h₁.bdd
    obtain ⟨B₂, hB₂⟩ := h₂.bdd
    exact ⟨B₁ + B₂, fun x => (norm_add_le _ _).trans (add_le_add (hB₁ x) (hB₂ x))⟩
  int := h₁.int.add h₂.int

theorem Good.smul {τ : ℝ} {ψ : AdelicGL n → ℂ} (h : Good τ ψ) (a : ℂ) : Good τ (a • ψ) where
  cont := continuous_const.mul h.cont
  left γ x := by simp only [Pi.smul_apply, smul_eq_mul, h.left γ x]
  cent := h.cent.smul a
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    exact ⟨‖a‖ * B, fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg a)⟩
  int := h.int.smul a

theorem lintegral_rightReal {τ : ℝ} {ψ : AdelicGL n → ℂ} (hl : LeftInv ψ) (hu : UnitCentral τ ψ)
    (hn : 0 < n) (g : GL (Fin n) ℝ) (F : ℝ → ENNReal) :
    ∫⁻ x, F ‖rightReal g ψ x‖ ∂rsMeasure n = ∫⁻ x, F ‖ψ x‖ ∂rsMeasure n := by
  obtain ⟨c, hc0, g', hg', rfl⟩ := exists_unimodular hn g
  have e : ∀ x : AdelicGL n, ‖rightReal (scal c g') ψ x‖ = ‖ψ (x * ((g', 1) : AdelicGL n))‖ := by
    intro x
    show ‖ψ (x.1 * scal c g', x.2)‖ = ‖ψ (x.1 * g', x.2 * 1)‖
    rw [mul_one, show x.1 * scal c g' = scal c (x.1 * g') from (scal_mul_left c x.1 g').symm,
      norm_unitCentral hu hc0]
  simp_rw [e]
  refine lintegral_rsMeasure_mul_right (F := fun x => F ‖ψ x‖) ?_ ?_
  · rw [adNorm_real, hg']
  · intro γ x
    rw [hl γ x]

theorem Good.rightReal {τ : ℝ} {ψ : AdelicGL n → ℂ} (h : Good τ ψ) (hn : 0 < n)
    (g : GL (Fin n) ℝ) : Good τ (rightReal g ψ) where
  cont := h.cont.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
  left γ x := by
    show ψ ((rationalPoint γ).1 * x.1 * g, (rationalPoint γ).2 * x.2) = ψ (x.1 * g, x.2)
    rw [mul_assoc]
    exact h.left γ (x.1 * g, x.2)
  cent := h.cent.rightReal g
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    exact ⟨B, fun x => hB _⟩
  int := by
    refine ⟨(h.cont.comp ((continuous_fst.mul continuous_const).prodMk
      continuous_snd)).aestronglyMeasurable, ?_⟩
    have e := lintegral_rightReal h.left h.cent hn g (fun t => ENNReal.ofReal t)
    simp only [HasFiniteIntegral, ← ofReal_norm]
    rw [e]
    simpa only [HasFiniteIntegral, ← ofReal_norm] using h.int.2

theorem good_of_mem_trSpan {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    (hn : 2 ≤ n) (hcV : ∀ ψ ∈ V, IsCuspForm ψ) {φ : AdelicGL n → ℂ} (hφ : φ ∈ V) {τ : ℝ}
    (hτ : UnitCentral τ φ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) : Good τ ψ := by
  refine Submodule.span_induction (p := fun ψ _ => Good τ ψ) ?_ (Good.zero τ)
    (fun _ _ _ _ ha hb => ha.add hb) (fun a _ _ h => h.smul a) hψ
  rintro _ ⟨g, χ, hχ, rfl⟩
  have hU := archSpan_le_ucSub hVW hφ hτ hχ
  exact (good_of_mem hVW hn hU.1 (hcV χ hU.1) hU.2).rightReal (by omega) g

theorem Good.memLp {τ : ℝ} {ψ : AdelicGL n → ℂ} (h : Good τ ψ) : MemLp ψ 2 (rsMeasure n) := by
  obtain ⟨B, hB⟩ := h.bdd
  rw [memLp_two_iff_integrable_sq_norm h.int.aestronglyMeasurable]
  refine (h.int.norm.const_mul B).mono' (h.int.aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

theorem eLpNorm_rightReal {τ : ℝ} {ψ : AdelicGL n → ℂ} (h : Good τ ψ) (hn : 0 < n)
    (g : GL (Fin n) ℝ) :
    eLpNorm (rightReal g ψ) 2 (rsMeasure n) = eLpNorm ψ 2 (rsMeasure n) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (h.rightReal hn g).int.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      h.int.aestronglyMeasurable]
  congr 1
  simp_rw [← ofReal_norm]
  exact lintegral_rightReal h.left h.cent hn g fun t => ENNReal.ofReal t ^ (2 : ENNReal).toReal

abbrev L2 (n : ℕ) := Lp ℂ 2 (rsMeasure n)

def KirH (φ : AdelicGL n → ℂ) : Submodule ℂ (L2 n) :=
  (Submodule.span ℂ {f | ∃ ψ ∈ TrSpan φ, ∃ h : MemLp ψ 2 (rsMeasure n), f = h.toLp ψ}).topologicalClosure

instance (φ : AdelicGL n → ℂ) : CompleteSpace (KirH φ) := by
  have : IsClosed ((KirH φ : Submodule ℂ (L2 n)) : Set (L2 n)) :=
    Submodule.isClosed_topologicalClosure _
  infer_instance

structure KirHyp (V W : Submodule ℂ (AdelicGL n → ℂ)) (φ : AdelicGL n → ℂ) (τ : ℝ) : Prop where
  rep : IsAutomorphicRep V W
  two : 2 ≤ n
  cusp : ∀ ψ ∈ V, IsCuspForm ψ
  mem : φ ∈ V
  cent : UnitCentral τ φ
  zeig : ∃ c : ℕ → ℂ, φ ∈ Arch.KirLie.zEig V c

variable {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ} {τ : ℝ}

theorem KirHyp.good (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) : Good τ ψ :=
  good_of_mem_trSpan hK.rep hK.two hK.cusp hK.mem hK.cent hψ

theorem KirHyp.pos (hK : KirHyp V W φ τ) : 0 < n := by
  have := hK.two
  omega

def kirE (hK : KirHyp V W φ τ) : TrSpan φ →ₗ[ℂ] KirH φ where
  toFun ψ := ⟨(hK.good ψ.2).memLp.toLp ψ,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, ψ.2, _, rfl⟩)⟩
  map_add' a b := Subtype.ext (MemLp.toLp_add (hK.good a.2).memLp (hK.good b.2).memLp)
  map_smul' c a := Subtype.ext (MemLp.toLp_const_smul c (hK.good a.2).memLp)

theorem coe_kirE (hK : KirHyp V W φ τ) (ψ : TrSpan φ) :
    ((kirE hK ψ : KirH φ) : L2 n) = (hK.good ψ.2).memLp.toLp ψ := by
  simp only [kirE, LinearMap.coe_mk, AddHom.coe_mk]

theorem kirE_denseRange (hK : KirHyp V W φ τ) : DenseRange (kirE hK) := by
  rw [DenseRange, Topology.IsInducing.subtypeVal.dense_iff]
  intro x
  have hx : (x : L2 n) ∈ closure ((Submodule.span ℂ
      {f | ∃ ψ ∈ TrSpan φ, ∃ h : MemLp ψ 2 (rsMeasure n), f = h.toLp ψ} : Submodule ℂ (L2 n)) :
        Set (L2 n)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact x.2
  refine closure_mono ?_ hx
  have hle : Submodule.span ℂ {f | ∃ ψ ∈ TrSpan φ, ∃ h : MemLp ψ 2 (rsMeasure n), f = h.toLp ψ} ≤
      LinearMap.range ((KirH φ).subtype ∘ₗ kirE hK) := by
    rw [Submodule.span_le]
    rintro _ ⟨ψ, hψ, h, rfl⟩
    exact ⟨⟨ψ, hψ⟩, by rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_kirE]⟩
  intro f hf
  obtain ⟨ψ, rfl⟩ := hle hf
  exact ⟨kirE hK ψ, ⟨ψ, rfl⟩, rfl⟩

theorem norm_kirE (hK : KirHyp V W φ τ) (ψ : TrSpan φ) :
    ‖kirE hK ψ‖ = (eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n)).toReal := by
  rw [show ‖kirE hK ψ‖ = ‖((kirE hK ψ : KirH φ) : L2 n)‖ from rfl, coe_kirE, Lp.norm_toLp]

def rtL (g : GL (Fin n) ℝ) : TrSpan φ →ₗ[ℂ] TrSpan φ :=
  (rightRealL g).restrict fun _ hψ => rightReal_mem_trSpan hψ g

theorem coe_rtL (g : GL (Fin n) ℝ) (ψ : TrSpan φ) :
    ((rtL g ψ : TrSpan φ) : AdelicGL n → ℂ) = rightReal g ψ := rfl

theorem norm_kirE_rtL (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) (ψ : TrSpan φ) :
    ‖kirE hK (rtL g ψ)‖ = ‖kirE hK ψ‖ := by
  rw [norm_kirE, norm_kirE, coe_rtL, eLpNorm_rightReal (hK.good ψ.2) hK.pos g]

def kirRep (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) : KirH φ →ₗᵢ[ℂ] KirH φ :=
  ((kirE hK).comp (rtL g)).extendOfIsometry (kirE_denseRange hK) fun ψ => norm_kirE_rtL hK g ψ

theorem kirRep_kirE (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) (ψ : TrSpan φ) :
    kirRep hK g (kirE hK ψ) = kirE hK (rtL g ψ) :=
  LinearMap.extendOfIsometry_eq _ _ _ ψ

theorem rtL_mul (g₁ g₂ : GL (Fin n) ℝ) (ψ : TrSpan φ) :
    rtL g₁ (rtL g₂ ψ) = rtL (g₁ * g₂) ψ :=
  Subtype.ext (rightReal_rightReal g₁ g₂ ψ)

theorem rtL_one (ψ : TrSpan φ) : rtL (1 : GL (Fin n) ℝ) ψ = ψ :=
  Subtype.ext (rightReal_one (ψ : AdelicGL n → ℂ))

theorem kirRep_mul (hK : KirHyp V W φ τ) (g₁ g₂ : GL (Fin n) ℝ) :
    kirRep hK (g₁ * g₂) = (kirRep hK g₁).comp (kirRep hK g₂) := by
  refine LinearMap.extendOfIsometry_unique _ _ _ _ (LinearMap.ext fun ψ => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.coe_comp, kirRep_kirE, rtL_mul]

theorem kirRep_one (hK : KirHyp V W φ τ) : kirRep hK 1 = LinearIsometry.id := by
  refine LinearMap.extendOfIsometry_unique _ _ _ _ (LinearMap.ext fun ψ => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.coe_id, id, rtL_one]

theorem inner_kirE_rtL (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) (ψ : TrSpan φ) :
    inner ℂ (kirE hK (rtL g ψ)) (kirE hK ψ) =
      ∫ x, starRingEnd ℂ (rightReal g (ψ : AdelicGL n → ℂ) x) * (ψ : AdelicGL n → ℂ) x
        ∂rsMeasure n := by
  rw [Submodule.coe_inner, coe_kirE, coe_kirE, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hK.good (rtL g ψ).2).memLp,
    MemLp.coeFn_toLp (hK.good ψ.2).memLp] with x h1 h2
  rw [h1, h2, coe_rtL]
  rw [RCLike.inner_apply, mul_comm]

theorem tendsto_kirE (hK : KirHyp V W φ τ) (ψ : TrSpan φ) :
    Tendsto (fun g => kirE hK (rtL g ψ)) (𝓝 1) (𝓝 (kirE hK ψ)) := by
  have hG := hK.good ψ.2
  obtain ⟨B, hB⟩ := hG.bdd
  set f : AdelicGL n → ℂ := (ψ : AdelicGL n → ℂ) with hf
  have hlim : Tendsto (fun g : GL (Fin n) ℝ =>
      ∫ x, starRingEnd ℂ (rightReal g f x) * f x ∂rsMeasure n) (𝓝 1)
      (𝓝 (∫ x, starRingEnd ℂ (rightReal 1 f x) * f x ∂rsMeasure n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B * ‖f x‖) ?_ ?_
      (hG.int.norm.const_mul B) ?_
    · exact Eventually.of_forall fun g =>
        ((Complex.continuous_conj.comp (hG.rightReal hK.pos g).cont).mul hG.cont).aestronglyMeasurable
    · exact Eventually.of_forall fun g => Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have hc : Continuous fun g : GL (Fin n) ℝ => starRingEnd ℂ (rightReal g f x) * f x :=
        (Complex.continuous_conj.comp (hG.cont.comp
          ((continuous_const.mul continuous_id).prodMk continuous_const))).mul continuous_const
      exact hc.tendsto 1
  have hnorm2 : ∀ g, ‖kirE hK (rtL g ψ) - kirE hK ψ‖ ^ 2 =
      2 * ‖kirE hK ψ‖ ^ 2 - 2 * RCLike.re (∫ x, starRingEnd ℂ (rightReal g f x) * f x ∂rsMeasure n) := by
    intro g
    rw [@norm_sub_sq ℂ, norm_kirE_rtL, inner_kirE_rtL]
    ring
  have h1 : RCLike.re (∫ x, starRingEnd ℂ (rightReal 1 f x) * f x ∂rsMeasure n) =
      ‖kirE hK ψ‖ ^ 2 := by
    rw [← inner_kirE_rtL hK 1 ψ, rtL_one]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (kirE hK ψ)
  have hsq : Tendsto (fun g => ‖kirE hK (rtL g ψ) - kirE hK ψ‖ ^ 2) (𝓝 1) (𝓝 0) := by
    simp_rw [hnorm2]
    have h2 := (tendsto_const_nhds (x := 2 * ‖kirE hK ψ‖ ^ 2)).sub
      (((RCLike.continuous_re.tendsto _).comp hlim).const_mul 2)
    rw [h1, sub_self] at h2
    exact h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun g => ?_
  simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]

theorem tendsto_kirRep_one (hK : KirHyp V W φ τ) (v : KirH φ) :
    Tendsto (fun g => kirRep hK g v) (𝓝 1) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψ⟩ := (kirE_denseRange hK).exists_dist_lt v (show 0 < ε / 3 by positivity)
  have hA := (Metric.tendsto_nhds.mp (tendsto_kirE hK ψ)) (ε / 3) (by positivity)
  filter_upwards [hA] with g hg
  rw [← kirRep_kirE] at hg
  calc dist (kirRep hK g v) v
      ≤ dist (kirRep hK g v) (kirRep hK g (kirE hK ψ)) + dist (kirRep hK g (kirE hK ψ)) (kirE hK ψ) +
          dist (kirE hK ψ) v := dist_triangle4 _ _ _ _
    _ = dist v (kirE hK ψ) + dist (kirRep hK g (kirE hK ψ)) (kirE hK ψ) + dist v (kirE hK ψ) := by
        rw [LinearIsometry.dist_map, dist_comm (kirE hK ψ) v]
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

theorem continuous_kirRep (hK : KirHyp V W φ τ) (v : KirH φ) :
    Continuous fun g => kirRep hK g v := by
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  have ht : Tendsto (fun g => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' g₀ 1 (by simp)
  have h := ((kirRep hK g₀).continuous.tendsto v).comp ((tendsto_kirRep_one hK v).comp ht)
  refine h.congr fun g => ?_
  simp only [Function.comp_apply]
  have e := congrArg (fun T : KirH φ →ₗᵢ[ℂ] KirH φ => T v) (kirRep_mul hK g₀ (g₀⁻¹ * g))
  simp only [mul_inv_cancel_left, LinearIsometry.coe_comp, Function.comp_apply] at e
  exact e.symm

def kirRepL (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) : KirH φ →L[ℂ] KirH φ :=
  (kirRep hK g).toContinuousLinearMap

theorem kirRepL_mul (hK : KirHyp V W φ τ) (g₁ g₂ : GL (Fin n) ℝ) :
    kirRepL hK (g₁ * g₂) = (kirRepL hK g₁).comp (kirRepL hK g₂) := by
  ext v
  simp [kirRepL, kirRep_mul]

theorem kirRepL_one (hK : KirHyp V W φ τ) : kirRepL hK 1 = ContinuousLinearMap.id ℂ (KirH φ) := by
  ext v
  simp [kirRepL, kirRep_one]

theorem norm_kirRepL (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) (v : KirH φ) :
    ‖kirRepL hK g v‖ = ‖v‖ :=
  (kirRep hK g).norm_map v

theorem continuous_kirRepL (hK : KirHyp V W φ τ) (v : KirH φ) :
    Continuous fun g => kirRepL hK g v :=
  continuous_kirRep hK v

theorem kirRepL_kirE (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) (ψ : TrSpan φ) :
    kirRepL hK g (kirE hK ψ) = kirE hK (rtL g ψ) :=
  kirRep_kirE hK g ψ

theorem KirHyp.memLp (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    MemLp ψ 2 (rsMeasure n) :=
  (hK.good hψ).memLp

theorem archSpan_le_zEig (hn : 1 ≤ n) (hVW : IsAutomorphicRep V W) {c : ℕ → ℂ}
    (hφ : φ ∈ Arch.KirLie.zEig V c) : ArchSpan φ ≤ Arch.KirLie.zEig V c :=
  have hS := Arch.KirLie.zEig_stable hn hVW c
  archSpan_le hφ (fun ψ hψ X => hS.2.2 ψ hψ X) (fun ψ hψ k hk => hS.2.1 ψ hψ k hk)

theorem trSpan_le_zEig (hn : 1 ≤ n) (hVW : IsAutomorphicRep V W) {c : ℕ → ℂ}
    (hφ : φ ∈ Arch.KirLie.zEig V c) : TrSpan φ ≤ Arch.KirLie.zEig ⊤ c := by
  rw [TrSpan, Submodule.span_le]
  rintro _ ⟨g, ψ, hψ, rfl⟩
  have h := archSpan_le_zEig hn hVW hφ hψ
  exact ⟨trivial, realSmooth_rightReal h.2.1 g,
    fun k hk1 hkn => Arch.KirLie.zEig_rightReal h g hk1 hkn⟩

theorem casimir_of_mem_trSpan (hn : 1 ≤ n) (hVW : IsAutomorphicRep V W) {c : ℕ → ℂ}
    (hφ : φ ∈ Arch.KirLie.zEig V c) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : casimir k ψ = c k • ψ :=
  (trSpan_le_zEig hn hVW hφ hψ).2.2 k hk1 hkn

theorem lieDeriv_mem_trSpan (hn : 1 ≤ n) (hVW : IsAutomorphicRep V W) {c : ℕ → ℂ}
    (hφ : φ ∈ Arch.KirLie.zEig V c) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (X : Matrix (Fin n) (Fin n) ℝ) : lieDeriv X ψ ∈ TrSpan φ := by
  induction hψ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, χ, hχ, rfl⟩ := hf
    rw [RSGlobal.lieDeriv_rightReal]
    exact Submodule.subset_span ⟨g, _, lieDeriv_mem_archSpan hχ _, rfl⟩
  | zero =>
    have e : lieDeriv X (0 : AdelicGL n → ℂ) = 0 := by
      funext g
      simp [Selberg.lieDeriv]
    rw [e]
    exact (TrSpan φ).zero_mem
  | add a b ha hb iha ihb =>
    rw [lieDeriv_add (trSpan_le_zEig hn hVW hφ ha).2.1.lieSmooth
      (trSpan_le_zEig hn hVW hφ hb).2.1.lieSmooth]
    exact add_mem iha ihb
  | smul a b _ ih =>
    rw [lieDeriv_smul]
    exact (TrSpan φ).smul_mem a ih

theorem KirHyp.casimir_eq (hK : KirHyp V W φ τ) :
    ∃ c : ℕ → ℂ, ∀ ψ ∈ TrSpan φ, ∀ k, 1 ≤ k → k ≤ n → casimir k ψ = c k • ψ := by
  obtain ⟨c, hc⟩ := hK.zeig
  exact ⟨c, fun ψ hψ k hk1 hkn =>
    casimir_of_mem_trSpan (by have := hK.two; omega) hK.rep hc hψ hk1 hkn⟩

theorem KirHyp.lieDeriv_mem (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (X : Matrix (Fin n) (Fin n) ℝ) : lieDeriv X ψ ∈ TrSpan φ := by
  obtain ⟨c, hc⟩ := hK.zeig
  exact lieDeriv_mem_trSpan (by have := hK.two; omega) hK.rep hc hψ X

end Selberg.Automorphic.RS
