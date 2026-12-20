module

public import SelbergOrthogonality.Automorphic.RS.C1Exact
public import SelbergOrthogonality.Automorphic.RS.KirGard
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import SelbergOrthogonality.Automorphic.Arch.KirFormula

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped SchwartzMap ComplexOrder ENNReal ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.Measure Selberg.Automorphic.Cusp Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce IsDedekindDomain Rat.HeightOneSpectrum

section Avg

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {ι : X → GL (Fin n) ℝ} {α : X → ℂ}

def avgR (μ : Measure X) (ι : X → GL (Fin n) ℝ) (α : X → ℂ) (b : AdelicGL n → ℂ) :
    AdelicGL n → ℂ :=
  fun x => ∫ t, α t * b (x.1 * ι t, x.2) ∂μ

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem avgR_inv {b : AdelicGL n → ℂ} {h : GL (Fin n) FiniteAdeles} (hb : rightFinite h b = b) :
    rightFinite h (avgR μ ι α b) = avgR μ ι α b := by
  funext x
  show ∫ t, α t * b (x.1 * ι t, x.2 * h) ∂μ = ∫ t, α t * b (x.1 * ι t, x.2) ∂μ
  congr 1
  funext t
  rw [← congrFun hb (x.1 * ι t, x.2)]
  rfl

variable [IsLocallyFiniteMeasure μ]

theorem continuous_avgR_one {b : AdelicGL n → ℂ} (hι : Continuous ι) (hα : Continuous α)
    (hαc : HasCompactSupport α) (hb : ∀ h, Continuous fun y : GL (Fin n) ℝ => b (y, h))
    (h : GL (Fin n) FiniteAdeles) : Continuous fun y : GL (Fin n) ℝ => avgR μ ι α b (y, h) := by
  have hf : Continuous (Function.uncurry fun (y : GL (Fin n) ℝ) (t : X) => α t * b (y * ι t, h)) :=
    (hα.comp continuous_snd).mul ((hb h).comp (continuous_fst.mul (hι.comp continuous_snd)))
  refine (continuous_parametric_integral_of_continuous (μ := μ) hf hαc.isCompact).congr fun y => ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

theorem WhitOK.avgR {b : AdelicGL n → ℂ} (hb : WhitOK b) (hι : Continuous ι) (hα : Continuous α)
    (hαc : HasCompactSupport α) : WhitOK (avgR μ ι α b) where
  rat γ g := by
    show ∫ t, α t * b ((rationalPoint γ * g).1 * ι t, (rationalPoint γ * g).2) ∂μ =
      ∫ t, α t * b (g.1 * ι t, g.2) ∂μ
    congr 1
    funext t
    rw [← hb.rat γ (g.1 * ι t, g.2)]
    congr 2
    exact Prod.ext (by simp only [Prod.fst_mul, mul_assoc]) (by simp only [Prod.snd_mul])
  loc := by
    obtain ⟨U, hU, hUi⟩ := hb.loc
    exact ⟨U, hU, fun h hh => avgR_inv (hUi h hh)⟩
  cont h := continuous_avgR_one hι hα hαc hb.cont h

theorem integrable_avg_prod {G : GL (Fin n) ℝ → ℂ} (hG : Continuous G) (hι : Continuous ι)
    (hα : Continuous α) (hαc : HasCompactSupport α) (M j : ℕ) (y : GL (Fin n) ℝ) :
    Integrable (Function.uncurry fun (s : UnitAddTorus (Fin n)) (t : X) =>
      α t * (G (colGL j ((M : ℝ) • liftT s) * (y * ι t)) * chi j ((M : ℝ) • liftT s)))
      ((volume : Measure (UnitAddTorus (Fin n))).prod μ) := by
  set H : (Fin n → ℝ) × X → ℂ := fun p =>
    G (colGL j ((M : ℝ) • p.1) * (y * ι p.2)) * chi j ((M : ℝ) • p.1) with hHd
  have hs : Continuous fun p : (Fin n → ℝ) × X => (M : ℝ) • p.1 :=
    continuous_fst.const_smul (M : ℝ)
  have hH : Continuous H :=
    (hG.comp (((continuous_colGL j).comp hs).mul (continuous_const.mul (hι.comp continuous_snd)))).mul
      ((continuous_chi j).comp hs)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).prod hαc).exists_bound_of_continuousOn
    hH.continuousOn
  have hαi : Integrable α μ := hα.integrable_of_hasCompactSupport hαc
  refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (hαi.norm.mul_const C)) ?_
    (ae_of_all _ fun p => ?_)
  · exact ((hα.measurable.comp measurable_snd).mul
      (hH.measurable.comp (measurable_liftT.prodMap measurable_id))).aestronglyMeasurable
  · show ‖α p.2 * H (liftT p.1, p.2)‖ ≤ 1 * (‖α p.2‖ * C)
    rw [one_mul, norm_mul]
    by_cases ht : p.2 ∈ tsupport α
    · exact mul_le_mul_of_nonneg_left (hC _ (Set.mk_mem_prod (liftT_mem p.1) ht)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero, zero_mul, zero_mul]

variable [SFinite μ]

theorem stage_avgR (M : ℕ) (hι : Continuous ι) (hα : Continuous α) (hαc : HasCompactSupport α)
    {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) : ∀ d,
    stage M (fun z => ∫ t, α t * f (z * ι t) ∂μ) d = fun y => ∫ t, α t * stage M f d (y * ι t) ∂μ
  | 0 => rfl
  | d + 1 => by
    change colAvg M (n - 1 - d) (stage M (fun z => ∫ t, α t * f (z * ι t) ∂μ) d) =
      fun y => ∫ t, α t * colAvg M (n - 1 - d) (stage M f d) (y * ι t) ∂μ
    rw [stage_avgR M hι hα hαc hf d]
    funext y
    have hG := continuous_stage hf M d
    set G := stage M f d
    set j := n - 1 - d
    show ∫ s : UnitAddTorus (Fin n), (∫ t, α t * G (colGL j ((M : ℝ) • liftT s) * y * ι t) ∂μ) *
        chi j ((M : ℝ) • liftT s) =
      ∫ t, α t * (∫ s : UnitAddTorus (Fin n), G (colGL j ((M : ℝ) • liftT s) * (y * ι t)) *
        chi j ((M : ℝ) • liftT s)) ∂μ
    calc _ = ∫ s : UnitAddTorus (Fin n), ∫ t, α t * (G (colGL j ((M : ℝ) • liftT s) * (y * ι t)) *
          chi j ((M : ℝ) • liftT s)) ∂μ := by
          congr 1
          funext s
          rw [← integral_mul_const]
          congr 1
          funext t
          rw [mul_assoc (colGL j ((M : ℝ) • liftT s)) y, mul_assoc]
      _ = ∫ t, (∫ s : UnitAddTorus (Fin n), α t * (G (colGL j ((M : ℝ) • liftT s) * (y * ι t)) *
          chi j ((M : ℝ) • liftT s))) ∂μ :=
          integral_integral_swap (integrable_avg_prod hG hι hα hαc M j y)
      _ = _ := by
          congr 1
          funext t
          exact integral_const_mul _ _

theorem whit_avgR {b : AdelicGL n → ℂ} (hb : WhitOK b) (hι : Continuous ι) (hα : Continuous α)
    (hαc : HasCompactSupport α) (y : GL (Fin n) ℝ) (x : GL (Fin n) FiniteAdeles) :
    whit (avgR μ ι α b) (y, x) = ∫ t, α t * whit b (y * ι t, x) ∂μ := by
  obtain ⟨M, hM, hP⟩ := perR_of hb x
  have hP' : PerR M (fun z => avgR μ ι α b (z, x)) := fun j k z => by
    show ∫ t, α t * b (colGL j ((M : ℝ) • intV k) * z * ι t, x) ∂μ = ∫ t, α t * b (z * ι t, x) ∂μ
    congr 1
    funext t
    rw [mul_assoc]
    exact congrArg (α t * ·) (hP j k (z * ι t))
  rw [whit_eq (g := (y, x)) (continuous_avgR_one hι hα hαc hb.cont x) hM hP']
  have e : ∀ t, whit b (y * ι t, x) = whitR M (fun z => b (z, x)) (y * ι t) := fun t =>
    whit_eq (g := (y * ι t, x)) (hb.cont x) hM hP
  simp only [e]
  exact congrFun (stage_avgR M hι hα hαc (hb.cont x) n) y

end Avg

section Cls

variable {m : ℕ}

theorem CutAt.avgR {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [SFinite μ] {ι : X → GL (Fin (m + 1)) ℝ}
    {α : X → ℂ} (hι : Continuous ι) (hα : Continuous α) (hαc : HasCompactSupport α)
    {v : Place} {J : ℕ} {b : AdelicGL (m + 1) → ℂ} (hb : WhitOK b) (hC : CutAt v J b) :
    CutAt v J (avgR μ ι α b) := by
  refine ⟨fun g hg h hne => ?_, fun g hg h k hk => ?_⟩
  · rw [whit_avgR hb hι hα hαc] at hne
    by_contra hN
    apply hne
    have h0 : ∀ t, whit b (g.1 * ι t, g.2 * liftGL v (ofP v (emb h))) = 0 := fun t => by
      by_contra h1
      exact hN (hC.1 (g.1 * ι t, g.2) hg h h1)
    simp only [h0, mul_zero, integral_zero]
  · rw [whit_avgR hb hι hα hαc, whit_avgR hb hι hα hαc]
    congr 1
    funext t
    rw [hC.2 (g.1 * ι t, g.2) hg h k hk]

structure BadCls (S : Finset Place) (L J : Place → ℕ) (b : AdelicGL (m + 1) → ℂ) : Prop where
  whitOK : WhitOK b
  cut : ∀ v ∈ S, CutAt v (J v) b
  inv : ∀ v ∈ S, ∀ k ∈ congr (p := pr v) (m + 1) (L v), rightFinite (liftGL v (ofP v k)) b = b
  kinv : ∀ v ∉ S, KInv v b

variable {S : Finset Place} {L J : Place → ℕ}

theorem rightFinite_inv_add {b c : AdelicGL (m + 1) → ℂ} {h : GL (Fin (m + 1)) FiniteAdeles}
    (hb : rightFinite h b = b) (hc : rightFinite h c = c) : rightFinite h (b + c) = b + c := by
  funext x
  have e1 := congrFun hb x
  have e2 := congrFun hc x
  simp only [rightFinite, Pi.add_apply] at *
  rw [e1, e2]

theorem rightFinite_inv_smul {b : AdelicGL (m + 1) → ℂ} {h : GL (Fin (m + 1)) FiniteAdeles}
    (hb : rightFinite h b = b) (a : ℂ) : rightFinite h (a • b) = a • b := by
  funext x
  have e1 := congrFun hb x
  simp only [rightFinite, Pi.smul_apply] at *
  rw [e1]

theorem BadCls.add {b c : AdelicGL (m + 1) → ℂ} (hb : BadCls S L J b) (hc : BadCls S L J c) :
    BadCls S L J (b + c) where
  whitOK := hb.whitOK.add hc.whitOK
  cut v hv := CutAt.add hb.whitOK hc.whitOK (hb.cut v hv) (hc.cut v hv)
  inv v hv k hk := rightFinite_inv_add (hb.inv v hv k hk) (hc.inv v hv k hk)
  kinv v hv κ hκ := rightFinite_inv_add (hb.kinv v hv κ hκ) (hc.kinv v hv κ hκ)

theorem BadCls.smul {b : AdelicGL (m + 1) → ℂ} (hb : BadCls S L J b) (a : ℂ) :
    BadCls S L J (a • b) where
  whitOK := hb.whitOK.smul a
  cut v hv := CutAt.smul hb.whitOK (hb.cut v hv) a
  inv v hv k hk := rightFinite_inv_smul (hb.inv v hv k hk) a
  kinv v hv κ hκ := rightFinite_inv_smul (hb.kinv v hv κ hκ) a

theorem BadCls.zero : BadCls S L J (0 : AdelicGL (m + 1) → ℂ) where
  whitOK := WhitOK.zero
  cut v _ := CutAt.zero v (J v)
  inv _ _ _ _ := rfl
  kinv _ _ _ _ := rfl

theorem BadCls.rightReal {b : AdelicGL (m + 1) → ℂ} (hb : BadCls S L J b) (g : GL (Fin (m + 1)) ℝ) :
    BadCls S L J (Selberg.rightReal g b) where
  whitOK := hb.whitOK.rightReal g
  cut v hv := CutAt.rightReal hb.whitOK (hb.cut v hv) g
  inv v hv k hk := funext fun x => congrFun (hb.inv v hv k hk) (x.1 * g, x.2)
  kinv v hv κ hκ := funext fun x => congrFun (hb.kinv v hv κ hκ) (x.1 * g, x.2)

theorem BadCls.lieDeriv {b : AdelicGL (m + 1) → ℂ} (hb : BadCls S L J b) (hs : RealSmooth b)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : BadCls S L J (Selberg.lieDeriv X b) where
  whitOK := Arch.KirLie.whitOK_lieDeriv hs hb.whitOK X
  cut v hv := CutAt.lieDeriv hs hb.whitOK (hb.cut v hv) X
  inv v hv k hk := by rw [← lieDeriv_rightFinite, hb.inv v hv k hk]
  kinv v hv κ hκ := by rw [← lieDeriv_rightFinite, hb.kinv v hv κ hκ]

theorem BadCls.avgR {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [SFinite μ] {ι : X → GL (Fin (m + 1)) ℝ}
    {α : X → ℂ} (hι : Continuous ι) (hα : Continuous α) (hαc : HasCompactSupport α)
    {b : AdelicGL (m + 1) → ℂ} (hb : BadCls S L J b) : BadCls S L J (avgR μ ι α b) where
  whitOK := hb.whitOK.avgR hι hα hαc
  cut v hv := CutAt.avgR hι hα hαc hb.whitOK (hb.cut v hv)
  inv v hv k hk := avgR_inv (hb.inv v hv k hk)
  kinv v hv κ hκ := avgR_inv (hb.kinv v hv κ hκ)

theorem gardF_eq_avgR (α : GL (Fin (m + 1)) ℝ → ℂ) (b : AdelicGL (m + 1) → ℂ) :
    gardF α b = avgR (haarR (m + 1)) (fun g => g) α b := by
  funext x
  show ∫ g, α g * b (x * ((g, 1) : AdelicGL (m + 1))) ∂haarR (m + 1) =
    ∫ g, α g * b (x.1 * g, x.2) ∂haarR (m + 1)
  congr 1
  funext g
  rw [show x * ((g, 1) : AdelicGL (m + 1)) = (x.1 * g, x.2) from Prod.ext rfl (mul_one _)]

theorem BadCls.gardF {α : GL (Fin (m + 1)) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α)
    {b : AdelicGL (m + 1) → ℂ} (hb : BadCls S L J b) : BadCls S L J (gardF α b) := by
  rw [gardF_eq_avgR]
  exact hb.avgR continuous_id hα hαc

theorem badCls_archSpan {V W' : Submodule ℂ (AdelicGL (m + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    {φ : AdelicGL (m + 1) → ℂ} (hφV : φ ∈ V) (hφ : BadCls S L J φ) :
    ∀ ψ ∈ ArchSpan φ, ψ ∈ V ∧ BadCls S L J ψ := by
  let U : Submodule ℂ (AdelicGL (m + 1) → ℂ) :=
    { carrier := {Z | Z ∈ V ∧ BadCls S L J Z}
      add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, ha.2.add hb.2⟩
      zero_mem' := ⟨V.zero_mem, BadCls.zero⟩
      smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1, ha.2.smul c⟩ }
  have hle : ArchSpan φ ≤ U := archSpan_le (U := U) ⟨hφV, hφ⟩
    (fun ψ hψ X => ⟨hVW.2.1.2.2 ψ hψ.1 X, hψ.2.lieDeriv (hVW.1 ψ hψ.1).realSmooth X⟩)
    (fun ψ hψ k hk => ⟨hVW.2.1.2.1 ψ hψ.1 k hk, hψ.2.rightReal k⟩)
  exact fun ψ hψ => hle hψ

theorem badCls_trSpan {V W' : Submodule ℂ (AdelicGL (m + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    {φ : AdelicGL (m + 1) → ℂ} (hφV : φ ∈ V) (hφ : BadCls S L J φ) :
    ∀ ψ ∈ TrSpan φ, BadCls S L J ψ := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, a, ha, rfl⟩ := hx
    exact ((badCls_archSpan hVW hφV hφ a ha).2).rightReal g
  | zero => exact BadCls.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

end Cls

section Pair

variable {r : ℕ}

theorem hBS_of_cls {N : ℕ} {S : Finset Place} (hSN : ∀ v, pr v < N → v ∈ S) {L J : Place → ℕ}
    (hJ : ∀ v ∈ S, 1 ≤ J v) (hJL : ∀ v ∈ S, J v ≤ L v) {a b : AdelicGL (r + 1) → ℂ}
    (ha : BadCls S L J a) (hb : BadCls S L J b) (Φs : 𝓢(Eisenstein.Euc (r + 1), ℂ)) (σ : ℝ) :
    ∑' x : JPSS.SPos (r + 1) N, boxT a b Φs (finSBS S L) σ x.1 =
      CSof (r := r) S L J * Arch.iwInt (r + 1) (fun y => psiW a b Φs (finSBS S L) (y, 1)) σ :=
  hS_of_rloc ha.whitOK hb.whitOK S hSN L J
    (fun v hv => rloc_pair ha.whitOK hb.whitOK v (hJ v hv) (hJL v hv) (ha.cut v hv) (hb.cut v hv)
      (ha.inv v hv) (hb.inv v hv)) ha.kinv hb.kinv Φs σ

theorem g1_cls {a b : AdelicGL (r + 1) → ℂ} (hca : IsCuspForm a) (hcb : IsCuspForm b) {τ : ℝ}
    (hτa : UnitCentral τ a) (hτb : UnitCentral τ b)
    (hAa : RSGlobal.Admissible (rsMeasure (r + 1)) fun g => a g * conj (a g))
    (hAb : RSGlobal.Admissible (rsMeasure (r + 1)) fun g => b g * conj (b g))
    {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hEa : ∀ v : Place, N ≤ pr v → ExactAt a (pr v) (β (pr v)))
    (hEb : ∀ v : Place, N ≤ pr v → ExactAt b (pr v) (β (pr v)))
    (hdβ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    {L J : Place → ℕ} (hJ : ∀ v ∈ JPSS.smallS N, 1 ≤ J v)
    (hJL : ∀ v ∈ JPSS.smallS N, J v ≤ L v) (ha : BadCls (JPSS.smallS N) L J a)
    (hb : BadCls (JPSS.smallS N) L J b)
    {Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ)} (hΦ : ∀ x, 0 ≤ Φ x) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : primesFrom N => rankinFactor (sysOf β) (sysOf β) p σ)
        (∏' p : primesFrom N, rankinFactor (sysOf β) (sysOf β) p σ) ∧
    RSGlobal.rsInt (rsMeasure (r + 1)) (fun g => a g * conj (b g)) Φ
        (finSBS (JPSS.smallS N) L) σ =
      (∏' p : primesFrom N, rankinFactor (sysOf β) (sysOf β) p σ) *
        CSof (r := r) (JPSS.smallS N) L J *
          Arch.rsArch r σ (fun y => whit a (y, 1)) (fun y => whit b (y, 1)) Φ :=
  g1_pair ha.whitOK hb.whitOK hca hcb hτa hτb hAa hAb hEa hEb hdβ L J
    (fun v hv => rloc_pair ha.whitOK hb.whitOK v (hJ v hv) (hJL v hv) (ha.cut v hv) (hb.cut v hv)
      (ha.inv v hv) (hb.inv v hv)) hΦ hσ

end Pair

end Selberg.Automorphic.RS
