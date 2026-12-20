module

public import SelbergOrthogonality.Automorphic.Arch.WhitL2Mul
public import SelbergOrthogonality.Automorphic.RS.C1Global
public import SelbergOrthogonality.Automorphic.RS.WhitCut
public import SelbergOrthogonality.Automorphic.RS.KirHilb
public import SelbergOrthogonality.Automorphic.RS.KirT

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped SchwartzMap ComplexOrder ENNReal ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.Measure Selberg.Automorphic.Cusp Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce IsDedekindDomain Rat.HeightOneSpectrum

section Pair

variable {m : ℕ}

theorem vecW_mul_inv {Z : AdelicGL (m + 1) → ℂ} (v : Place) {L : ℕ}
    (hU : ∀ k ∈ congr (p := pr v) (m + 1) L, rightFinite (liftGL v (ofP v k)) Z = Z) :
    ∀ h, ∀ k ∈ congr (p := pr v) (m + 1) L, vecW Z v (h * k) = vecW Z v h := by
  intro h k hk
  funext x
  show whit Z (x.1.1, x.1.2 * liftGL v (ofP v (h * k))) = whit Z (x.1.1, x.1.2 * liftGL v (ofP v h))
  have e := whit_rightFinite Z (liftGL v (ofP v k)) (x.1.1, x.1.2 * liftGL v (ofP v h))
  rw [hU k hk] at e
  rw [map_mul, map_mul, ← mul_assoc]
  exact e.symm

theorem vecW_emb_inv {Z : AdelicGL (m + 1) → ℂ} {v : Place} {J : ℕ} (hC : CutAt v J Z) :
    ∀ h, ∀ k ∈ congr (p := pr v) m J, vecW Z v (emb (h * k)) = vecW Z v (emb h) :=
  fun h k hk => funext fun x => hC.2 x.1 x.2 h k hk

theorem vecW_emb_supp {Z : AdelicGL (m + 1) → ℂ} {v : Place} {J : ℕ} (hC : CutAt v J Z) :
    ∀ h, vecW Z v (emb h) ≠ 0 → h ∈ NK m J := by
  intro h hne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  exact hC.1 x.1 x.2 h hx

theorem rloc_pair {Z Z' : AdelicGL (m + 1) → ℂ} (hZ : WhitOK Z) (hZ' : WhitOK Z') (v : Place)
    {J L : ℕ} (hJ : 1 ≤ J) (hJL : J ≤ L) (hC : CutAt v J Z) (hC' : CutAt v J Z')
    (hU : ∀ k ∈ congr (p := pr v) (m + 1) L, rightFinite (liftGL v (ofP v k)) Z = Z)
    (hU' : ∀ k ∈ congr (p := pr v) (m + 1) L, rightFinite (liftGL v (ofP v k)) Z' = Z') :
    RLoc v L J Z Z' := by
  set W := vecW Z v
  set W' : GL (Fin (m + 1)) ℚ_[pr v] → Gp (m + 1) v → ℂ := fun h g => conj (vecW Z' v h g)
    with hW'def
  have key := pair_equal' (mul_negChar (stdChar (pr v))) (outerB (Gp (m + 1) v) (Gp (m + 1) v))
    hJ hJL (W := W) (W' := W') (fun u h hu => vecW_unip hZ v u h hu)
    (fun u h hu => funext fun g => by
      simp only [W', Pi.smul_apply, smul_eq_mul]
      rw [show vecW Z' v (u * h) = psiN (stdChar (pr v))
          (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v]) • vecW Z' v h from
          vecW_unip hZ' v u h hu, Pi.smul_apply, smul_eq_mul, map_mul, psiN_negChar])
    (vecW_mul_inv v hU)
    (fun h k hk => funext fun g => by simp only [W', vecW_mul_inv v hU' h k hk])
    (vecW_emb_inv hC)
    (fun h k hk => funext fun g => by simp only [W', vecW_emb_inv hC' h k hk])
    (vecW_emb_supp hC)
  intro g g' hg hg' h hh
  have e := congrFun (congrFun key h) (⟨g, hg⟩, ⟨g', hg'⟩)
  rw [Set.indicator_of_mem (show h ∈ {h : GL (Fin (m + 1)) ℚ_[pr v] |
    InLoc L (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v])} from hh)] at e
  simp only [outerB, LinearMap.mk₂_apply, W'] at e
  rw [whit_vec v g, whit_vec v g']
  change W h ⟨g, hg⟩ * conj (vecW Z' v h ⟨g', hg'⟩) =
    (NK (m + 1) J).indicator (fun _ => W 1 ⟨g, hg⟩ * conj (vecW Z' v 1 ⟨g', hg'⟩)) h
  rw [e]
  by_cases hN : h ∈ NK (m + 1) J
  · rw [Set.indicator_of_mem (show h ∈ {h : GL (Fin (m + 1)) ℚ_[pr v] |
      InLoc L (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v])} ∩ NK (m + 1) J from
        ⟨hh, hN⟩), Set.indicator_of_mem hN]
  · rw [Set.indicator_of_notMem (show h ∉ {h : GL (Fin (m + 1)) ℚ_[pr v] |
      InLoc L (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v])} ∩ NK (m + 1) J from
        fun H => hN H.2), Set.indicator_of_notMem hN, Pi.zero_apply]

end Pair

section G1

variable {r : ℕ}

def sysOf (β : ℕ → Fin (r + 1) → ℂ) : ParameterSystem := fun p => Finset.univ.val.map (β p)

theorem g1_pair {a b : AdelicGL (r + 1) → ℂ} (ha : WhitOK a) (hb : WhitOK b) (hca : IsCuspForm a)
    (hcb : IsCuspForm b) {τ : ℝ} (hτa : UnitCentral τ a) (hτb : UnitCentral τ b)
    (hAa : RSGlobal.Admissible (rsMeasure (r + 1)) fun g => a g * conj (a g))
    (hAb : RSGlobal.Admissible (rsMeasure (r + 1)) fun g => b g * conj (b g))
    {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hEa : ∀ v : Place, N ≤ pr v → ExactAt a (pr v) (β (pr v)))
    (hEb : ∀ v : Place, N ≤ pr v → ExactAt b (pr v) (β (pr v)))
    (hdβ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (L J : Place → ℕ) (hP : ∀ v ∈ JPSS.smallS N, RLoc v (L v) (J v) a b)
    {Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ)} (hΦ : ∀ x, 0 ≤ Φ x) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : primesFrom N => rankinFactor (sysOf β) (sysOf β) p σ)
        (∏' p : primesFrom N, rankinFactor (sysOf β) (sysOf β) p σ) ∧
    RSGlobal.rsInt (rsMeasure (r + 1)) (fun g => a g * conj (b g)) Φ
        (finSBS (JPSS.smallS N) L) σ =
      (∏' p : primesFrom N, rankinFactor (sysOf β) (sysOf β) p σ) *
        CSof (r := r) (JPSS.smallS N) L J *
          Arch.rsArch r σ (fun y => whit a (y, 1)) (fun y => whit b (y, 1)) Φ := by
  set S := JPSS.smallS N
  have hSN : ∀ v, pr v < N → v ∈ S := fun v hv => JPSS.mem_smallS.mpr hv
  have hnS : ∀ v ∉ S, N ≤ pr v := fun v hv => by
    by_contra h
    exact hv (JPSS.mem_smallS.mpr (by omega))
  have hKa : ∀ v ∉ S, KInv v a := fun v hv => ((hEa v (hnS v hv)) v (asIdeal_eq_span_pr v)).1
  have hKb : ∀ v ∉ S, KInv v b := fun v hv => ((hEb v (hnS v hv)) v (asIdeal_eq_span_pr v)).1
  have hgood : ∀ v : Place, N ≤ pr v → GoodPhi (finSBS (r := r) S L) v := fun v hv =>
    finSBS_good L fun h => by
      have := JPSS.mem_smallS.mp h
      omega
  have h1 := rsInt_eq_tsum_boxT hΦ (finSBS_nonneg S L) hσ ha hb hca hcb hτa hτb hAa hAb
  have hshift : ((σ : ℂ) + ((τ - τ : ℝ) : ℂ) * Complex.I / ((r + 1 : ℕ) : ℂ)) = σ := by simp
  rw [hshift] at h1
  have hβ := hβ_strict (hβ_of_diag N β hdβ) hσ
  obtain ⟨h2a, h2b⟩ := boxT_hsplit ha hb (Φ := Φ) (Φf := finSBS S L) (sysOf β) (sysOf β) N σ β β
    hEa hEb hgood (fun p _ => rfl) (fun p _ => rfl) hβ hβ h1.1 (hdβ σ hσ) (hdβ σ hσ)
  have h3 := hS_of_rloc ha hb S hSN L J hP hKa hKb Φ σ
  have h4 : Arch.iwInt (r + 1) (fun y => psiW a b Φ (finSBS S L) (y, 1)) σ =
      Arch.rsArch r σ (fun y => whit a (y, 1)) (fun y => whit b (y, 1)) Φ := by
    rw [iwInt_psiW, finPart_finSBS_one, norm_one, Complex.ofReal_one, one_mul,
      iwInt_norm_eq_rsArch _ _ hΦ]
  refine ⟨h2a, ?_⟩
  rw [h1.2, h2b, h3, h4, mul_assoc]

end G1

section Conv

variable {m : ℕ}

theorem archF_real (W : GL (Fin (m + 1 + 1)) ℝ → ℂ) {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℂ}
    {Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦ : ∀ x, Φ x = Φr x) (σ : ℝ)
    (p : (Fin (m + 1 + 1) → ℝ) × Ksub (m + 1 + 1)) :
    archF W Φ σ p = ((‖W (Arch.iwPt p)‖ ^ 2 * Φr (Arch.lastRowE (Arch.iwPt p)) *
      Real.exp (σ * ∑ i, p.1 i - Arch.rhoB p.1) : ℝ) : ℂ) := by
  rw [archF, Complex.mul_conj, Complex.normSq_eq_norm_sq, hΦ,
    show (σ : ℂ) * ((∑ i, p.1 i : ℝ) : ℂ) - ((Arch.rhoB p.1 : ℝ) : ℂ) =
      ((σ * ∑ i, p.1 i - Arch.rhoB p.1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  push_cast
  ring

theorem AI_eq_lint (W : GL (Fin (m + 1 + 1)) ℝ → ℂ) {Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ}
    (hΦr : ∀ x, 0 ≤ Φr x) (σ : ℝ) :
    Arch.WhitL2.AI σ W Φr = ∫⁻ p, ENNReal.ofReal (‖W (Arch.iwPt p)‖ ^ 2 *
      Φr (Arch.lastRowE (Arch.iwPt p)) * Real.exp (σ * ∑ i, p.1 i - Arch.rhoB p.1))
        ∂Arch.iwMeas (m + 1 + 1) := by
  unfold Arch.WhitL2.AI
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_mul (by have := hΦr (Arch.lastRowE (Arch.iwPt p)); positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  ring

theorem rsArch_eq_AI {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hWc : Continuous W)
    {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℂ} {Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ}
    (hΦ : ∀ x, Φ x = Φr x) (hΦrc : Continuous Φr) (hΦr : ∀ x, 0 ≤ Φr x) (σ : ℝ) :
    Arch.rsArch (m + 1) σ W W Φ = ((Arch.WhitL2.AI σ W Φr).toReal : ℂ) := by
  rw [rsArch_eq_archF]
  simp_rw [archF_real W hΦ σ]
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p => by have := hΦr (Arch.lastRowE (Arch.iwPt p)); positivity),
    AI_eq_lint W hΦr σ]
  refine Continuous.aestronglyMeasurable ?_
  exact (((hWc.comp (Arch.continuous_iwPt _)).norm.pow 2).mul
    (hΦrc.comp (continuous_lastRowE.comp (Arch.continuous_iwPt _)))).mul
    (Real.continuous_exp.comp ((continuous_const.mul (Arch.continuous_sumY _)).sub
      ((Arch.continuous_rhoB _).comp continuous_fst)))

theorem AI_lt_top_of {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℂ}
    {Φr : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦ : ∀ x, Φ x = Φr x) (hΦr : ∀ x, 0 ≤ Φr x)
    {σ : ℝ} (hint : Integrable (archF W Φ σ) (Arch.iwMeas (m + 1 + 1))) :
    Arch.WhitL2.AI σ W Φr < ⊤ := by
  rw [AI_eq_lint W hΦr σ]
  have h := hint.2
  unfold HasFiniteIntegral at h
  convert h using 1
  refine lintegral_congr fun p => ?_
  rw [archF_real W hΦ σ, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (by have := hΦr (Arch.lastRowE (Arch.iwPt p)); positivity)]

end Conv

section Final

variable {m : ℕ}

theorem c1_of_iface {V W' : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hc : ∀ ψ ∈ V, IsCuspForm ψ) {ψ : AdelicGL (m + 1 + 1) → ℂ} {τ : ℝ}
    {T : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)} (hTV : T ≤ V)
    (hTL : ∀ Z ∈ T, ∀ X, lieDeriv X Z ∈ T) (hcen : ∀ Z ∈ T, UnitCentral τ Z)
    {φ' : AdelicGL (m + 1 + 1) → ℂ} (hφ'T : φ' ∈ T) (hφ' : ∀ y, whit φ' (y, 1) = whit ψ (y, 1))
    {Φf : Eisenstein.FinSB (m + 1 + 1)} (hfm : Eisenstein.finMass Φf 1 ≠ 0) {L : ℝ → ℝ}
    (hLpos : ∀ σ : ℝ, 1 < σ → 0 < L σ)
    (hrel : ∀ Z ∈ T, ∀ Φ : 𝓢(Eisenstein.Euc (m + 1 + 1), ℂ), (∀ x, 0 ≤ Φ x) → ∀ σ : ℝ, 1 < σ →
      Integrable (archF (fun y => whit Z (y, 1)) Φ σ) (Arch.iwMeas (m + 1 + 1)) ∧
      RSGlobal.rsInt (rsMeasure (m + 1 + 1)) (fun g => Z g * conj (Z g)) Φ Φf σ =
        (L σ : ℂ) * Arch.rsArch (m + 1) σ (fun y => whit Z (y, 1)) (fun y => whit Z (y, 1)) Φ) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ‖whit ψ (Arch.blkGL (m + 1) 1 (Arch.iwPt p), 1)‖ ^ 2 * Real.exp (-Arch.rhoB p.1))
      (Arch.iwMeas (m + 1)) := by
  refine Arch.WhitL2.whitL2_mul_of hVW hc (gf := 1) (τ := τ)
    { T := T, le := hTV, lie := hTL, φ' := φ', mem := hφ'T, eq := hφ', cen := hcen, Φf := Φf,
      fm := hfm, L := L, Lpos := hLpos, rel := ?_ }
  intro Z hZ Φ Φr hΦ hΦr σ hσ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => by
    rw [hΦ]
    exact Complex.zero_le_real.mpr (hΦr x)
  have hΦrc : Continuous Φr := by
    have : Φr = fun x => (Φ x).re := funext fun x => by rw [hΦ, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp Φ.continuous
  obtain ⟨hint, heq⟩ := hrel Z hZ Φ hΦ0 σ hσ
  have hWc : Continuous fun y => whit Z (y, 1) :=
    Arch.WhitL2.continuous_whit_one (hVW.1 Z (hTV hZ)).whitOK
  refine ⟨AI_lt_top_of hΦ hΦr hint, ?_⟩
  rw [heq, rsArch_eq_AI hWc hΦ hΦrc hΦr σ]

theorem exactAt_archSpan {V W' : Submodule ℂ (AdelicGL (m + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    {φ : AdelicGL (m + 1) → ℂ} (hφ : φ ∈ V) {N : ℕ} {β : ℕ → Fin (m + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) {Z : AdelicGL (m + 1) → ℂ}
    (hZ : Z ∈ ArchSpan φ) : ∀ v : Place, N ≤ pr v → ExactAt Z (pr v) (β (pr v)) := by
  let U : Submodule ℂ (AdelicGL (m + 1) → ℂ) :=
    { carrier := {Z | Z ∈ V ∧ ∀ v : Place, N ≤ pr v → ExactAt Z (pr v) (β (pr v))}
      add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, fun v hv => ExactAt.add (ha.2 v hv) (hb.2 v hv)⟩
      zero_mem' := ⟨V.zero_mem, fun _ _ => ExactAt.zero⟩
      smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1, fun v hv => ExactAt.smul (ha.2 v hv) c⟩ }
  have hle : ArchSpan φ ≤ U := archSpan_le (U := U) ⟨hφ, hE⟩
    (fun ψ hψ X => ⟨hVW.2.1.2.2 ψ hψ.1 X,
      fun v hv => exactAt_lieDeriv (hVW.1 ψ hψ.1).realSmooth (hψ.2 v hv) X⟩)
    (fun ψ hψ k hk => ⟨hVW.2.1.2.1 ψ hψ.1 k hk, fun v hv => exactAt_rightReal (hψ.2 v hv) k⟩)
  exact (hle hZ).2

end Final

section MemLp

variable {r : ℕ}

theorem memLp_kirF_of {ψ : AdelicGL (r + 2) → ℂ} (hW : WhitOK ψ)
    (h : Integrable (fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) =>
      ‖whit ψ (Arch.blkGL (r + 1) 1 (Arch.iwPt p), 1)‖ ^ 2 * Real.exp (-Arch.rhoB p.1))
      (Arch.iwMeas (r + 1))) :
    MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r) := by
  have hc : Continuous fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) => kirF ψ (Arch.iwPt p) :=
    (Arch.WhitL2.continuous_whit_one hW).comp
      ((Arch.continuous_blkGL (r + 1) 1).comp (Arch.continuous_iwPt _))
  have hm : Measurable fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) =>
      ENNReal.ofReal (Real.exp (-Arch.rhoB p.1)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
      ((Arch.continuous_rhoB _).comp continuous_fst).neg).measurable)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, Arch.μK,
    integrable_withDensity_iff hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

end MemLp

section Exact

theorem isStable_ucSub {n : ℕ} {V W' : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W')
    (τ : ℝ) : IsStable (ucSub V τ) :=
  ⟨fun _ h g => ⟨hVW.2.1.1 _ h.1 g, h.2.rightFinite g⟩,
    fun _ h k hk => ⟨hVW.2.1.2.1 _ h.1 k hk, h.2.rightReal k⟩,
    fun _ h X => ⟨hVW.2.1.2.2 _ h.1 X, h.2.lieDeriv X⟩⟩

variable {m : ℕ}

theorem c1_exact {V W' : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hc : ∀ ψ ∈ V, IsCuspForm ψ) {ψ : AdelicGL (m + 1 + 1) → ℂ} (hψ : ψ ∈ V) {τ : ℝ}
    (hτ : UnitCentral τ ψ) {N : ℕ} {β : ℕ → Fin (m + 1 + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v))) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ‖whit ψ (Arch.blkGL (m + 1) 1 (Arch.iwPt p), 1)‖ ^ 2 * Real.exp (-Arch.rhoB p.1))
      (Arch.iwMeas (m + 1)) := by
  obtain ⟨T, hTV, hTQ, hTL, -, ⟨φ', hφ'T, hφ'⟩, Φf, hfm, L, hLpos, hrel⟩ :=
    c1_local_iface (r := m + 1) hVW (by omega) hc hψ hτ hE
  have hTU := hTQ (ucSub V τ) (isStable_ucSub hVW τ) ⟨hψ, hτ⟩
  exact c1_of_iface hVW hc hTV hTL (fun Z hZ => (hTU hZ).2) hφ'T hφ' hfm hLpos hrel

theorem c1_exact' {r : ℕ} (hr : 1 ≤ r) {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)}
    (hVW : IsAutomorphicRep V W') (hc : ∀ ψ ∈ V, IsCuspForm ψ) {ψ : AdelicGL (r + 1) → ℂ}
    (hψ : ψ ∈ V) {τ : ℝ} (hτ : UnitCentral τ ψ) {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v))) :
    Integrable (fun p : (Fin r → ℝ) × Ksub r =>
      ‖whit ψ (Arch.blkGL r 1 (Arch.iwPt p), 1)‖ ^ 2 * Real.exp (-Arch.rhoB p.1))
      (Arch.iwMeas r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  exact c1_exact hVW hc hψ hτ hE

theorem c1_archSpan {V W' : Submodule ℂ (AdelicGL (m + 1 + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hc : ∀ ψ ∈ V, IsCuspForm ψ) {φ : AdelicGL (m + 1 + 1) → ℂ} (hφ : φ ∈ V) {τ : ℝ}
    (hτ : UnitCentral τ φ) {N : ℕ} {β : ℕ → Fin (m + 1 + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) {Z : AdelicGL (m + 1 + 1) → ℂ}
    (hZ : Z ∈ ArchSpan φ) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ‖whit Z (Arch.blkGL (m + 1) 1 (Arch.iwPt p), 1)‖ ^ 2 * Real.exp (-Arch.rhoB p.1))
      (Arch.iwMeas (m + 1)) := by
  have hU := archSpan_le_ucSub hVW hφ hτ hZ
  exact c1_exact hVW hc hU.1 hU.2 (exactAt_archSpan hVW hφ hE hZ)

theorem memLp_kirF_archSpan {r : ℕ} {V W' : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    (hVW : IsAutomorphicRep V W') (hc : ∀ ψ ∈ V, IsCuspForm ψ) {φ : AdelicGL (r + 2) → ℂ}
    (hφ : φ ∈ V) {τ : ℝ} (hτ : UnitCentral τ φ) {N : ℕ} {β : ℕ → Fin (r + 2) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) :
    ∀ ψ ∈ ArchSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r) := fun ψ hψ =>
  memLp_kirF_of (hVW.1 ψ (archSpan_le_ucSub hVW hφ hτ hψ).1).whitOK
    (c1_archSpan (m := r) hVW hc hφ hτ hE hψ)

end Exact

section LogPole

variable {r : ℕ}

theorem c1_logPole_exact {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ r + 1) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {φ : AdelicGL (r + 1) → ℂ} (hφ : φ ∈ V)
    (hφ0 : φ ≠ 0) {β : ℕ → Fin (r + 1) → ℂ} (hU : UnfoldClass β φ) {τ : ℝ}
    (hτ : UnitCentral τ φ) :
    ∀ᶠ N in atTop,
      LogPole (fun p => Finset.univ.val.map (β p)) (fun p => Finset.univ.val.map (β p)) N 1 :=
  c1_logPole hVW hn hc hφ hφ0 hU hτ fun _ _ hψ hτψ hE => c1_exact' (by omega) hVW hc hψ hτψ hE

end LogPole

end Selberg.Automorphic.RS
