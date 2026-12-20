module

public import SelbergOrthogonality.Automorphic.Measure.Unfold
public import SelbergOrthogonality.Automorphic.Measure.Decomp

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Topology ENNReal Function
open scoped Pointwise

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

abbrev ratR (n : ℕ) : GL (Fin n) ℚ →* GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

theorem smul_mk (γ : GL (Fin n) ℚ) (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    γ • ((y, h) : AdelicGL n) = (ratR n γ * y, ratGL n γ * h) := rfl

theorem mem_fundA_mul {y : GL (Fin n) ℝ} {h k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    ((y, h * k) : AdelicGL n) ∈ fundA n ↔ (y, h) ∈ fundA n := by
  simp only [fundA, mem_prod, SetLike.mem_coe, (Kf n).mul_mem_cancel_right hk]

theorem mem_fundH_mul (H : Subgroup (GL (Fin n) ℚ)) {y : GL (Fin n) ℝ}
    {h k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    ((y, h * k) : AdelicGL n) ∈ fundH H ↔ (y, h) ∈ fundH H := by
  simp only [fundH, mem_iUnion, mem_smul_set_iff_inv_smul_mem, smul_mk, ← mul_assoc,
    mem_fundA_mul hk]

theorem scal_mem_fundH_iff (H : Subgroup (GL (Fin n) ℚ)) {t : ℝ} (ht : 0 < t)
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    ((scal t y, h) : AdelicGL n) ∈ fundH H ↔ (y, h) ∈ fundH H := by
  simp only [fundH, mem_iUnion, mem_smul_set_iff_inv_smul_mem, smul_mk, ← scal_mul_left, fundA,
    mem_prod, scal_mem_fund_iff ht]

theorem lintegral_fundH_haarA (hn : 0 < n) (H : Subgroup (GL (Fin n) ℚ))
    {F : AdelicGL n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in fundH H, F x ∂haarA n =
      ∫⁻ g in fundH H, ∫⁻ t in Ioi 0, F (scal t g.1, g.2) * ENNReal.ofReal t⁻¹ ∂volume ∂haar1 n := by
  rw [← lintegral_indicator (measurableSet_fundH H), ← lintegral_indicator (measurableSet_fundH H),
    lintegral_haarA' hn (hF.indicator (measurableSet_fundH H))]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ fundH H
  · rw [indicator_of_mem hg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [indicator_of_mem ((scal_mem_fundH_iff H ht g.1 g.2).mpr hg)]
  · rw [indicator_of_notMem hg]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans (lintegral_zero)
    rw [indicator_of_notMem (fun h => hg ((scal_mem_fundH_iff H ht g.1 g.2).mp h)), zero_mul]

theorem countable_quot {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U₀ : Set (GL (Fin n) FiniteAdeles))) :
    Countable (GL (Fin n) FiniteAdeles ⧸ U₀) := by
  have := QuotientGroup.discreteTopology hU
  have h := (isSigmaCompact_univ.isLindelof.image
    (QuotientGroup.continuous_mk (N := U₀))).countable_of_discrete
  rw [image_univ_of_surjective QuotientGroup.mk_surjective] at h
  exact countable_univ_iff.mp h

theorem out_mem_iff {U₀ : Subgroup (GL (Fin n) FiniteAdeles)} (h : GL (Fin n) FiniteAdeles) :
    h⁻¹ * (h : GL (Fin n) FiniteAdeles ⧸ U₀).out ∈ U₀ := by
  have := QuotientGroup.mk_out_eq_mul U₀ h
  obtain ⟨u, hu⟩ := this
  rw [hu, ← mul_assoc, inv_mul_cancel, one_mul]
  exact u.2

theorem lintegral_haarF_eq_tsum {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U₀ : Set (GL (Fin n) FiniteAdeles))) {φ : GL (Fin n) FiniteAdeles → ℝ≥0∞}
    (hφ : ∀ h, ∀ u ∈ U₀, φ (h * u) = φ h) :
    ∫⁻ h, φ h ∂haarF n = haarF n U₀ * ∑' c : GL (Fin n) FiniteAdeles ⧸ U₀, φ c.out := by
  have := countable_quot hU
  set S : GL (Fin n) FiniteAdeles ⧸ U₀ → Set (GL (Fin n) FiniteAdeles) :=
    fun c => (fun x => c.out⁻¹ * x) ⁻¹' (U₀ : Set (GL (Fin n) FiniteAdeles))
  have hmem : ∀ c x, x ∈ S c ↔ (x : GL (Fin n) FiniteAdeles ⧸ U₀) = c := by
    intro c x
    simp only [S, mem_preimage, SetLike.mem_coe]
    conv_rhs => rw [← Quotient.out_eq' c]
    rw [eq_comm]
    exact QuotientGroup.eq.symm
  have hU' : ∀ c, MeasurableSet (S c) := fun c =>
    (hU.preimage (continuous_const.mul continuous_id)).measurableSet
  have hcov : (⋃ c, S c) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨(x : GL (Fin n) FiniteAdeles ⧸ U₀), (hmem _ x).mpr rfl⟩
  have hdis : Pairwise (Disjoint on S) := fun c c' hcc' =>
    disjoint_left.mpr fun x hx hx' => hcc' (((hmem c x).mp hx).symm.trans ((hmem c' x).mp hx'))
  rw [← setLIntegral_univ, ← hcov, lintegral_iUnion hU' hdis, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  have hc : ∀ x ∈ S c, φ x = φ c.out := by
    intro x hx
    have e : x = c.out * (c.out⁻¹ * x) := by group
    rw [e, hφ _ _ hx]
  rw [setLIntegral_congr_fun (hU' c) hc, setLIntegral_const, mul_comm]
  congr 1
  exact measure_preimage_mul _ _ _

theorem lintegral_haarA_eq_tsum {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U₀ : Set (GL (Fin n) FiniteAdeles))) {F : AdelicGL n → ℝ≥0∞}
    (hF : Measurable F) (hR : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h)) :
    ∫⁻ x, F x ∂haarA n =
      haarF n U₀ * ∑' c : GL (Fin n) FiniteAdeles ⧸ U₀, ∫⁻ y, F (y, c.out) ∂haarR n := by
  rw [haarA, lintegral_prod_symm _ hF.aemeasurable]
  exact lintegral_haarF_eq_tsum hU fun h u hu => lintegral_congr fun y => hR y h u hu

instance mulAction_quot (U₀ : Subgroup (GL (Fin n) FiniteAdeles)) :
    MulAction (GL (Fin n) ℚ) (GL (Fin n) FiniteAdeles ⧸ U₀) :=
  MulAction.compHom _ (ratGL n)

theorem smul_quot_mk {U₀ : Subgroup (GL (Fin n) FiniteAdeles)} (γ : GL (Fin n) ℚ)
    (h : GL (Fin n) FiniteAdeles) :
    γ • (h : GL (Fin n) FiniteAdeles ⧸ U₀) = ((ratGL n γ * h : GL (Fin n) FiniteAdeles) :
      GL (Fin n) FiniteAdeles ⧸ U₀) := rfl

def stabO (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (h : GL (Fin n) FiniteAdeles) : Subgroup (GL (Fin n) ℚ) :=
  H ⊓ MulAction.stabilizer (GL (Fin n) ℚ) (h : GL (Fin n) FiniteAdeles ⧸ U₀)

theorem stabO_le (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (h : GL (Fin n) FiniteAdeles) : stabO H U₀ h ≤ H := inf_le_left

theorem mem_stabO {H : Subgroup (GL (Fin n) ℚ)} {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    {h : GL (Fin n) FiniteAdeles} {δ : GL (Fin n) ℚ} :
    δ ∈ stabO H U₀ h ↔ δ ∈ H ∧ h⁻¹ * (ratGL n δ * h) ∈ U₀ := by
  rw [stabO, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, smul_quot_mk, QuotientGroup.eq,
    mul_inv_rev, mul_assoc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := U₀.inv_mem h2
    simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := U₀.inv_mem h2
    simpa [mul_assoc] using this

theorem mem_stabO' {H : Subgroup (GL (Fin n) ℚ)} {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    {h : GL (Fin n) FiniteAdeles} {δ : GL (Fin n) ℚ} :
    δ ∈ stabO H U₀ h ↔ δ ∈ H ∧ δ • (h : GL (Fin n) FiniteAdeles ⧸ U₀) = h := Iff.rfl

abbrev OrbQ (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles)) :=
  MulAction.orbitRel.Quotient H (GL (Fin n) FiniteAdeles ⧸ U₀)

def orbRep {H : Subgroup (GL (Fin n) ℚ)} {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (ω : OrbQ H U₀) : GL (Fin n) FiniteAdeles := ω.out.out

abbrev CosO (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (h : GL (Fin n) FiniteAdeles) := H ⧸ (stabO H U₀ h).subgroupOf H

def orbMap (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles)) :
    (Σ ω : OrbQ H U₀, CosO H U₀ (orbRep ω)) → GL (Fin n) FiniteAdeles ⧸ U₀ :=
  fun p => (((p.2.out : H) : GL (Fin n) ℚ) • (orbRep p.1 : GL (Fin n) FiniteAdeles ⧸ U₀))

theorem orbRep_mk {H : Subgroup (GL (Fin n) ℚ)} {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (ω : OrbQ H U₀) : (orbRep ω : GL (Fin n) FiniteAdeles ⧸ U₀) = ω.out :=
  Quotient.out_eq' _

instance countable_cosO (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (h : GL (Fin n) FiniteAdeles) : Countable (CosO H U₀ h) :=
  QuotientGroup.mk_surjective.countable

theorem bijective_out_mul {G : Type*} [Group G] (S : Subgroup G) :
    Bijective fun p : (G ⧸ S) × S => p.1.out * (p.2 : G) := by
  constructor
  · rintro ⟨q, s⟩ ⟨q', s'⟩ e
    simp only at e
    have hq : q = q' := by
      have := congrArg (QuotientGroup.mk (s := S)) e
      rwa [QuotientGroup.mk_mul_of_mem _ s.2, QuotientGroup.mk_mul_of_mem _ s'.2,
        QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    subst hq
    simp only [Prod.mk.injEq, true_and]
    exact Subtype.ext (mul_left_cancel e)
  · intro η
    refine ⟨((η : G ⧸ S), ⟨(η : G ⧸ S).out⁻¹ * η, ?_⟩), by simp⟩
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']

theorem orbMap_bijective (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles)) :
    Bijective (orbMap H U₀) := by
  constructor
  · rintro ⟨ω, q⟩ ⟨ω', q'⟩ e
    simp only [orbMap, orbRep_mk] at e
    have hω : ω = ω' := by
      rw [← ω.out_eq', ← ω'.out_eq']
      refine Quotient.sound ?_
      refine ⟨(q.out)⁻¹ * q'.out, ?_⟩
      show (((q.out)⁻¹ * q'.out : H) : GL (Fin n) ℚ) • ω'.out = ω.out
      rw [Subgroup.coe_mul, mul_smul, ← e, Subgroup.coe_inv, inv_smul_smul]
    subst hω
    congr 1
    have : ((q.out : H) : CosO H U₀ (orbRep ω)) = ((q'.out : H) : CosO H U₀ (orbRep ω)) := by
      refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr
        (mem_stabO'.mpr ⟨((q.out)⁻¹ * q'.out).2, ?_⟩))
      rw [Subgroup.coe_mul, mul_smul, orbRep_mk, ← e, Subgroup.coe_inv, inv_smul_smul]
    simpa only [QuotientGroup.out_eq'] using this
  · intro x
    set ω : OrbQ H U₀ := Quotient.mk (MulAction.orbitRel H _) x
    have hx : ω.out ∈ MulAction.orbit H x := Quotient.exact (Quotient.out_eq ω)
    obtain ⟨m, hm⟩ := hx
    set g : H := m⁻¹
    have hg : g • ω.out = x := by rw [← hm, inv_smul_smul]
    refine ⟨⟨ω, (g : CosO H U₀ (orbRep ω))⟩, ?_⟩
    obtain ⟨s, hs⟩ : ∃ s : (stabO H U₀ (orbRep ω)).subgroupOf H,
        (QuotientGroup.mk (s := (stabO H U₀ (orbRep ω)).subgroupOf H) g).out = g * s :=
      QuotientGroup.mk_out_eq_mul _ g
    have hs' : ((s : H) : GL (Fin n) ℚ) • ω.out = ω.out := by
      have h3 := (mem_stabO'.mp (Subgroup.mem_subgroupOf.mp s.2)).2
      rw [orbRep_mk] at h3
      exact h3
    show (((QuotientGroup.mk (s := (stabO H U₀ (orbRep ω)).subgroupOf H) g).out : H) :
      GL (Fin n) ℚ) • (orbRep ω : GL (Fin n) FiniteAdeles ⧸ U₀) = x
    rw [hs, orbRep_mk, Subgroup.coe_mul, mul_smul, hs']
    exact hg

theorem tsum_orb (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (φ : GL (Fin n) FiniteAdeles ⧸ U₀ → ℝ≥0∞) :
    ∑' c, φ c = ∑' ω : OrbQ H U₀, ∑' q : CosO H U₀ (orbRep ω),
      φ ((((q.out : H) : GL (Fin n) ℚ) • (orbRep ω : GL (Fin n) FiniteAdeles ⧸ U₀))) := by
  rw [← (Equiv.ofBijective _ (orbMap_bijective H U₀)).tsum_eq, ENNReal.tsum_sigma']
  rfl

def psiO (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (h : GL (Fin n) FiniteAdeles) (y : GL (Fin n) ℝ) : ℝ≥0∞ :=
  ∑' q : CosO H U₀ h, (fundH H).indicator 1 (((q.out : H) : GL (Fin n) ℚ) • ((y, h) : AdelicGL n))

theorem measurable_psiO (H : Subgroup (GL (Fin n) ℚ)) (U₀ : Subgroup (GL (Fin n) FiniteAdeles))
    (h : GL (Fin n) FiniteAdeles) : Measurable (psiO H U₀ h) :=
  Measurable.tsum fun _ => (measurable_one.indicator (measurableSet_fundH H)).comp
    ((measurable_const_smul _).comp (measurable_id.prodMk measurable_const))

theorem tsum_indicator_fundH (H : Subgroup (GL (Fin n) ℚ)) (x : AdelicGL n) :
    ∑' η : H, (fundH H).indicator (1 : AdelicGL n → ℝ≥0∞) ((η : GL (Fin n) ℚ) • x) = 1 := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_smul_mem_fundH H x
  rw [tsum_eq_single η]
  · exact indicator_of_mem hη _
  · intro η' hη'
    exact indicator_of_notMem (fun hm => hη' (huniq η' hm)) _

theorem tsum_psiO (H : Subgroup (GL (Fin n) ℚ)) {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (hUK : U₀ ≤ Kf n) (h : GL (Fin n) FiniteAdeles) (y : GL (Fin n) ℝ) :
    ∑' δ : stabO H U₀ h, psiO H U₀ h (ratR n δ * y) = 1 := by
  set S := (stabO H U₀ h).subgroupOf H
  set e := (Subgroup.subgroupOfEquivOfLe (stabO_le H U₀ h)).symm
  set Φ : S → ℝ≥0∞ := fun s => ∑' q : CosO H U₀ h, (fundH H).indicator (1 : AdelicGL n → ℝ≥0∞)
      ((((q.out * s : H)) : GL (Fin n) ℚ) • ((y, h) : AdelicGL n))
  have key : ∀ δ : stabO H U₀ h, psiO H U₀ h (ratR n δ * y) = Φ (e δ) := by
    intro δ
    refine tsum_congr fun q => ?_
    have hδ := (mem_stabO.mp δ.2).2
    set k := h⁻¹ * (ratGL n (δ : GL (Fin n) ℚ) * h)
    have hk : ratGL n (δ : GL (Fin n) ℚ) * h = h * k := by simp only [k]; group
    have hcoe : (((e δ : S) : H) : GL (Fin n) ℚ) = δ := rfl
    have hiff : (((q.out : H) : GL (Fin n) ℚ) • ((ratR n δ * y, h) : AdelicGL n)) ∈ fundH H ↔
        ((((q.out * e δ : H)) : GL (Fin n) ℚ) • ((y, h) : AdelicGL n)) ∈ fundH H := by
      rw [Subgroup.coe_mul, hcoe, mul_smul, smul_mk (δ : GL (Fin n) ℚ) y h, hk, smul_mk, smul_mk,
        ← mul_assoc, ← mul_assoc, mem_fundH_mul H (hUK hδ)]
    by_cases hm : (((q.out : H) : GL (Fin n) ℚ) • ((ratR n δ * y, h) : AdelicGL n)) ∈ fundH H
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm)]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h' => hm (hiff.mpr h'))]
  rw [tsum_congr key, show (∑' b, Φ (e b)) = ∑' s, Φ s from e.toEquiv.tsum_eq Φ]
  simp only [Φ]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_prod' (f := fun p : CosO H U₀ h × S =>
    (fundH H).indicator (1 : AdelicGL n → ℝ≥0∞)
      ((((p.1.out * p.2 : H)) : GL (Fin n) ℚ) • ((y, h) : AdelicGL n)))]
  exact ((Equiv.ofBijective _ (bijective_out_mul S)).tsum_eq
    (fun η : H => (fundH H).indicator (1 : AdelicGL n → ℝ≥0∞)
      ((η : GL (Fin n) ℚ) • ((y, h) : AdelicGL n)))).trans (tsum_indicator_fundH H (y, h))

theorem lintegral_fundH_eq_tsum_orb (H : Subgroup (GL (Fin n) ℚ))
    {U₀ : Subgroup (GL (Fin n) FiniteAdeles)} (hU : IsOpen (U₀ : Set (GL (Fin n) FiniteAdeles)))
    (hUK : U₀ ≤ Kf n) {F : AdelicGL n → ℝ≥0∞} (hF : Measurable F)
    (hH : ∀ γ ∈ H, ∀ x, F (γ • x) = F x) (hR : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h)) :
    ∫⁻ x in fundH H, F x ∂haarA n = haarF n U₀ * ∑' ω : OrbQ H U₀,
      ∫⁻ y, F (y, orbRep ω) * psiO H U₀ (orbRep ω) y ∂haarR n := by
  set G : AdelicGL n → ℝ≥0∞ := (fundH H).indicator F
  have hG : Measurable G := hF.indicator (measurableSet_fundH H)
  have hGR : ∀ y h, ∀ u ∈ U₀, G (y, h * u) = G (y, h) := by
    intro y h u hu
    show (fundH H).indicator F (y, h * u) = (fundH H).indicator F (y, h)
    by_cases hm : ((y, h) : AdelicGL n) ∈ fundH H
    · rw [indicator_of_mem hm, indicator_of_mem ((mem_fundH_mul H (hUK hu)).mpr hm), hR y h u hu]
    · rw [indicator_of_notMem hm,
        indicator_of_notMem (fun h' => hm ((mem_fundH_mul H (hUK hu)).mp h'))]
  have hout : ∀ (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles),
      G (y, (h : GL (Fin n) FiniteAdeles ⧸ U₀).out) = G (y, h) := by
    intro y h
    have e : (h : GL (Fin n) FiniteAdeles ⧸ U₀).out = h * (h⁻¹ * (h : GL (Fin n) FiniteAdeles ⧸ U₀).out) := by
      group
    rw [e, hGR _ _ _ (out_mem_iff h)]
  rw [← lintegral_indicator (measurableSet_fundH H), lintegral_haarA_eq_tsum hU hG hGR,
    tsum_orb H U₀]
  congr 1
  refine tsum_congr fun ω => ?_
  set h₀ := orbRep ω
  have hterm : ∀ q : CosO H U₀ h₀,
      ∫⁻ y, G (y, ((((q.out : H) : GL (Fin n) ℚ) • (h₀ : GL (Fin n) FiniteAdeles ⧸ U₀))).out) ∂haarR n =
      ∫⁻ y, F (y, h₀) * (fundH H).indicator 1 (((q.out : H) : GL (Fin n) ℚ) • ((y, h₀) : AdelicGL n))
        ∂haarR n := by
    intro q
    set γ : GL (Fin n) ℚ := ((q.out : H) : GL (Fin n) ℚ)
    have hγ : γ ∈ H := (q.out).2
    rw [smul_quot_mk]
    simp only [hout]
    rw [← lintegral_mul_left_eq_self _ (ratR n γ)]
    refine lintegral_congr fun y => ?_
    show G (γ • ((y, h₀) : AdelicGL n)) = _
    simp only [G, indicator, Pi.one_apply]
    rw [hH γ hγ]
    split_ifs <;> simp
  simp only [hterm]
  have hmeas : ∀ q : CosO H U₀ h₀, AEMeasurable (fun y => F (y, h₀) * (fundH H).indicator 1
      (((q.out : H) : GL (Fin n) ℚ) • ((y, h₀) : AdelicGL n))) (haarR n) := fun q =>
    ((hF.comp (measurable_id.prodMk measurable_const)).mul
      ((measurable_one.indicator (measurableSet_fundH H)).comp
        ((measurable_const_smul _).comp (measurable_id.prodMk measurable_const)))).aemeasurable
  rw [← lintegral_tsum hmeas]
  refine lintegral_congr fun y => ?_
  rw [psiO, ENNReal.tsum_mul_left]

theorem lintegral_mul_pu (Γ : Subgroup (GL (Fin n) ℚ)) {f ψ ψ' : GL (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable f) (hψ : Measurable ψ) (hψ' : Measurable ψ')
    (hfΓ : ∀ δ ∈ Γ, ∀ y, f (ratR n δ * y) = f y)
    (h1 : ∀ y, ∑' δ : Γ, ψ (ratR n δ * y) = 1) (h2 : ∀ y, ∑' δ : Γ, ψ' (ratR n δ * y) = 1) :
    ∫⁻ y, f y * ψ y ∂haarR n = ∫⁻ y, f y * ψ' y ∂haarR n := by
  have hm : ∀ δ : Γ, Measurable fun y => f y * ψ y * ψ' (ratR n δ * y) := fun δ =>
    (hf.mul hψ).mul (hψ'.comp (measurable_const_mul _))
  calc ∫⁻ y, f y * ψ y ∂haarR n = ∫⁻ y, ∑' δ : Γ, f y * ψ y * ψ' (ratR n δ * y) ∂haarR n := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.tsum_mul_left, h2, mul_one]
    _ = ∑' δ : Γ, ∫⁻ y, f y * ψ y * ψ' (ratR n δ * y) ∂haarR n :=
        lintegral_tsum fun δ => (hm δ).aemeasurable
    _ = ∑' δ : Γ, ∫⁻ y, f y * ψ' y * ψ (ratR n (δ⁻¹ : Γ) * y) ∂haarR n := by
        refine tsum_congr fun δ => ?_
        rw [← lintegral_mul_left_eq_self _ (ratR n (δ⁻¹ : Γ))]
        refine lintegral_congr fun y => ?_
        rw [← mul_assoc, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one, one_mul,
          hfΓ _ (Γ.inv_mem δ.2)]
        ring
    _ = ∫⁻ y, ∑' δ : Γ, f y * ψ' y * ψ (ratR n (δ⁻¹ : Γ) * y) ∂haarR n :=
        (lintegral_tsum fun δ => ((hf.mul hψ').mul (hψ.comp (measurable_const_mul _))).aemeasurable).symm
    _ = ∫⁻ y, f y * ψ' y ∂haarR n := by
        refine lintegral_congr fun y => ?_
        have e := (Equiv.inv Γ).tsum_eq (fun δ : Γ => ψ (ratR n δ * y))
        simp only [Equiv.inv_apply] at e
        rw [ENNReal.tsum_mul_left, e, h1, mul_one]

end Selberg.Automorphic.Measure
