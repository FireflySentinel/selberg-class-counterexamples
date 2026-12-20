module

public import SelbergOrthogonality.Automorphic.HC.Input
public import SelbergOrthogonality.Automorphic.Cusp.ParForm
public import SelbergOrthogonality.Automorphic.Cusp.Slice
public import SelbergOrthogonality.Automorphic.Cusp.RedPar
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace Selberg.Automorphic.Cusp

open Selberg

section Torus

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem ZPeriodic.exists_bound {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G) (hc : Continuous G) :
    ∃ C, ∀ x, ‖G x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_lift hc
  refine ⟨C, fun x => ?_⟩
  have e : G x = G (liftT fun i => (x i : UnitAddCircle)) :=
    hG.eq_of_coe fun i => by simp only [liftT, coe_liftC]
  rw [e]
  exact hC _

theorem torusAvg_swap {κ : Type*} [Fintype κ] {F : (ι → ℝ) → (κ → ℝ) → ℂ}
    (hF : Continuous (Function.uncurry F)) :
    torusAvg (fun x => torusAvg (F x)) = torusAvg (fun y => torusAvg (fun x => F x y)) := by
  unfold torusAvg
  obtain ⟨C, hC⟩ := ((isCompact_box (ι := ι)).prod (isCompact_box (ι := κ))
    ).exists_bound_of_continuousOn hF.continuousOn
  have hm : Measurable (Function.uncurry fun (s : UnitAddTorus ι) (t : UnitAddTorus κ) =>
      F (liftT s) (liftT t)) :=
    hF.measurable.comp (measurable_liftT.prodMap measurable_liftT)
  have hI : Integrable (Function.uncurry fun (s : UnitAddTorus ι) (t : UnitAddTorus κ) =>
      F (liftT s) (liftT t)) ((volume : Measure (UnitAddTorus ι)).prod volume) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun p =>
      hC (liftT p.1, liftT p.2) ⟨liftT_mem p.1, liftT_mem p.2⟩)
  exact integral_integral_swap hI

def piS (S : ι → Prop) [DecidablePred S] (s : UnitAddTorus ι) : UnitAddTorus ι :=
  fun i => if S i then s i else 0

omit [Fintype ι] in
theorem measurable_piS (S : ι → Prop) [DecidablePred S] : Measurable (piS (ι := ι) S) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [piS, h, ↓reduceIte]
    exact measurable_pi_apply i
  · simp only [piS, h, ↓reduceIte]
    exact measurable_const

theorem skew_core (S : ι → Prop) [DecidablePred S] {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G)
    (hGc : Continuous G) {θ : (ι → ℝ) → (ι → ℝ)} (hθm : Measurable θ)
    (hθS : ∀ x i, ¬ S i → θ x i = 0) (hθd : ∀ x x', (∀ i, ¬ S i → x i = x' i) → θ x = θ x') :
    torusAvg (fun x => G (x + θ x)) =
      ∫ t : UnitAddTorus ι, ∫ s : UnitAddTorus ι, G (liftT t + liftT (piS S s)) := by
  obtain ⟨C, hC⟩ := hG.exists_bound hGc
  set F : UnitAddTorus ι → ℂ := fun t => G (liftT t + θ (liftT t)) with hFdef
  have hFm : Measurable F := hGc.measurable.comp (measurable_liftT.add (hθm.comp measurable_liftT))
  have h2 : ∫ s : UnitAddTorus ι, ∫ t : UnitAddTorus ι, F (t + piS S s) = ∫ t, F t := by
    have h1 : ∀ s : UnitAddTorus ι, ∫ t : UnitAddTorus ι, F (t + piS S s) = ∫ t, F t :=
      fun s => integral_add_right_eq_self F (piS S s)
    simp_rw [h1]
    have hv : (volume : Measure (UnitAddTorus ι)).real Set.univ = 1 := by
      rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
      simp [AddCircle.measure_univ]
    rw [integral_const, hv, one_smul]
  have hint : Integrable (Function.uncurry fun s t : UnitAddTorus ι => F (t + piS S s))
      ((volume : Measure (UnitAddTorus ι)).prod volume) :=
    Integrable.of_bound (hFm.comp (measurable_snd.add ((measurable_piS S).comp measurable_fst))
      ).aestronglyMeasurable C (Filter.Eventually.of_forall fun p => hC _)
  show ∫ t, F t = _
  rw [← h2, integral_integral_swap hint]
  congr 1
  funext t
  have h3 : ∀ s, F (t + piS S s) = G (liftT t + liftT (piS S (s +
      fun i => ((θ (liftT t) i : ℝ) : UnitAddCircle)))) := by
    intro s
    have hθe : θ (liftT (t + piS S s)) = θ (liftT t) :=
      hθd _ _ fun i hi => by simp [liftT, piS, hi]
    simp only [F]
    rw [hθe]
    apply hG.eq_of_coe
    intro i
    by_cases hi : S i
    · simp only [liftT, piS, hi, ↓reduceIte, Pi.add_apply, AddCircle.coe_add, coe_liftC]
      abel
    · simp only [liftT, piS, hi, ↓reduceIte, Pi.add_apply, AddCircle.coe_add, coe_liftC,
        hθS _ i hi, add_zero]
  simp_rw [h3]
  exact integral_add_right_eq_self (fun s => G (liftT t + liftT (piS S s))) _

theorem ZPeriodic.torusAvg_skew (S : ι → Prop) [DecidablePred S] {G : (ι → ℝ) → ℂ}
    (hG : ZPeriodic G) (hGc : Continuous G) {θ : (ι → ℝ) → (ι → ℝ)} (hθm : Measurable θ)
    (hθS : ∀ x i, ¬ S i → θ x i = 0) (hθd : ∀ x x', (∀ i, ¬ S i → x i = x' i) → θ x = θ x') :
    torusAvg (fun x => G (x + θ x)) = torusAvg G := by
  rw [skew_core S hG hGc hθm hθS hθd]
  have h0 := skew_core S hG hGc (θ := fun _ => 0) measurable_const (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
  simp only [add_zero] at h0
  exact h0.symm

end Torus

variable {n : ℕ}

def SB (c d : ℕ) (e : Idx n) : Prop := (e.1 : ℕ) < c ∧ d ≤ (e.2 : ℕ)

instance (c d : ℕ) : DecidablePred (SB (n := n) c d) := fun e => by unfold SB; infer_instance

def thS (c d : ℕ) (X Y : Idx n → ℝ) : Idx n → ℝ :=
  fun e => if SB c d e then (nilp c X * nilp d Y) e.1 e.2 else 0

theorem nilp_mul_le {c d : ℕ} (hcd : c ≤ d) (X Y : Idx n → ℝ) : nilp d Y * nilp c X = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, nilp]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : InBlk d i k
  · by_cases h2 : InBlk c k j
    · exfalso; unfold InBlk at h1 h2; omega
    · simp [h2]
  · simp [h1]

theorem nilp_thS {c d : ℕ} (hcd : c ≤ d) (X Y : Idx n → ℝ) :
    nilp d (thS c d X Y) = nilp c X * nilp d Y := by
  ext i j
  by_cases h : SB c d (i, j)
  · have hb : InBlk d i j := by
      unfold SB at h
      unfold InBlk
      simp only at h
      omega
    simp only [nilp, thS, hb, h, ↓reduceIte]
  · have e0 : nilp d (thS c d X Y) i j = 0 := by
      simp only [nilp, thS, h, ↓reduceIte]
      split_ifs <;> rfl
    rw [e0, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : InBlk c i k
    · by_cases h2 : InBlk d k j
      · exfalso
        unfold SB at h
        unfold InBlk at h1 h2
        simp only at h
        omega
      · simp [nilp, h2]
    · simp [nilp, h1]

theorem unip_comm {c d : ℕ} (hcd : c ≤ d) (X Y : Idx n → ℝ) :
    unip c X * unip d Y = unip d (Y + thS c d X Y) * unip c X := by
  apply Units.ext
  simp only [Units.val_mul, unip_coe, unipMat, nilp_add, nilp_thS hcd]
  have h1 := nilp_mul_le hcd X Y
  have e : (1 + (nilp d Y + nilp c X * nilp d Y)) * (1 + nilp c X) =
      (1 + nilp c X) * (1 + nilp d Y) + nilp d Y * nilp c X +
        nilp c X * (nilp d Y * nilp c X) := by noncomm_ring
  rw [e, h1, mul_zero, add_zero, add_zero]

theorem thS_scl {c d : ℕ} (X : Idx n → ℝ) (L : ℕ) (y : Idx n → ℝ) :
    thS c d X (scl L y) = scl L (thS c d X y) := by
  funext e
  simp only [thS, scl, Matrix.mul_apply, nilp]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  · ring

theorem thS_congr {c d : ℕ} (X : Idx n → ℝ) {y y' : Idx n → ℝ}
    (h : ∀ e, ¬ SB c d e → y e = y' e) : thS c d X y = thS c d X y' := by
  funext e
  simp only [thS]
  split_ifs with he
  · simp only [Matrix.mul_apply, nilp]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : InBlk c e.1 k
    · have hk : ¬ SB c d (k, e.2) := by
        unfold SB
        unfold InBlk at h1
        simp only
        omega
      rw [h _ hk]
    · simp [h1]
  · rfl

theorem continuous_thS (c d : ℕ) (X : Idx n → ℝ) : Continuous (thS c d X) := by
  refine continuous_pi fun e => ?_
  by_cases he : SB c d e
  · simp only [thS, he, ↓reduceIte, Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    by_cases h2 : InBlk d k e.2
    · simp only [nilp, h2, ↓reduceIte]
      exact continuous_apply _
    · simp only [nilp, h2, ↓reduceIte]
      exact continuous_const
  · simp only [thS, he, ↓reduceIte]
    exact continuous_const

theorem blkUp_unip_any {R : Type*} [CommRing R] (c d : ℕ) (x : Idx n → R) :
    BlkUp c (unip d x : Matrix (Fin n) (Fin n) R) := by
  intro i j hi hj
  have hij : i ≠ j := fun h => by subst h; omega
  have hb : ¬ InBlk d i j := fun h => by unfold InBlk at h; omega
  rw [unip_coe, unipMat, Matrix.add_apply, Matrix.one_apply_ne hij]
  simp [nilp, hb]

theorem per_ct {c d : ℕ} {φ : Fn n} (hφ : Nice c φ) {h : GL (Fin n) FiniteAdeles} {L : ℕ}
    (hP : Per d φ h L) : Per d (ct c φ) h L := by
  intro k y
  set q : Idx n → ℚ := fun e => ((L * k e : ℤ) : ℚ) with hq
  have hγ : ParQ c (unip d q) :=
    ⟨blkUp_unip_any c d q, by rw [← unip_neg]; exact blkUp_unip_any c d _⟩
  have hgR : gR (unip d q) = unip d (lat L k) := by
    rw [gR, unip_map]
    congr 1
  obtain ⟨N, hN, hz⟩ := exists_common_den fun p : Idx n × Idx n =>
    (((unip d q)⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) p.1.1 p.2.1 *
      ((unip d q : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) p.2.2 p.1.2
  choose z hz using hz
  have hz' : ∀ e e' : Idx n, (N : ℚ) *
      ((((unip d q)⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) e.1 e'.1 *
        ((unip d q : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) e'.2 e.2) = z (e, e') :=
    fun e e' => hz (e, e')
  obtain ⟨Lc, hLc, hPc⟩ := hφ.per h
  rw [ct_eq (g := (unip d (lat L k) * y, h)) (hφ.cont h) (Nat.mul_pos hLc hN) (hPc.mul N),
    ct_eq (g := (y, h)) (hφ.cont h) hLc hPc]
  unfold ctAux
  have e : fiber c φ (Lc * N) (unip d (lat L k) * y, h) =
      fun x => fiber c φ Lc (y, h) ((BR c z).mulVec x) := by
    funext x
    simp only [fiber]
    rw [← conj_unip hγ hz' Lc x, hgR]
    have := hP k ((unip d (lat L k))⁻¹ * unip c (scl (Lc * N) x) * unip d (lat L k) * y)
    rw [← this]
    congr 2
    group
  rw [e]
  exact (fiber_periodic hPc).torusAvg_comp_int (continuous_fiber Lc (hφ.cont h)).measurable _
    (BR_surjective hγ hN hz')

theorem ct_mem_smPer {c d : ℕ} {φ : Fn n} (hc : φ ∈ HC.smPer n c) (hd : φ ∈ HC.smPer n d) :
    ct c φ ∈ HC.smPer n d :=
  ⟨ct_realSmooth hc.1 hc.2, fun h => by
    obtain ⟨L, hL, hP⟩ := hd.2 h
    exact ⟨L, hL, per_ct (HC.smPer_nice hc) hP⟩⟩

theorem ct_comm_le {c d : ℕ} (hcd : c ≤ d) {φ : Fn n} (hc : φ ∈ HC.smPer n c)
    (hd : φ ∈ HC.smPer n d) : ct c (ct d φ) = ct d (ct c φ) := by
  funext g
  obtain ⟨Lc, hLc, hPc⟩ := hc.2 g.2
  obtain ⟨Ld, hLd, hPd⟩ := hd.2 g.2
  have nc := HC.smPer_nice hc
  have nd := HC.smPer_nice hd
  have nΨ := HC.smPer_nice (ct_mem_smPer hd hc)
  have nΦ := HC.smPer_nice (ct_mem_smPer hc hd)
  rw [ct_eq (nΨ.cont g.2) hLc (per_ct nd hPc), ct_eq (nΦ.cont g.2) hLd (per_ct nc hPd)]
  unfold ctAux
  have eΨ : fiber c (ct d φ) Lc g = fun x =>
      torusAvg fun y => φ (unip d (scl Ld y) * (unip c (scl Lc x) * g.1), g.2) := by
    funext x
    simp only [fiber]
    rw [ct_eq (g := (unip c (scl Lc x) * g.1, g.2)) (nd.cont g.2) hLd hPd]
    rfl
  have eΦ : fiber d (ct c φ) Ld g = fun y =>
      torusAvg fun x => φ (unip c (scl Lc x) * (unip d (scl Ld y) * g.1), g.2) := by
    funext y
    simp only [fiber]
    rw [ct_eq (g := (unip d (scl Ld y) * g.1, g.2)) (nc.cont g.2) hLc hPc]
    rfl
  have hcont : Continuous (Function.uncurry fun (y x : Idx n → ℝ) =>
      φ (unip c (scl Lc x) * (unip d (scl Ld y) * g.1), g.2)) :=
    (nc.cont g.2).comp (((continuous_unip_real c).comp ((continuous_scl Lc).comp continuous_snd)).mul
      (((continuous_unip_real d).comp ((continuous_scl Ld).comp continuous_fst)).mul
        continuous_const))
  rw [eΨ, eΦ]
  refine Eq.trans ?_ (torusAvg_swap hcont).symm
  congr 1
  funext x
  show _ = torusAvg fun y => φ (unip c (scl Lc x) * (unip d (scl Ld y) * g.1), g.2)
  have hG := fiber_periodic (g := (unip c (scl Lc x) * g.1, g.2)) hPd
  have hGc := continuous_fiber (a := d) Ld (g := (unip c (scl Lc x) * g.1, g.2)) (nd.cont g.2)
  have key : (fun y => φ (unip c (scl Lc x) * (unip d (scl Ld y) * g.1), g.2)) =
      fun y => fiber d φ Ld (unip c (scl Lc x) * g.1, g.2) (y + thS c d (scl Lc x) y) := by
    funext y
    simp only [fiber]
    have hs : scl Ld (y + thS c d (scl Lc x) y) = scl Ld y + thS c d (scl Lc x) (scl Ld y) := by
      rw [thS_scl]
      funext e
      simp only [scl, Pi.add_apply]
      ring
    rw [hs, ← mul_assoc, unip_comm hcd, mul_assoc]
  rw [key]
  exact (hG.torusAvg_skew (SB c d) hGc (continuous_thS c d _).measurable
    (fun y e he => by simp [thS, he]) (fun y y' h => thS_congr _ h)).symm

theorem ct_comm {c d : ℕ} {φ : Fn n} (hc : φ ∈ HC.smPer n c) (hd : φ ∈ HC.smPer n d) :
    ct c (ct d φ) = ct d (ct c φ) := by
  rcases le_total c d with h | h
  · exact ct_comm_le h hc hd
  · exact (ct_comm_le h hd hc).symm

theorem parQ_unip_any (c a : ℕ) (q : Idx n → ℚ) : ParQ c (unip a q) :=
  ⟨blkUp_unip_any c a q, by rw [← unip_neg]; exact blkUp_unip_any c a _⟩

theorem ParQ.inv {c : ℕ} {γ : GL (Fin n) ℚ} (h : ParQ c γ) : ParQ c γ⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem IsParForm.realSmooth {C : Finset ℕ} {φ : Fn n} (hφ : IsParForm C φ) : RealSmooth φ := by
  intro g
  convert hφ.smooth g

theorem per_of_parForm {C : Finset ℕ} {φ : Fn n} (hφ : IsParForm C φ) (a : ℕ)
    (h : GL (Fin n) FiniteAdeles) : ∃ L, 0 < L ∧ Per a φ h L := by
  obtain ⟨U, hU, hinv⟩ := hφ.locallyConstant
  obtain ⟨L, hL, hLU⟩ := exists_period a U hU h
  refine ⟨L, hL, fun k y => ?_⟩
  have h1 := hφ.rational (unip a (fun e => ((L * k e : ℤ) : ℚ)))⁻¹
    (fun c _ => (parQ_unip_any c a _).inv) (unip a (lat L k) * y, h)
  rw [← h1, rationalPoint_inv, rationalPoint_unip]
  have e : ((unip a (lat L k), unip a (fun e => ((L * k e : ℤ) : FiniteAdeles))) :
      AdelicGL n)⁻¹ * (unip a (lat L k) * y, h) =
      (y, h * (h⁻¹ * unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) * h)) := by
    refine Prod.ext ?_ ?_
    · show (unip a (lat L k))⁻¹ * (unip a (lat L k) * y) = y
      group
    · show (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ * h = _
      have e2 : unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) =
          (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ := by
        rw [← unip_neg]
        congr 1
        funext e
        simp
      rw [e2]
      group
  rw [e]
  exact congrFun (hinv _ (hLU (-k))) (y, h)

theorem IsParForm.smPer {C : Finset ℕ} {φ : Fn n} (hφ : IsParForm C φ) (d : ℕ) :
    φ ∈ HC.smPer n d :=
  ⟨hφ.realSmooth, per_of_parForm hφ d⟩

theorem IsParForm.nice {C : Finset ℕ} {φ : Fn n} (hφ : IsParForm C φ) (d : ℕ) : Nice d φ :=
  HC.smPer_nice (hφ.smPer d)

theorem ct_self {c : ℕ} {φ : Fn n} (hφ : Nice c φ)
    (hinv : ∀ (x : Idx n → ℝ) (g : AdelicGL n), φ (unip c x * g.1, g.2) = φ g) : ct c φ = φ := by
  funext g
  obtain ⟨L, hL, hP⟩ := hφ.per g.2
  rw [ct_eq (hφ.cont g.2) hL hP]
  unfold ctAux
  have e : fiber c φ L g = fun _ => φ g := funext fun x => hinv _ g
  rw [e]
  unfold torusAvg
  rw [integral_const]
  have hv : (volume : Measure (UnitAddTorus (Idx n))).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]
  rw [hv, one_smul]

theorem ct_rational_parForm {C : Finset ℕ} {d : ℕ} {φ : Fn n} (hφ : IsParForm C φ)
    {γ : GL (Fin n) ℚ} (hγd : ParQ d γ) (hγC : ParC C γ) (g : AdelicGL n) :
    ct d φ (rationalPoint γ * g) = ct d φ g := by
  obtain ⟨N, hN, hz⟩ := exists_common_den fun q : Idx n × Idx n =>
    ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) q.1.1 q.2.1 *
      (γ : Matrix (Fin n) (Fin n) ℚ) q.2.2 q.1.2
  choose z hz using hz
  have hz' : ∀ e e' : Idx n, (N : ℚ) * (((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) e.1 e'.1 *
      (γ : Matrix (Fin n) (Fin n) ℚ) e'.2 e.2) = z (e, e') := fun e e' => hz (e, e')
  obtain ⟨L, hL, hP⟩ := per_of_parForm hφ d g.2
  have hrat : ∀ w : AdelicGL n, φ w = φ (rationalPoint γ⁻¹ * w) := fun w =>
    (hφ.rational γ⁻¹ (fun c hc => (hγC c hc).inv) w).symm
  have hg : rationalPoint γ * g = (gR γ * g.1, Matrix.GeneralLinearGroup.map
      (algebraMap ℚ FiniteAdeles) γ * g.2) := rfl
  have key : ∀ (x : Idx n → ℝ) (y : GL (Fin n) ℝ),
      φ (unip d (scl (L * N) x) * y,
        Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ * g.2) =
        φ (unip d (scl L ((BR d z).mulVec x)) * ((gR γ)⁻¹ * y), g.2) := by
    intro x y
    rw [hrat, rationalPoint_inv]
    congr 1
    refine Prod.ext ?_ ?_
    · show (gR γ)⁻¹ * (unip d (scl (L * N) x) * y) = _
      rw [← conj_unip hγd hz' L x]
      group
    · show (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ)⁻¹ *
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ * g.2) = g.2
      group
  have hP' : Per d φ (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ * g.2)
      (L * N) := by
    intro k y
    have e1 : lat (L * N) k = scl (L * N) fun e => (k e : ℝ) := by
      funext e; simp [lat, scl]
    have e2 : scl L ((BR d z).mulVec fun e => (k e : ℝ)) = lat L ((Bmat d z).mulVec k) := by
      funext e
      simp only [scl, lat]
      have := RingHom.map_mulVec (Int.castRingHom ℝ) (Bmat d z) k e
      simp only [eq_intCast] at this
      push_cast
      rw [this]
      rfl
    rw [e1, key, e2, hP, hrat (y, _), rationalPoint_inv]
    congr 1
    refine Prod.ext rfl ?_
    show _ = (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ)⁻¹ *
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ * g.2)
    group
  have hc := (hφ.nice d).cont
  rw [ct_eq (g := rationalPoint γ * g) (hc _) (Nat.mul_pos hL hN) (by rw [hg]; exact hP'),
    ct_eq (hc g.2) hL hP]
  unfold ctAux
  have e : fiber d φ (L * N) (rationalPoint γ * g) =
      fun x => fiber d φ L g ((BR d z).mulVec x) := by
    funext x
    simp only [fiber, hg]
    rw [key, ← mul_assoc (gR γ)⁻¹, inv_mul_cancel, one_mul]
  rw [e]
  exact (fiber_periodic hP).torusAvg_comp_int (continuous_fiber L (hc g.2)).measurable _
    (BR_surjective hγd hN hz')

theorem ct_unip_fin_parForm {C : Finset ℕ} {a : ℕ} {φ : Fn n} (hφ : IsParForm C φ)
    (w : Idx n → FiniteAdeles) (g : AdelicGL n) : ct a φ (g.1, unip a w * g.2) = ct a φ g := by
  obtain ⟨U, hU, hinv⟩ := hφ.locallyConstant
  set S : Set (Idx n → FiniteAdeles) := {q' | g.2⁻¹ * unip a (w - q') * g.2 ∈ U}
  have hS : IsOpen S :=
    hU.preimage ((continuous_const.mul ((continuous_unip_adele a).comp
      (continuous_const.sub continuous_id))).mul continuous_const)
  have hwS : w ∈ S := by simp [S, unip_zero, U.one_mem]
  have hd : DenseRange (Pi.map fun _ : Idx n => (algebraMap ℚ FiniteAdeles)) :=
    DenseRange.piMap fun _ => Reduce.denseRange_algebraMap_finiteAdeles
  obtain ⟨q, hq⟩ := hd.exists_mem_open hS ⟨w, hwS⟩
  set qA : Idx n → FiniteAdeles := Pi.map (fun _ => algebraMap ℚ FiniteAdeles) q
  have hφn := hφ.nice a
  have h1 : ct a φ (g.1, unip a w * g.2) = ct a φ (g.1, unip a qA * g.2) := by
    apply ct_congr hφn
    intro y
    have e : unip a w * g.2 = unip a qA * g.2 * (g.2⁻¹ * unip a (w - qA) * g.2) := by
      rw [show unip a w = unip a qA * unip a (w - qA) by rw [unip_mul, add_sub_cancel]]
      group
    rw [e]
    exact congrFun (hinv _ hq) (y, unip a qA * g.2)
  have h2 : ((g.1, unip a qA * g.2) : AdelicGL n) =
      rationalPoint (unip a q) * (unip a (fun e => -((q e : ℚ) : ℝ)) * g.1, g.2) := by
    rw [rationalPoint, unip_map, unip_map]
    refine Prod.ext ?_ rfl
    show g.1 = unip a ((algebraMap ℚ ℝ) ∘ q) * (unip a (fun e => -((q e : ℚ) : ℝ)) * g.1)
    rw [← mul_assoc, unip_mul]
    have : ((algebraMap ℚ ℝ) ∘ q + fun e => -((q e : ℚ) : ℝ)) = 0 := by
      funext e; simp
    rw [this, unip_zero, one_mul]
  rw [h1, h2, ct_rational_parForm hφ (parQ_unip_any a a q) (fun c _ => parQ_unip_any c a q)]
  exact ct_unip_real hφn _ g

theorem ct_parForm {C : Finset ℕ} {d : ℕ} {φ : Fn n} (hφ : IsParForm C φ) (hd : 0 < d)
    (hdn : d < n) : IsParForm (insert d C) (ct d φ) where
  rational γ hγ g := ct_rational_parForm hφ (hγ d (Finset.mem_insert_self d C))
    (fun c hc => hγ c (Finset.mem_insert_of_mem hc)) g
  unip c hc x w g := by
    have nd := hφ.nice d
    rcases Finset.mem_insert.mp hc with rfl | hcC
    · have h1 := ct_unip_fin_parForm (a := c) hφ w (unip c x * g.1, g.2)
      show ct c φ (unip c x * g.1, unip c w * g.2) = ct c φ g
      rw [h1]
      exact ct_unip_real nd x g
    · show ct d φ (unip c x * g.1, unip c w * g.2) = ct d φ g
      rw [ct_congr nd (unip c x * g.1) (h' := g.2) fun y => by
        have := hφ.unip c hcC 0 w (y, g.2)
        rwa [Prod.mk_mul_mk, unip_zero, one_mul] at this]
      have hinv : ∀ (x : Idx n → ℝ) (g : AdelicGL n), φ (unip c x * g.1, g.2) = φ g := by
        intro x g
        have := hφ.unip c hcC x 0 g
        rwa [show ((unip c x, unip c (0 : Idx n → FiniteAdeles)) : AdelicGL n) * g =
          (unip c x * g.1, g.2) by rw [unip_zero]; exact Prod.ext rfl (one_mul _)] at this
      have e1 : ct d φ = ct c (ct d φ) := by
        rw [ct_comm (hφ.smPer c) (hφ.smPer d), ct_self (hφ.nice c) hinv]
      rw [e1]
      exact ct_unip_real (HC.smPer_nice (ct_mem_smPer (hφ.smPer d) (hφ.smPer c))) x g
  smooth := ct_realSmooth hφ.realSmooth (per_of_parForm hφ d)
  locallyConstant := by
    obtain ⟨U, hU, hinv⟩ := hφ.locallyConstant
    exact ⟨U, hU, fun h hh => by rw [← ct_rightFinite (hφ.nice d) h, hinv h hh]⟩
  kFinite := by
    have nd := hφ.nice d
    have := hφ.kFinite
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ,
      IsOrthogonal k ∧ ψ = rightReal k φ}).map (ctL n d)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨rightReal k φ, Submodule.subset_span ⟨k, hk, rfl⟩, ?_⟩
    rw [ctL_apply (nd.rightReal k), ct_rightReal nd k]
  zFinite := by
    obtain ⟨W₀, hW₀, hφW₀, hcas⟩ := hφ.zFinite
    set V := W₀ ⊓ HC.smPer n d with hV
    have hVf : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le inf_le_left
    have hφV : φ ∈ V := ⟨hφW₀, hφ.smPer d⟩
    refine ⟨V.map (ctL n d), inferInstance, Submodule.mem_map.mpr ⟨φ, hφV, ctL_apply (hφ.nice d)⟩,
      fun k hk1 hkn ψ hψ => ?_⟩
    obtain ⟨χ, hχ, rfl⟩ := Submodule.mem_map.mp hψ
    have hχs : χ ∈ HC.smPer n d := hχ.2
    have hcχ : casimir k χ ∈ V := ⟨hcas k hk1 hkn χ hχ.1, HC.casimir_smPer k hχs⟩
    rw [ctL_apply (HC.smPer_nice hχs), ← HC.ct_casimir k hχs]
    exact Submodule.mem_map.mpr ⟨casimir k χ, hcχ, ctL_apply (HC.smPer_nice hcχ.2)⟩
  moderate h := ct_moderate (hφ.nice d) (hφ.moderate h)

theorem ctFacts (n : ℕ) : CtFacts n where
  par hφ hd hdn := ct_parForm hφ hd hdn
  smPer hφ d := hφ.smPer d
  comm hc hd := ct_comm hc hd

end Selberg.Automorphic.Cusp
