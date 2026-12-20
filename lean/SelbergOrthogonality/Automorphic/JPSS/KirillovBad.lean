module

public import SelbergOrthogonality.Automorphic.JPSS.KirillovJ
public import SelbergOrthogonality.Automorphic.RS.AdelicIwasawa
public import SelbergOrthogonality.Automorphic.RS.Shintani

@[expose] public section

noncomputable section

open Matrix Filter Topology MeasureTheory IsDedekindDomain Rat.HeightOneSpectrum
open scoped ComplexConjugate

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.RS Selberg.Automorphic Selberg.Automorphic.Local Selberg.Automorphic.Reduce
  Selberg.Automorphic.Cusp Selberg.Automorphic.Measure Selberg.Automorphic.Arch

variable {m n : ℕ}

theorem continuous_localComponent (v : Place) :
    Continuous (localComponent (n := n) v : GL (Fin n) FiniteAdeles → _) :=
  Units.continuous_val.matrix_map (RestrictedProduct.continuous_eval v)

theorem exists_box {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) :
    ∃ T : Finset Place, ∀ x ∈ Kf n, (∀ v ∈ T, localComponent v x = 1) → x ∈ U := by
  classical
  set t : Finset Place → Set (GL (Fin n) FiniteAdeles) := fun T =>
    {x | ∀ v ∈ T, localComponent v x = 1} ∩ (U : Set (GL (Fin n) FiniteAdeles))ᶜ
  have htc : ∀ T, IsClosed (t T) := fun T => by
    refine IsClosed.inter ?_ hU.isClosed_compl
    have e : {x : GL (Fin n) FiniteAdeles | ∀ v ∈ T, localComponent v x = 1} =
        ⋂ v ∈ T, localComponent v ⁻¹' {1} := by
      ext x
      simp
    rw [e]
    exact isClosed_biInter fun v _ => isClosed_singleton.preimage (continuous_localComponent v)
  have hdir : Directed (· ⊇ ·) t := fun T T' =>
    ⟨T ∪ T', fun x hx => ⟨fun v hv => hx.1 v (Finset.mem_union_left _ hv), hx.2⟩,
      fun x hx => ⟨fun v hv => hx.1 v (Finset.mem_union_right _ hv), hx.2⟩⟩
  have hempty : (Kf n : Set (GL (Fin n) FiniteAdeles)) ∩ ⋂ T, t T = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hx
    have h1 : x = 1 := Units.ext (matrix_ext_loc fun w => by
      rw [← localComponent_eq_loc, ← localComponent_eq_loc, (hx {w}).1 w (Finset.mem_singleton_self w),
        localComponent_one])
    exact (hx ∅).2 (h1 ▸ U.one_mem)
  obtain ⟨T, hT⟩ := Cusp.isCompact_Kf.elim_directed_family_closed t htc
    (Set.disjoint_iff_inter_eq_empty.mpr hempty) hdir
  exact ⟨T, fun x hx hxT => by_contra fun hxU => Set.disjoint_left.mp hT hx ⟨hxT, hxU⟩⟩

theorem peel_mem_Kf {v : Place} {κ x : GL (Fin n) FiniteAdeles} (hκ : κ ∈ Kf n)
    (hxv : localComponent v x = 1) (hxw : ∀ w, w ≠ v → localComponent w x = localComponent w κ) :
    x ∈ Kf n := by
  refine mem_Kf_iff_local.mpr fun w => ?_
  by_cases hw : w = v
  · subst hw
    have e : locG w x = 1 := Units.ext (by rw [val_locG, hxv, Units.val_one])
    rw [e, map_one]
    exact (congr (p := pr w) n 0).one_mem
  · have e : locG w x = locG w κ := Units.ext (by rw [val_locG, val_locG, hxw w hw])
    rw [e]
    exact mem_Kf_iff_local.mp hκ w

theorem whit_KS {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (S : Finset Place) (hK : ∀ v ∉ S, KInv v φ)
    {κ : GL (Fin n) FiniteAdeles} (hκ : κ ∈ Kf n) (hκS : ∀ v ∈ S, localComponent v κ = 1)
    (g : AdelicGL n) : whit φ (g.1, g.2 * κ) = whit φ g := by
  classical
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  obtain ⟨T, hT⟩ := exists_box hU
  suffices H : ∀ (T' : Finset Place) (κ : GL (Fin n) FiniteAdeles), κ ∈ Kf n →
      (∀ v ∈ S, localComponent v κ = 1) → (∀ v ∈ T, v ∉ T' → localComponent v κ = 1) →
      ∀ g : AdelicGL n, whit φ (g.1, g.2 * κ) = whit φ g from
    H T κ hκ hκS (fun v _ hv => absurd ‹v ∈ T› hv) g
  intro T'
  induction T' using Finset.induction_on with
  | empty =>
    intro κ hκ _ hκT g
    rw [← whit_rightFinite, hinv κ (hT κ hκ fun v hv => hκT v hv (Finset.notMem_empty v))]
  | insert w T' hwT' ih =>
    intro κ hκ hκS hκT g
    by_cases hwS : w ∈ S
    · refine ih κ hκ hκS (fun v hv hvT' => ?_) g
      by_cases hvw : v = w
      · subst hvw
        exact hκS v hwS
      · exact hκT v hv (by simp [hvw, hvT'])
    · obtain ⟨x, hx, hxv, hxw⟩ := peel w κ
      have hxK := peel_mem_Kf hκ hxv hxw
      have hloc : liftGL w (locG w κ) ∈ localMaximalCompact w := by
        have := liftGL_mem_Kv w (mem_Kf_iff_local.mp hκ w)
        rwa [RS.ofP_toP] at this
      rw [hx, ← mul_assoc]
      rw [whit_Kv w (hK w hwS) (g.1, g.2 * x) _ hloc]
      refine ih x hxK (fun v hv => ?_) (fun v hv hvT' => ?_) g
      · rw [hxw v (fun e => hwS (e ▸ hv)), hκS v hv]
      · by_cases hvw : v = w
        · subst hvw
          exact hxv
        · rw [hxw v hvw]
          exact hκT v hv (by simp [hvw, hvT'])

theorem KInv.convF {w : Place} {Φ : AdelicGL n → ℂ} (hK : KInv w Φ)
    {t : Finset (GL (Fin n) FiniteAdeles)} (c : GL (Fin n) FiniteAdeles → ℂ)
    (ht : ∀ x ∈ t, localComponent w x = 1) : KInv w (RS.convF t c Φ) := by
  intro κ hκ
  funext g
  show (∑ x ∈ t, c x • Selberg.rightFinite x Φ) (g.1, g.2 * κ) =
    (∑ x ∈ t, c x • Selberg.rightFinite x Φ) g
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Pi.smul_apply, Pi.smul_apply]
  show c x • Φ (g.1, g.2 * κ * x) = c x • Φ (g.1, g.2 * x)
  have hc : κ * x = x * κ := commute_of_support (fun u hu => hκ.1 u hu) (ht x hx)
  rw [mul_assoc, hc, ← mul_assoc]
  exact congrArg (c x • ·) (congrFun (hK κ hκ) (g.1, g.2 * x))

theorem Reach.kinv {S : Set Place} {φ Φ : AdelicGL n → ℂ} (h : Reach S φ Φ) {w : Place}
    (hw : w ∉ S) (hK : KInv w φ) : KInv w Φ := by
  induction h with
  | refl => exact hK
  | step v hv t c _ ht ih =>
    exact KInv.convF ih c (liftGL_ne_one (fun e : w = v => hw (e ▸ hv)) ht)

theorem continuous_GLmap {R R' : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing R'] [TopologicalSpace R'] [IsTopologicalRing R'] (f : R →+* R') (hf : Continuous f) :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) f) := by
  refine Units.continuous_iff.mpr ⟨Units.continuous_val.matrix_map hf, ?_⟩
  have e : (fun x : GL (Fin n) R => ((Matrix.GeneralLinearGroup.map f x)⁻¹ : GL (Fin n) R').val) =
      fun x => ((x⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map f := by
    funext x
    rw [← map_inv]
    rfl
  rw [e]
  exact (Units.continuous_val.comp continuous_inv).matrix_map hf

theorem continuous_toP_locG (v : Place) :
    Continuous fun κ : GL (Fin n) FiniteAdeles => toP v (locG v κ) :=
  (continuous_GLmap (eL v).toRingHom (adicCompletion.padicEquiv v).continuous).comp
    (continuous_GLmap _ (RestrictedProduct.continuous_eval v))

theorem isOpen_congr {p : ℕ} [Fact p.Prime] (J : ℕ) :
    IsOpen (congr (p := p) n J : Set (GL (Fin n) ℚ_[p])) := by
  have hb : ∀ c : ℚ_[p], IsOpen {x : ℚ_[p] | ‖x - c‖ ≤ (p : ℝ) ^ (-(J : ℤ))} := fun c => by
    have e : {x : ℚ_[p] | ‖x - c‖ ≤ (p : ℝ) ^ (-(J : ℤ))} = Metric.closedBall c ((p : ℝ) ^ (-(J : ℤ))) := by
      ext x
      simp [dist_eq_norm]
    rw [e]
    exact IsUltrametricDist.isOpen_closedBall c (bnd_pos _).ne'
  have e : (congr (p := p) n J : Set (GL (Fin n) ℚ_[p])) =
      (⋂ i, ⋂ j, (fun k : GL (Fin n) ℚ_[p] => (k : Matrix (Fin n) (Fin n) ℚ_[p]) i j) ⁻¹'
        {x | ‖x - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(J : ℤ))}) ∩
      (⋂ i, ⋂ j, (fun k : GL (Fin n) ℚ_[p] => ((k⁻¹ : GL (Fin n) ℚ_[p]) :
        Matrix (Fin n) (Fin n) ℚ_[p]) i j) ⁻¹'
        {x | ‖x - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(J : ℤ))}) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rfl
  rw [e]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  · exact (hb _).preimage (Units.continuous_val.matrix_elem i j)
  · exact (hb _).preimage ((Units.continuous_val.comp continuous_inv).matrix_elem i j)

theorem isOpen_NK {p : ℕ} [Fact p.Prime] (J : ℕ) : IsOpen (NK (p := p) n J) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨u, k, hu, hk, rfl⟩
  let V : Set (GL (Fin n) ℚ_[p]) := (fun x => u⁻¹ * x) ⁻¹' ((Local.congr (p := p) n J : Subgroup (GL (Fin n) ℚ_[p])) : Set (GL (Fin n) ℚ_[p]))
  have hVs : V ⊆ NK n J := fun x hx => ⟨u, u⁻¹ * x, hu, hx, by group⟩
  have hVo : IsOpen V := (isOpen_congr J).preimage (continuous_const.mul continuous_id)
  have hVm : u * k ∈ V := by
    show u⁻¹ * (u * k) ∈ Local.congr n J
    rwa [inv_mul_cancel_left]
  exact ⟨V, hVs, hVo, hVm⟩

def badSet (S : Finset Place) (J : Place → ℕ) : Set (GL (Fin n) FiniteAdeles) :=
  {g | ∀ v ∈ S, toP v (locG v g) ∈ NK n (J v)}

theorem isOpen_badSet (S : Finset Place) (J : Place → ℕ) : IsOpen (badSet (n := n) S J) := by
  have e : badSet (n := n) S J =
      ⋂ v ∈ S, (fun κ : GL (Fin n) FiniteAdeles => toP v (locG v κ)) ⁻¹' NK n (J v) := by
    ext g
    simp [badSet]
  rw [e]
  exact isOpen_biInter_finset fun v _ => (isOpen_NK _).preimage (continuous_toP_locG v)

theorem one_mem_badSet (S : Finset Place) (J : Place → ℕ) : (1 : GL (Fin n) FiniteAdeles) ∈ badSet S J :=
  fun v _ => ⟨1, 1, by rw [Units.val_one]; exact Local.unip_one, (Local.congr _ _).one_mem, by
    rw [map_one, map_one, one_mul]⟩

theorem ploc_S {r : ℕ} {Φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ} (J : Place → ℕ)
    (y : GL (Fin m) ℝ) (S : Finset Place) (hP : ∀ v ∈ S, PLoc v (J v) r Φ φ')
    (g : GL (Fin m) FiniteAdeles) :
    ∃ x : GL (Fin m) FiniteAdeles, (∀ v ∈ S, localComponent v x = 1) ∧
      (∀ w ∉ S, localComponent w x = localComponent w g) ∧
      whit Φ (JPSS.iota m (r + 1) (y, g)) * conj (whit φ' (y, g)) =
        (badSet S J).indicator
          (fun _ => whit Φ (JPSS.iota m (r + 1) (y, x)) * conj (whit φ' (y, x))) g := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨g, fun v hv => absurd hv (Finset.notMem_empty v), fun _ _ => rfl, ?_⟩
    rw [Set.indicator_of_mem (show g ∈ badSet (∅ : Finset Place) J from
      fun v hv => absurd hv (Finset.notMem_empty v))]
  | insert v S hvS ih =>
    obtain ⟨x₁, hx₁, hx₁v, hx₁w⟩ := peel v g
    set h := toP v (locG v g)
    have hg' : g = x₁ * liftGL v (ofP v h) := by rw [RS.ofP_toP]; exact hx₁
    obtain ⟨x, hxS, hxw, hF⟩ := ih (fun w hw => hP w (Finset.mem_insert_of_mem hw)) x₁
    have hloc : ∀ w ∈ S, locG w x₁ = locG w g := fun w hw =>
      Units.ext (by rw [val_locG, val_locG, hx₁w w (fun e => hvS (e ▸ hw))])
    refine ⟨x, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · rw [hxw w hvS, hx₁v]
      · exact hxS w hwS
    · have hwv : w ≠ v := fun e => hw (e ▸ Finset.mem_insert_self v S)
      have hwS : w ∉ S := fun h' => hw (Finset.mem_insert_of_mem h')
      rw [hxw w hwS, hx₁w w hwv]
    · have e1 := (hP v (Finset.mem_insert_self v S)).iota y hx₁v h
      conv_lhs => rw [hg']
      rw [e1, hF]
      have key : g ∈ badSet (insert v S) J ↔ h ∈ NK m (J v) ∧ x₁ ∈ badSet S J := by
        simp only [badSet, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun w hw => by rw [hloc w hw]; exact h2 w hw⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun w hw => by rw [← hloc w hw]; exact h2 w hw⟩
      by_cases h1 : h ∈ NK m (J v)
      · by_cases h2 : x₁ ∈ badSet S J
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (key.mpr ⟨h1, h2⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem fun H => h2 (key.mp H).2]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun H => h1 (key.mp H).1]

theorem eq_one_of_padicValRat {q : ℚ} (hq : 0 < q)
    (h : ∀ p : ℕ, p.Prime → padicValRat p q = 0) : q = 1 := by
  have hden : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ q.num := fun hd => by
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hd
      have h1' : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 hpd
      rw [Nat.Coprime.gcd_eq_one q.reduced] at h1'
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1')
    have h1 : padicValInt p q.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
    have h2 : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd q.den_nz hpd
    have h3 := h p hp
    rw [padicValRat, h1] at h3
    omega
  have hnum : q.num = 1 := by
    have hpos : 0 < q.num := Rat.num_pos.mpr hq
    by_contra hne
    have hne' : q.num.natAbs ≠ 1 := fun e => hne (by omega)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne'
    have := Fact.mk hp
    have h2 : 1 ≤ padicValNat p q.num.natAbs :=
      one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hpos.ne') hpd
    have h3 := h p hp
    have h0 : padicValNat p 1 = 0 := by simp
    rw [padicValRat, hden, h0] at h3
    simp only [padicValInt, Nat.cast_zero, sub_zero] at h3
    omega
  exact Rat.ext hnum hden

theorem val_zero_of_NK {v : Place} {a : PosQ m} {κ : GL (Fin m) ℚ_[pr v]}
    (hκ : κ ∈ congr (p := pr v) m 0) {J : ℕ}
    (h : toP v (locG v (ratGL m (dP a))) * κ ∈ NK m J) (i : Fin m) :
    padicValRat (pr v) (a.1 i) = 0 := by
  obtain ⟨u, k, hu, hk, he⟩ := h
  rw [toP_locG_dP, mul_assoc] at he
  have := iwasawa_unique (u := 1) (u' := u)
    (μ := fun i => padicValRat (pr v) (a.1 i)) (μ' := 0)
    (k := diagGL (wP v a) * κ) (k' := k) (by rw [Units.val_one]; exact Local.unip_one) hu
    ((Local.congr _ 0).mul_mem (wP_mem v a) hκ) (congr_anti (Nat.zero_le J) hk)
    (by rw [one_mul, pD_zero, mul_one, he])
  exact congrFun this i

theorem ExactAt.convF {ψ : AdelicGL n → ℂ} {p : ℕ} {β : Fin n → ℂ} (h : ExactAt ψ p β)
    {t : Finset (GL (Fin n) FiniteAdeles)} (c : GL (Fin n) FiniteAdeles → ℂ)
    (ht : ∀ x ∈ t, ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} → localComponent v x = 1) :
    ExactAt (RS.convF t c ψ) p β := by
  classical
  unfold RS.convF
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact RS.ExactAt.zero
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact RS.ExactAt.add (RS.ExactAt.smul (exactAt_rightFinite h (ht x (Finset.mem_insert_self x t)))
      (c x)) (ih fun y hy => ht y (Finset.mem_insert_of_mem hy))

theorem Reach.exactAt {S : Set Place} {φ Φ : AdelicGL n → ℂ} (h : Reach S φ Φ) {p : ℕ}
    {β : Fin n → ℂ} (hφ : ExactAt φ p β) (hS : ∀ v ∈ S, v.asIdeal ≠ Ideal.span {(p : ℤ)}) :
    ExactAt Φ p β := by
  induction h with
  | refl => exact hφ
  | step v hv t c _ ht ih =>
    refine ExactAt.convF ih c fun x hx w hw => ?_
    obtain ⟨k, rfl⟩ := ht x hx
    exact localComponent_liftGL_ne (fun e : w = v => hS v hv (e ▸ hw)) _

theorem ratGL_dP_one {a : PosQ m} (ha : ∀ i, a.1 i = 1) : ratGL m (dP a) = 1 := by
  have hd : dP a = 1 := by
    unfold dP
    have e : (fun i => Units.mk0 (a.1 i) (a.2 i).ne') = (1 : Fin m → ℚˣ) :=
      funext fun i => Units.ext (by simp [ha i])
    rw [e, diagGL_one]
  rw [hd, map_one]

open Classical in
theorem bad_point {r N : ℕ} {Φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hΦ : WhitOK Φ) (hφ' : WhitOK φ') (S : Finset Place) (hSN : ∀ v, pr v < N → v ∈ S)
    (J : Place → ℕ) (hP : ∀ v ∈ S, PLoc v (J v) r Φ φ') (hKΦ : ∀ v ∉ S, KInv v Φ)
    (hKφ' : ∀ v ∉ S, KInv v φ') (a : SPos m N) {κ : GL (Fin m) FiniteAdeles} (hκ : κ ∈ Kf m)
    (y : GL (Fin m) ℝ) :
    whit Φ (JPSS.iota m (r + 1) (y, ratGL m (dP a.1) * κ)) *
        conj (whit φ' (y, ratGL m (dP a.1) * κ)) =
      if ∀ i, a.1.1 i = 1 then
        (badSet S J).indicator
          (fun _ => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1))) κ
      else 0 := by
  obtain ⟨x, hxS, hxw, hF⟩ := ploc_S J y S hP (ratGL m (dP a.1) * κ)
  rw [hF]
  by_cases hB : ratGL m (dP a.1) * κ ∈ badSet S J
  · have ha : ∀ i, a.1.1 i = 1 := fun i => by
      apply eq_one_of_padicValRat (a.1.2 i)
      intro p hp
      have hpv : pr (primesEquiv.symm ⟨p, hp⟩) = p := pr_symm p hp
      by_cases hvS : primesEquiv.symm ⟨p, hp⟩ ∈ S
      · have h1 := hB _ hvS
        rw [map_mul, map_mul] at h1
        rw [← hpv]
        exact val_zero_of_NK (mem_Kf_iff_local.mp hκ _) h1 i
      · have hN : N ≤ p := by
          by_contra hlt
          exact hvS (hSN _ (by rw [hpv]; omega))
        exact a.2 i p hp hN
    have hr1 := ratGL_dP_one ha
    rw [ite_eq_left_of_eq_true _ _ (eq_true ha), Set.indicator_of_mem hB]
    rw [hr1, one_mul] at hB
    rw [Set.indicator_of_mem hB]
    have hxeq : ∀ w ∉ S, localComponent w x = localComponent w κ := fun w hw => by
      rw [hxw w hw, hr1, one_mul]
    have hxK : x ∈ Kf m := mem_Kf_iff_local.mpr fun w => by
      by_cases hw : w ∈ S
      · have e : locG w x = 1 := Units.ext (by rw [val_locG, hxS w hw, Units.val_one])
        rw [e, map_one]
        exact (Local.congr (p := pr w) m 0).one_mem
      · have e : locG w x = locG w κ := Units.ext (by rw [val_locG, val_locG, hxeq w hw])
        rw [e]
        exact mem_Kf_iff_local.mp hκ w
    have e1 : whit Φ (JPSS.iota m (r + 1) (y, x)) = whit Φ (JPSS.iota m (r + 1) (y, 1)) := by
      have hb : blk FiniteAdeles m (r + 1) x ∈ Kf (m + (r + 1)) := mem_Kf_iff_local.mpr fun w => by
        rw [toP_locG_blk]
        exact blk_mem_congr (mem_Kf_iff_local.mp hxK w)
      have hbS : ∀ v ∈ S, localComponent v (blk FiniteAdeles m (r + 1) x) = 1 := fun v hv => by
        rw [localComponent_blk, hxS v hv, map_one]
      rw [← whit_KS hΦ S hKΦ hb hbS (JPSS.iota m (r + 1) (y, 1))]
      show whit Φ (blk ℝ m (r + 1) y, blk FiniteAdeles m (r + 1) x) =
        whit Φ (blk ℝ m (r + 1) y, blk FiniteAdeles m (r + 1) 1 * blk FiniteAdeles m (r + 1) x)
      rw [map_one, one_mul]
    have e2 : whit φ' (y, x) = whit φ' (y, 1) := by
      rw [← whit_KS hφ' S hKφ' hxK hxS ((y, 1) : AdelicGL m)]
      show whit φ' (y, x) = whit φ' (y, 1 * x)
      rw [one_mul]
    rw [e1, e2]
  · rw [Set.indicator_of_notMem hB]
    split_ifs with ha
    · rw [ratGL_dP_one ha, one_mul] at hB
      rw [Set.indicator_of_notMem hB]
    · rfl

theorem iwInt_zero (s : ℂ) : iwInt m (fun _ => 0) s = 0 := by
  simp [iwInt]

theorem cT_one {a : PosQ m} (ha : ∀ i, a.1 i = 1) (s : ℂ) : cT a s = 1 := by
  have hl : logT a = 0 := funext fun i => by simp [logT, ha i]
  simp [cT, hl, rhoB]

theorem jT_bad {r N : ℕ} {Φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hΦ : WhitOK Φ) (hφ' : WhitOK φ') (S : Finset Place) (hSN : ∀ v, pr v < N → v ∈ S)
    (J : Place → ℕ) (hP : ∀ v ∈ S, PLoc v (J v) r Φ φ') (hKΦ : ∀ v ∉ S, KInv v Φ)
    (hKφ' : ∀ v ∉ S, KInv v φ') (a : SPos m N) (s : ℂ) :
    jT m (r + 1) (whit Φ) (whit φ') s a.1 =
      if ∀ i, a.1.1 i = 1 then
        ((iwC (haarB m) : ℝ) : ℂ) * ((haarF m).real ((Kf m : Set (GL (Fin m) FiniteAdeles)) ∩
          badSet S J) : ℂ) * iwInt m (fun y => whit Φ (JPSS.iota m (r + 1) (y, 1)) *
            conj (whit φ' (y, 1))) (s - ((r + 1 : ℕ) : ℂ) / 2)
      else 0 := by
  classical
  have hK : MeasurableSet (Kf m : Set (GL (Fin m) FiniteAdeles)) := isOpen_Kf.measurableSet
  have hBm : MeasurableSet (badSet (n := m) S J) := (isOpen_badSet S J).measurableSet
  set I := iwInt m (fun y => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1)))
    (s - ((r + 1 : ℕ) : ℂ) / 2)
  have hfun : ∀ κ ∈ (Kf m : Set (GL (Fin m) FiniteAdeles)),
      (fun y => whit Φ (JPSS.iota m (r + 1) (y, ratGL m (dP a.1) * κ)) *
        conj (whit φ' (y, ratGL m (dP a.1) * κ))) = fun y =>
        if ∀ i, a.1.1 i = 1 then (badSet S J).indicator
          (fun _ => whit Φ (JPSS.iota m (r + 1) (y, 1)) * conj (whit φ' (y, 1))) κ else 0 :=
    fun κ hκ => funext fun y => bad_point hΦ hφ' S hSN J hP hKΦ hKφ' a hκ y
  unfold jT
  by_cases ha : ∀ i, a.1.1 i = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    have hpt : ∀ κ ∈ (Kf m : Set (GL (Fin m) FiniteAdeles)),
        ((iwC (haarB m) : ℝ) : ℂ) * (cT a.1 (s - ((r + 1 : ℕ) : ℂ) / 2) *
          iwInt m (fun y => whit Φ (JPSS.iota m (r + 1) (y, ratGL m (dP a.1) * κ)) *
            conj (whit φ' (y, ratGL m (dP a.1) * κ))) (s - ((r + 1 : ℕ) : ℂ) / 2)) =
          (badSet S J).indicator (fun _ => ((iwC (haarB m) : ℝ) : ℂ) * I) κ := by
      intro κ hκ
      rw [hfun κ hκ, cT_one ha, one_mul]
      simp only [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      by_cases hκB : κ ∈ badSet S J
      · simp only [Set.indicator_of_mem hκB, I]
      · simp only [Set.indicator_of_notMem hκB, iwInt_zero, mul_zero]
    rw [setIntegral_congr_fun hK hpt, setIntegral_indicator hBm, setIntegral_const, Complex.real_smul]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
    have hpt : ∀ κ ∈ (Kf m : Set (GL (Fin m) FiniteAdeles)),
        ((iwC (haarB m) : ℝ) : ℂ) * (cT a.1 (s - ((r + 1 : ℕ) : ℂ) / 2) *
          iwInt m (fun y => whit Φ (JPSS.iota m (r + 1) (y, ratGL m (dP a.1) * κ)) *
            conj (whit φ' (y, ratGL m (dP a.1) * κ))) (s - ((r + 1 : ℕ) : ℂ) / 2)) = 0 := by
      intro κ hκ
      rw [hfun κ hκ]
      simp only [ite_eq_right_of_eq_false _ _ (eq_false ha), iwInt_zero, mul_zero]
    rw [setIntegral_congr_fun hK hpt, integral_zero]

def smallS (N : ℕ) : Finset Place :=
  ((Set.finite_lt_nat N).preimage pr_injective.injOn).toFinset

theorem mem_smallS {N : ℕ} {v : Place} : v ∈ smallS N ↔ pr v < N := by
  simp [smallS]

end Selberg.Automorphic.JPSS
