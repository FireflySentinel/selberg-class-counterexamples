module

public import SelbergDefinitions.Automorphic.Cusp.Propagate
public import SelbergOrthogonality.Automorphic.Cusp.Spherical
public import SelbergOrthogonality.Automorphic.RS.Coset
public import SelbergOrthogonality.Automorphic.Cusp.Smooth

@[expose] public section

noncomputable section

open Finset Matrix Filter Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def locP (v : Place) : GL (Fin n) FiniteAdeles →* GL (Fin n) ℚ_[pr v] := (toP v).comp (locG v)

def heck (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) (φ : Fn n) : Fn n :=
  ∑ s ∈ S, rightFinite (iota v s) φ

theorem heck_add (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) (φ ψ : Fn n) :
    heck v S (φ + ψ) = heck v S φ + heck v S ψ := by
  simp only [heck, rightFinite_add, Finset.sum_add_distrib]

theorem heck_smul (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) (a : ℂ) (φ : Fn n) :
    heck v S (a • φ) = a • heck v S φ := by
  simp only [heck, rightFinite_smul, Finset.smul_sum]

theorem heck_sub (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) (φ ψ : Fn n) :
    heck v S (φ - ψ) = heck v S φ - heck v S ψ := by
  simp only [heck, rightFinite_sub, Finset.sum_sub_distrib]

theorem heck_zero (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) : heck v S (0 : Fn n) = 0 := by
  simp only [heck, rightFinite_zero, Finset.sum_const_zero]

theorem heck_mem {Y : Submodule ℂ (Fn n)} (hY : FinStable Y) (v : Place)
    (S : Finset (GL (Fin n) ℚ_[pr v])) {φ : Fn n} (hφ : φ ∈ Y) : heck v S φ ∈ Y :=
  Y.sum_mem fun _ _ => hY φ hφ _

theorem heck_heck (v : Place) (R S : Finset (GL (Fin n) ℚ_[pr v])) (φ : Fn n) :
    heck v R (heck v S φ) = ∑ r ∈ R, ∑ s ∈ S, rightFinite (iota v (r * s)) φ := by
  simp only [heck, rightFinite_sum, rightFinite_rightFinite, map_mul]

theorem iota_mem {v : Place} {κ : GL (Fin n) ℚ_[pr v]} (hκ : κ ∈ congr (p := pr v) n 0) :
    iota v κ ∈ localMaximalCompact v :=
  liftGL_mem_Kv v hκ

theorem quot_inv {Y : Submodule ℂ (Fn n)} (hY : FinStable Y) {v : Place} {φ : Fn n}
    (hφ : InvariantModulo Y (localMaximalCompact v) φ) (g : GL (Fin n) ℚ_[pr v])
    {k : GL (Fin n) ℚ_[pr v]} (hk : k ∈ congr (p := pr v) n 0) :
    Y.mkQ (rightFinite (iota v (g * k)) φ) = Y.mkQ (rightFinite (iota v g) φ) := by
  rw [← sub_eq_zero, ← map_sub, map_mul, ← rightFinite_rightFinite, ← rightFinite_sub,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hY _ (hφ _ (iota_mem hk)) _

theorem heck_comm_mod {Y : Submodule ℂ (Fn n)} (hY : FinStable Y) {v : Place}
    {A B : Set (GL (Fin n) ℚ_[pr v])} (hA : BiInv (congr n 0) A) (hB : BiInv (congr n 0) B)
    {R S : Finset (GL (Fin n) ℚ_[pr v])} (hR : IsReps (congr n 0) A R)
    (hS : IsReps (congr n 0) B S) {φ : Fn n} (hφ : InvariantModulo Y (localMaximalCompact v) φ) :
    heck v R (heck v S φ) - heck v S (heck v R φ) ∈ Y := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero, heck_heck,
    heck_heck, map_sum, map_sum]
  simp only [map_sum]
  exact hecke_comm_padic hA hB hR hS (fun g => Y.mkQ (rightFinite (iota v g) φ))
    fun g k hk => quot_inv hY hφ g hk

open Classical in
theorem heck_avg {Y : Submodule ℂ (Fn n)} (hY : FinStable Y) {v : Place} {φ : Fn n}
    (hφ : InvariantModulo Y (localMaximalCompact v) φ) (g : GL (Fin n) ℚ_[pr v])
    {N : Subgroup (GL (Fin n) ℚ_[pr v])} (hN : ∀ u ∈ N, g⁻¹ * u * g ∈ congr (p := pr v) n 0)
    {Q S : Finset (GL (Fin n) ℚ_[pr v])} (hQ : IsReps N (congr (p := pr v) n 0 : Set _) Q)
    (hS : IsReps (congr n 0) (dcoset (congr n 0) g) S) :
    heck v Q (rightFinite (iota v g) φ) -
      (Q.filter fun q => g⁻¹ * q * g ∈ congr (p := pr v) n 0).card • heck v S φ ∈ Y := by
  classical
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero, map_nsmul]
  simp only [heck, map_sum, rightFinite_rightFinite, ← map_mul]
  convert sum_avg hN hQ hS (fun x => Y.mkQ (rightFinite (iota v x) φ))
    (fun x k hk => quot_inv hY hφ x hk)

theorem heck_const {Y : Submodule ℂ (Fn n)} {v : Place} {φ : Fn n}
    (hφ : InvariantModulo Y (localMaximalCompact v) φ) {Q : Finset (GL (Fin n) ℚ_[pr v])}
    (hQ : ∀ q ∈ Q, q ∈ congr (p := pr v) n 0) : heck v Q φ - Q.card • φ ∈ Y := by
  rw [heck, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact Y.sum_mem fun q hq => hφ _ (iota_mem (hQ q hq))

theorem ofP_toP (v : Place) (g : GL (Fin n) (Loc v)) : ofP v (toP v g) = g := by
  ext i j
  simp [toP, ofP]

theorem locP_iota (v : Place) (x : GL (Fin n) ℚ_[pr v]) : locP v (iota v x) = x := by
  simp only [locP, iota, MonoidHom.comp_apply, locG_liftGL, toP_ofP]

theorem iota_locP {v : Place} {h : GL (Fin n) FiniteAdeles}
    (hh : ∀ w, w ≠ v → localComponent w h = 1) : iota v (locP v h) = h := by
  simp only [iota, locP, MonoidHom.comp_apply, ofP_toP]
  ext1
  refine matrix_ext_loc fun w => ?_
  by_cases hw : w = v
  · subst hw
    rw [loc_liftGL_self]
    rfl
  · rw [← localComponent_eq_loc, ← localComponent_eq_loc, hh w hw]
    exact localComponent_liftGL_ne hw _

theorem commute_away {v : Place} {h : GL (Fin n) FiniteAdeles}
    (hh : localComponent v h = 1) (x : GL (Fin n) ℚ_[pr v]) : iota v x * h = h * iota v x := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [Units.val_mul, Units.val_mul, loc_mul, loc_mul, ← localComponent_eq_loc,
    ← localComponent_eq_loc]
  by_cases hw : w = v
  · subst hw
    rw [hh, Matrix.mul_one, Matrix.one_mul]
  · rw [show localComponent w (iota v x) = 1 from localComponent_liftGL_ne hw _, Matrix.mul_one,
      Matrix.one_mul]

theorem split_v (v : Place) (h : GL (Fin n) FiniteAdeles) :
    h = iota v (locP v h) * cutGL {v}ᶜ h ∧ localComponent v (cutGL {v}ᶜ h) = 1 := by
  have hc : ∀ w, w ≠ v → localComponent w (cutGL {v} h) = 1 := by
    intro w hw
    rw [localComponent_eq_loc, loc_cutGL]
    simp [hw]
  have e0 : locP v (cutGL {v} h) = locP v h := by
    simp only [locP, MonoidHom.comp_apply]
    congr 1
    ext1
    show loc v ((cutGL {v} h : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) =
      loc v (h : Matrix (Fin n) (Fin n) FiniteAdeles)
    rw [loc_cutGL]
    simp
  have e1 : cutGL {v} h = iota v (locP v h) := by rw [← e0, iota_locP hc]
  refine ⟨by rw [← e1, cutGL_mul_cutGL_compl], ?_⟩
  rw [localComponent_eq_loc, loc_cutGL]
  simp

theorem lieDeriv_sum_mem {Z : Submodule ℂ (Fn n)} (hs : ∀ φ ∈ Z, LieSmooth φ)
    (X : Matrix (Fin n) (Fin n) ℝ) {ι : Type*} (s : Finset ι) (F : ι → Fn n)
    (hF : ∀ i ∈ s, F i ∈ Z) : lieDeriv X (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv X (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lieDeriv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lieDeriv_add (hs _ (hF a (mem_insert_self a s)))
        (hs _ (Z.sum_mem fun i hi => hF i (mem_insert_of_mem hi))),
      ih fun i hi => hF i (mem_insert_of_mem hi)]

theorem heck_lie {Z : Submodule ℂ (Fn n)} (hZ : FinStable Z) (hs : ∀ φ ∈ Z, LieSmooth φ)
    (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) (X : Matrix (Fin n) (Fin n) ℝ) {ψ : Fn n}
    (hψ : ψ ∈ Z) : lieDeriv X (heck v S ψ) = heck v S (lieDeriv X ψ) := by
  rw [heck, lieDeriv_sum_mem hs X _ _ fun s _ => hZ ψ hψ _]
  rfl

theorem heck_real (v : Place) (S : Finset (GL (Fin n) ℚ_[pr v])) (k : GL (Fin n) ℝ) (ψ : Fn n) :
    rightReal k (heck v S ψ) = heck v S (rightReal k ψ) := by
  funext x
  simp only [heck, rightReal, Finset.sum_apply]
  rfl

theorem heck_fin {v : Place} {h : GL (Fin n) FiniteAdeles} (hh : localComponent v h = 1)
    (S : Finset (GL (Fin n) ℚ_[pr v])) (ψ : Fn n) :
    rightFinite h (heck v S ψ) = heck v S (rightFinite h ψ) := by
  rw [heck, rightFinite_sum, heck]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rightFinite_rightFinite, rightFinite_rightFinite, commute_away hh]

theorem heck_reps_eq {Y : Submodule ℂ (Fn n)} (hY : FinStable Y) {v : Place}
    {A : Set (GL (Fin n) ℚ_[pr v])} {R R' : Finset (GL (Fin n) ℚ_[pr v])}
    (hR : IsReps (congr n 0) A R) (hR' : IsReps (congr n 0) A R') {φ : Fn n}
    (hφ : InvariantModulo Y (localMaximalCompact v) φ) : heck v R φ - heck v R' φ ∈ Y := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero, heck, heck,
    map_sum, map_sum]
  exact sum_reps_eq hR hR' (fun g => Y.mkQ (rightFinite (iota v g) φ)) fun g k hk => quot_inv hY hφ g hk

theorem propagate {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y) {v : Place}
    {A : Set (GL (Fin n) ℚ_[pr v])} (hA : BiInv (congr n 0) A) {R : Finset (GL (Fin n) ℚ_[pr v])}
    (hR : IsReps (congr n 0) A R) (c : ℂ) {φ₀ : Fn n} (h0 : φ₀ ∈ Z) (h0Y : φ₀ ∉ Y)
    (h0K : InvariantModulo Y (localMaximalCompact v) φ₀) (h0e : heck v R φ₀ - c • φ₀ ∈ Y)
    {φ : Fn n} (hφ : φ ∈ Z) (hφK : InvariantModulo Y (localMaximalCompact v) φ) :
    heck v R φ - c • φ ∈ Y := by
  classical
  have hZ := hP.stableZ
  have hY := hP.stableY
  have hs := hP.smooth
  choose Q hQ using fun m : ℕ => exists_reps_congr (p := pr v) (m := n) m
  let E : GL (Fin n) ℚ_[pr v] → ℕ → Fn n → Fn n := fun g m ψ =>
    heck v R (heck v (Q m) (rightFinite (iota v g) ψ)) -
      c • heck v (Q m) (rightFinite (iota v g) ψ)
  have Eadd : ∀ g m ψ ψ', E g m (ψ + ψ') = E g m ψ + E g m ψ' := by
    intro g m ψ ψ'
    simp only [E, rightFinite_add, heck_add, smul_add]
    abel
  have Esmul : ∀ g m (a : ℂ) ψ, E g m (a • ψ) = a • E g m ψ := by
    intro g m a ψ
    simp only [E, rightFinite_smul, heck_smul, smul_sub, smul_smul, mul_comm c a]
  have Ezero : ∀ g m, E g m 0 = 0 := by
    intro g m
    simp only [E, rightFinite_zero, heck_zero, smul_zero, sub_zero]
  let U : Submodule ℂ (Fn n) :=
    { carrier := {ψ | ψ ∈ Z ∧ ∀ g, ∀ᶠ m in atTop, E g m ψ ∈ Y}
      add_mem' := fun {a b} ha hb => ⟨Z.add_mem ha.1 hb.1, fun g =>
        ((ha.2 g).and (hb.2 g)).mono fun m h => by rw [Eadd]; exact Y.add_mem h.1 h.2⟩
      zero_mem' := ⟨Z.zero_mem, fun g => Eventually.of_forall fun m => by
        rw [Ezero]; exact Y.zero_mem⟩
      smul_mem' := fun a ψ hψ => ⟨Z.smul_mem a hψ.1, fun g =>
        (hψ.2 g).mono fun m h => by rw [Esmul]; exact Y.smul_mem a h⟩ }
  have memU : ∀ ψ, ψ ∈ U ↔ ψ ∈ Z ∧ ∀ g, ∀ᶠ m in atTop, E g m ψ ∈ Y := fun ψ => Iff.rfl
  have hYU : Y ≤ U := fun ψ hψ => (memU ψ).mpr ⟨hP.lt.le hψ, fun g => Eventually.of_forall
    fun m => Y.sub_mem (heck_mem hY.1 v R (heck_mem hY.1 v _ (hY.1 ψ hψ _)))
      (Y.smul_mem c (heck_mem hY.1 v _ (hY.1 ψ hψ _)))⟩
  have hUZ : U ≤ Z := fun ψ hψ => ((memU ψ).mp hψ).1
  have hEZ : ∀ g m ψ, ψ ∈ Z → heck v (Q m) (rightFinite (iota v g) ψ) ∈ Z := fun g m ψ hψ =>
    Z.sum_mem fun _ _ => hZ.1 _ (hZ.1 ψ hψ _) _
  have stab_away : ∀ ψ ∈ U, ∀ h, localComponent v h = 1 → rightFinite h ψ ∈ U := by
    intro ψ hψ h hh
    obtain ⟨hψZ, hψE⟩ := (memU ψ).mp hψ
    refine (memU _).mpr ⟨hZ.1 ψ hψZ h, fun g => (hψE g).mono fun m hm => ?_⟩
    have e : E g m (rightFinite h ψ) = rightFinite h (E g m ψ) := by
      simp only [E, rightFinite_sub, rightFinite_smul, heck_fin hh, rightFinite_rightFinite,
        commute_away hh]
    rw [e]
    exact hY.1 _ hm h
  have stab_loc : ∀ ψ ∈ U, ∀ x, rightFinite (iota v x) ψ ∈ U := by
    intro ψ hψ x
    obtain ⟨hψZ, hψE⟩ := (memU ψ).mp hψ
    refine (memU _).mpr ⟨hZ.1 ψ hψZ _, fun g => (hψE (g * x)).mono fun m hm => ?_⟩
    have e : E g m (rightFinite (iota v x) ψ) = E (g * x) m ψ := by
      simp only [E, rightFinite_rightFinite, map_mul]
    rw [e]
    exact hm
  have hUs : IsStable U := by
    refine ⟨fun ψ hψ h => ?_, fun ψ hψ k hk => ?_, fun ψ hψ X => ?_⟩
    · obtain ⟨e, hv⟩ := split_v v h
      rw [e, ← rightFinite_rightFinite]
      exact stab_loc _ (stab_away ψ hψ _ hv) _
    · obtain ⟨hψZ, hψE⟩ := (memU ψ).mp hψ
      refine (memU _).mpr ⟨hZ.2.1 ψ hψZ k hk, fun g => (hψE g).mono fun m hm => ?_⟩
      have e : E g m (rightReal k ψ) = rightReal k (E g m ψ) := by
        have hcomm : rightFinite (iota v g) (rightReal k ψ) = rightReal k (rightFinite (iota v g) ψ) := rfl
        simp only [E, hcomm, ← heck_real]
        rfl
      rw [e]
      exact hY.2.1 _ hm k hk
    · obtain ⟨hψZ, hψE⟩ := (memU ψ).mp hψ
      refine (memU _).mpr ⟨hZ.2.2 ψ hψZ X, fun g => (hψE g).mono fun m hm => ?_⟩
      have h1 := hEZ g m ψ hψZ
      have h2 : heck v R (heck v (Q m) (rightFinite (iota v g) ψ)) ∈ Z :=
        Z.sum_mem fun _ _ => hZ.1 _ h1 _
      have e : E g m (lieDeriv X ψ) = lieDeriv X (E g m ψ) := by
        simp only [E]
        rw [lieDeriv_sub (hs _ h2) (hs _ (Z.smul_mem c h1)), lieDeriv_smul,
          heck_lie hZ.1 hs v R X h1, heck_lie hZ.1 hs v _ X (hZ.1 ψ hψZ _)]
        rfl
      rw [e]
      exact hY.2.2 _ hm X
  have h0U : φ₀ ∈ U := by
    refine (memU _).mpr ⟨h0, fun g => ?_⟩
    obtain ⟨m₀, hm₀⟩ := exists_conj_congr (p := pr v) (m := n) g
    obtain ⟨S, hS⟩ := exists_reps_dcoset (p := pr v) (m := n) g
    refine eventually_atTop.mpr ⟨m₀, fun m hm => ?_⟩
    set a := heck v (Q m) (rightFinite (iota v g) φ₀)
    set N := ((Q m).filter fun q => g⁻¹ * q * g ∈ congr (p := pr v) n 0).card
    set w := heck v S φ₀
    have hab : a - N • w ∈ Y := heck_avg hY.1 h0K g (hm₀ m hm) (hQ m) hS
    have h1 : heck v R a - c • a - (heck v R (N • w) - c • (N • w)) ∈ Y := by
      have e : heck v R a - c • a - (heck v R (N • w) - c • (N • w)) =
          heck v R (a - N • w) - c • (a - N • w) := by
        rw [heck_sub, smul_sub]
        abel
      rw [e]
      exact Y.sub_mem (heck_mem hY.1 v R hab) (Y.smul_mem c hab)
    have h2 : heck v R (N • w) - c • (N • w) ∈ Y := by
      have eb : N • w = (N : ℂ) • w := (Nat.cast_smul_eq_nsmul ℂ N w).symm
      rw [eb, heck_smul, smul_comm c (N : ℂ) w, ← smul_sub]
      refine Y.smul_mem _ ?_
      have e : heck v R w - c • w = (heck v R (heck v S φ₀) - heck v S (heck v R φ₀)) +
          heck v S (heck v R φ₀ - c • φ₀) := by
        rw [heck_sub, heck_smul]
        abel
      rw [e]
      exact Y.add_mem (heck_comm_mod hY.1 hA (biInv_dcoset g) hR hS h0K) (heck_mem hY.1 v S h0e)
    have := Y.add_mem h1 h2
    rwa [sub_add_cancel] at this
  have hUeq : U = Z := by
    rcases hP.irred U hUs hYU hUZ with h | h
    · exact absurd (h ▸ h0U) h0Y
    · exact h
  have hφU : φ ∈ U := hUeq ▸ hφ
  obtain ⟨m, hm⟩ := (((memU φ).mp hφU).2 1).exists
  have e1 : rightFinite (iota v 1) φ = φ := by rw [map_one, rightFinite_one]
  simp only [E, e1] at hm
  have hd : heck v (Q m) φ - (Q m).card • φ ∈ Y := heck_const hφK fun q hq => (hQ m).1 q hq
  have h3 : heck v R ((Q m).card • φ) - c • ((Q m).card • φ) ∈ Y := by
    have e : heck v R ((Q m).card • φ) - c • ((Q m).card • φ) =
        (heck v R (heck v (Q m) φ) - c • heck v (Q m) φ) -
          (heck v R (heck v (Q m) φ - (Q m).card • φ) - c • (heck v (Q m) φ - (Q m).card • φ)) := by
      rw [heck_sub, smul_sub]
      abel
    rw [e]
    exact Y.sub_mem hm (Y.sub_mem (heck_mem hY.1 v R hd) (Y.smul_mem c hd))
  have hN : ((Q m).card : ℂ) ≠ 0 := by
    obtain ⟨q, hq, -⟩ := (hQ m).2 1 (one_mem _)
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hq.1)
  rw [← Nat.cast_smul_eq_nsmul ℂ, heck_smul, smul_comm c ((Q m).card : ℂ) φ, ← smul_sub] at h3
  have := Y.smul_mem ((Q m).card : ℂ)⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ hN, one_smul] at this

theorem away_of_dcoset {v : Place} {k : ℕ} {h : GL (Fin n) FiniteAdeles}
    (hh : h ∈ heckeDoubleCoset v (pr v) k) : ∀ w, w ≠ v → localComponent w h = 1 := by
  obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hh
  intro w hw
  rw [localComponent_mul', localComponent_mul', h1.1 w hw, h2.1 w hw, ht.1 w hw, Matrix.mul_one,
    Matrix.mul_one]

open Classical in
theorem cosetReps_local {v : Place} {k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v (pr v) k R) :
    IsReps (congr n 0) (dcoset (congr n 0) (pN (p := pr v) (ind (tS n k)))) (R.image (locP v)) ∧
      ∀ φ : Fn n, ∑ r ∈ R, rightFinite r φ = heck v (R.image (locP v)) φ := by
  have hinj : Set.InjOn (locP v) (R : Set (GL (Fin n) FiniteAdeles)) := by
    intro r hr r' hr' e
    rw [← iota_locP (away_of_dcoset (hR.1 r (Finset.mem_coe.mp hr))),
      ← iota_locP (away_of_dcoset (hR.1 r' (Finset.mem_coe.mp hr'))), e]
  refine ⟨⟨fun x hx => ?_, fun a ha => ?_⟩, fun φ => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hR.1 r hr
    refine ⟨locP v κ₁, ((mem_Kv_iff v κ₁).mp h1).2, locP v κ₂, ((mem_Kv_iff v κ₂).mp h2).2, ?_⟩
    rw [map_mul, map_mul]
    congr 2
    exact locT v ht
  · obtain ⟨κ₁, h1, κ₂, h2, rfl⟩ := ha
    have hg : iota v (κ₁ * pN (p := pr v) (ind (tS n k)) * κ₂) ∈ heckeDoubleCoset v (pr v) k :=
      ⟨iota v κ₁, iota_mem h1, iota v κ₂, iota_mem h2, _, heckeT_mem v k, by
        rw [map_mul, map_mul]; rfl⟩
    obtain ⟨r, ⟨hr, hrK⟩, hu⟩ := hR.2 _ hg
    refine ⟨locP v r, ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, ?_⟩, fun y ⟨hy, hyK⟩ => ?_⟩
    · have : locP v (r⁻¹ * iota v (κ₁ * pN (p := pr v) (ind (tS n k)) * κ₂)) ∈ congr n 0 :=
        ((mem_Kv_iff v _).mp hrK).2
      rwa [show locP v (r⁻¹ * iota v (κ₁ * pN (p := pr v) (ind (tS n k)) * κ₂)) =
        (locP v r)⁻¹ * (κ₁ * pN (p := pr v) (ind (tS n k)) * κ₂) by rw [map_mul, map_inv, locP_iota]]
        at this
    · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy
      have e : r' = r := by
        refine hu r' ⟨hr', ?_⟩
        rw [← iota_locP (away_of_dcoset (hR.1 r' hr')), ← map_inv, ← map_mul]
        exact iota_mem hyK
      rw [e]
  · rw [heck, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [iota_locP (away_of_dcoset (hR.1 r hr))]

theorem satakeAt_of_eigen {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y) {p : ℕ} {β : Fin n → ℂ}
    {φ₀ : Fn n} (h0 : φ₀ ∈ Z) (h0Y : φ₀ ∉ Y)
    (h0K : ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      InvariantModulo Y (localMaximalCompact v) φ₀)
    (h0e : ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ R : Finset (GL (Fin n) FiniteAdeles), IsCosetReps v p k R ∧
        (∑ r ∈ R, rightFinite r φ₀) - ((((p : ℝ) ^ ((k * (n - k) : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
          (univ.val.map β).esymm k) • φ₀ ∈ Y) :
    SatakeAt Z Y p β := by
  classical
  refine ⟨fun v hv => ⟨φ₀, h0, h0Y, h0K v hv⟩, fun v hv φ hφ hφK k hk1 hkn R hR => ?_⟩
  obtain ⟨R₀, hR₀, he⟩ := h0e v hv k hk1 hkn
  obtain rfl := pr_eq hv
  obtain ⟨L, hL⟩ := cosetReps_local hR
  obtain ⟨L₀, hL₀⟩ := cosetReps_local hR₀
  rw [hL₀] at he
  rw [hL]
  have he' := Submodule.add_mem _ (heck_reps_eq hP.stableY.1 L L₀ (h0K v hv)) he
  rw [sub_add_sub_cancel] at he'
  exact propagate hP (biInv_dcoset _) L _ h0 h0Y (h0K v hv) he' hφ hφK

end Selberg.Automorphic.Cusp
