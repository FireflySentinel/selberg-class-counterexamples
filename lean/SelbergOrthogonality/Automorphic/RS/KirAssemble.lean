module

public import SelbergOrthogonality.Automorphic.RS.PairCls
public import SelbergOrthogonality.Automorphic.RS.KirHurwitz
public import SelbergOrthogonality.Automorphic.RS.KirRed
public import SelbergOrthogonality.Automorphic.Arch.KirAct
public import SelbergOrthogonality.Automorphic.Unramified

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped SchwartzMap ComplexOrder ENNReal ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.Measure Selberg.Automorphic.Cusp Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce IsDedekindDomain Rat.HeightOneSpectrum

section Strong

variable {n : ℕ}

theorem exactAt_rightFinite_int {φ : AdelicGL n → ℂ} {p : ℕ} {β : Fin n → ℂ} (h : ExactAt φ p β)
    {x : GL (Fin n) FiniteAdeles}
    (hx : ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      IsIntMat (loc v (x : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
        IsIntMat (loc v ((x⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles))) :
    ExactAt (Selberg.rightFinite x φ) p β := by
  classical
  intro v hv
  set k := cutGL ({v} : Set Place) x with hkdef
  set x' := cutGL ({v} : Set Place)ᶜ x with hx'def
  have hx' : x' * k = x := by
    have := cutGL_mul_cutGL_compl (({v} : Set Place)ᶜ) x
    rwa [compl_compl] at this
  have hk : k ∈ localMaximalCompact v := by
    refine ⟨fun w hw => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [localComponent_eq_loc, hkdef, loc_cutGL, ite_eq_right (by simpa using hw)]
    · rw [localComponent_eq_loc, hkdef, loc_cutGL, ite_eq_left (Set.mem_singleton v)]
      exact (hx v hv).1 i j
    · rw [localComponent_eq_loc, hkdef, ← map_inv, loc_cutGL, ite_eq_left (Set.mem_singleton v)]
      exact (hx v hv).2 i j
  have e : Selberg.rightFinite x φ = Selberg.rightFinite x' φ := by
    funext g
    show φ (g.1, g.2 * x) = φ (g.1, g.2 * x')
    rw [← hx', ← mul_assoc]
    exact congrFun ((h v hv).1 k hk) (g.1, g.2 * x')
  rw [e]
  refine exactAt_rightFinite h (fun w hw => ?_) v hv
  have hwv : w = v := HeightOneSpectrum.ext (hw.trans hv.symm)
  subst hwv
  rw [localComponent_eq_loc, hx'def, loc_cutGL, ite_eq_right (by simp)]

theorem eventually_exactAt_rightFinite {φ : AdelicGL n → ℂ} {β : ℕ → Fin n → ℂ}
    (hE : ∀ᶠ p in atTop, p.Prime → ExactAt φ p (β p)) (x : GL (Fin n) FiniteAdeles) :
    ∀ᶠ p in atTop, p.Prime → ExactAt (Selberg.rightFinite x φ) p (β p) := by
  have hev : ∀ᶠ v in cofinite, IsIntMat (loc v (x : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
      IsIntMat (loc v ((x⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) :=
    (eventually_isIntMat_loc _).and (eventually_isIntMat_loc _)
  filter_upwards [hE, eventually_prime_of_cofinite hev] with p hp hq hpr
  exact exactAt_rightFinite_int (hp hpr) hq

theorem exists_one_ne {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    (hn : 0 < n) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0)
    {τ : ℝ} (hτ : UnitCentral τ ψ) {β : ℕ → Fin n → ℂ}
    (hE : ∀ᶠ p in atTop, p.Prime → ExactAt ψ p (β p)) :
    ∃ ψ' ∈ V, (∀ Q : Submodule ℂ (AdelicGL n → ℂ), IsStable Q → ψ ∈ Q → ψ' ∈ Q) ∧
      (∃ y, whit ψ' (y, 1) ≠ 0) ∧ UnitCentral τ ψ' ∧
      ∀ᶠ p in atTop, p.Prime → ExactAt ψ' p (β p) := by
  obtain ⟨g, hg⟩ := exists_whit_ne hn (hVW.1 ψ hψ).whitOK (hc ψ hψ)
    (hVW.1 ψ hψ).toSmoothAuto.realSmooth hψ0
  refine ⟨Selberg.rightFinite g.2 ψ, hVW.2.1.1 ψ hψ g.2, fun Q hQ hψQ => hQ.1 ψ hψQ g.2,
    ⟨g.1, ?_⟩, hτ.rightFinite g.2, eventually_exactAt_rightFinite hE g.2⟩
  rw [whit_rightFinite, one_mul]
  exact hg

end Strong

section Cas

variable {n : ℕ}

theorem foldr_mem {U : Submodule ℂ (AdelicGL n → ℂ)}
    (hU : ∀ Z ∈ U, ∀ X, Selberg.lieDeriv X Z ∈ U) :
    ∀ L : List ((AdelicGL n → ℂ) → AdelicGL n → ℂ), (∀ D ∈ L, ∃ X, D = Selberg.lieDeriv X) →
      ∀ Z ∈ U, L.foldr (fun D acc => D ∘ acc) id Z ∈ U
  | [], _, Z, hZ => hZ
  | D :: L, hL, Z, hZ => by
    obtain ⟨X, rfl⟩ := hL D List.mem_cons_self
    exact hU _ (foldr_mem hU L (fun D' hD' => hL D' (List.mem_cons_of_mem _ hD')) Z hZ) X

theorem casimir_mem_of_lie {U : Submodule ℂ (AdelicGL n → ℂ)}
    (hU : ∀ Z ∈ U, ∀ X, Selberg.lieDeriv X Z ∈ U) {Z : AdelicGL n → ℂ} (hZ : Z ∈ U) (k : ℕ) :
    Selberg.casimir k Z ∈ U :=
  U.sum_mem fun i _ => foldr_mem hU _ (fun D hD => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hD
    exact ⟨_, rfl⟩) Z hZ

theorem exists_zEig_good {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    (hn : 1 ≤ n) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0) {τ : ℝ} (hτ : UnitCentral τ ψ)
    {β : ℕ → Fin n → ℂ} (hE : ∀ᶠ p in atTop, p.Prime → ExactAt ψ p (β p)) :
    ∃ c : ℕ → ℂ, ∃ ψ' ∈ Arch.KirLie.zEig V c, ψ' ≠ 0 ∧ UnitCentral τ ψ' ∧
      ∀ᶠ p in atTop, p.Prime → ExactAt ψ' p (β p) := by
  obtain ⟨c, ψ', hz, h0, hcas⟩ := Arch.KirLie.exists_zEig_of hn hVW hψ hψ0
  let U : Submodule ℂ (AdelicGL n → ℂ) :=
    { carrier := {Z | Z ∈ V ∧ UnitCentral τ Z ∧ ∀ᶠ p in atTop, p.Prime → ExactAt Z p (β p)}
      add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, ha.2.1.add hb.2.1, by
        filter_upwards [ha.2.2, hb.2.2] with p h1 h2 hp
        exact ExactAt.add (h1 hp) (h2 hp)⟩
      zero_mem' := ⟨V.zero_mem, UnitCentral.zero τ, Eventually.of_forall fun _ _ => ExactAt.zero⟩
      smul_mem' := fun a _ ha => ⟨V.smul_mem a ha.1, ha.2.1.smul a, by
        filter_upwards [ha.2.2] with p h1 hp
        exact ExactAt.smul (h1 hp) a⟩ }
  have hUl : ∀ Z ∈ U, ∀ X, Selberg.lieDeriv X Z ∈ U := fun Z hZ X =>
    ⟨hVW.2.1.2.2 Z hZ.1 X, hZ.2.1.lieDeriv X, by
      filter_upwards [hZ.2.2] with p h1 hp
      exact exactAt_lieDeriv (hVW.1 Z hZ.1).realSmooth (h1 hp) X⟩
  have hle : Arch.KirLie.casSpan ψ ≤ U :=
    Arch.KirLie.casSpan_le ⟨hψ, hτ, hE⟩ fun Z hZ k _ _ => casimir_mem_of_lie hUl hZ k
  exact ⟨c, ψ', hz, h0, (hle hcas).2.1, (hle hcas).2.2⟩

end Cas

section Cut2

variable {m : ℕ}

theorem vec_shape_at {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (v : Place)
    {k₀ : GL (Fin (m + 1)) ℚ_[pr v]} (hk₀ : vecW φ v k₀ ≠ 0) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → 1 ≤ J → ∃ W ∈ vecSpan φ v,
      (∀ h, ∀ k ∈ congr (p := pr v) m J, W (emb (h * k)) = W (emb h)) ∧
      (∀ h, W (emb h) ≠ 0 → h ∈ NK m J) ∧ ∃ M : ℕ, M ≠ 0 ∧ W 1 = M • vecW φ v k₀ := by
  have hW₀ : (fun h => vecW φ v (h * k₀)) ∈ vecSpan φ v :=
    Submodule.subset_span (Set.mem_range_self k₀)
  obtain ⟨J₀, hJ₀⟩ := (locInv_vec hφ v k₀).1.congr_le
  refine ⟨J₀, fun J hJ hJ1 => ?_⟩
  obtain ⟨W, hW, hfinv, hfsupp, -, M, hM0, hM⟩ := exists_whittaker_shape stdChar_std
    (vecSpan_wspace hφ v) hJ1 hW₀ (fun h k hk => hJ₀ h k (congr_anti hJ hk)) (by simpa using hk₀)
  exact ⟨W, hW, hfinv, hfsupp, M, hM0, by simpa using hM⟩

theorem cut_place_at {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (v : Place)
    {g₀ : AdelicGL (m + 1)} (hg₀ : localComponent v g₀.2 = 1) (hne : whit φ g₀ ≠ 0) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → 1 ≤ J →
      ∃ t : Finset (GL (Fin (m + 1)) FiniteAdeles), ∃ c : GL (Fin (m + 1)) FiniteAdeles → ℂ,
        (∀ x ∈ t, ∃ k : GL (Fin (m + 1)) ℚ_[pr v], x = liftGL v (ofP v k)) ∧
        ∃ M : ℕ, M ≠ 0 ∧
          (∀ g : AdelicGL (m + 1), localComponent v g.2 = 1 →
            whit (convF t c φ) g = M * whit φ g) ∧
          CutAt v J (convF t c φ) := by
  have hk₀ : vecW φ v 1 ≠ 0 := fun H => hne (by
    have := congrFun H ⟨g₀, hg₀⟩
    rw [whit_vec v g₀]
    exact this)
  obtain ⟨J₀, hJ₀⟩ := vec_shape_at hφ v hk₀
  refine ⟨J₀, fun J hJ hJ1 => ?_⟩
  obtain ⟨W, hW, hinv, hsupp, M, hM0, hM⟩ := hJ₀ J hJ hJ1
  obtain ⟨t, c, ht, hWt⟩ := vec_convF hφ v hW
  refine ⟨t, c, ht, M, hM0, fun g hg => ?_, fun g hg h hne' => ?_, fun g hg h k hk => ?_⟩
  · rw [whit_vec v g, ← hWt 1 ⟨g, hg⟩, hM, whit_vec v g]
    show (M • vecW φ v 1) ⟨g, hg⟩ = _
    rw [Pi.smul_apply, nsmul_eq_mul]
    rfl
  · refine hsupp h fun H => hne' ?_
    have := congrFun H ⟨g, hg⟩
    rw [hWt] at this
    exact this
  · have := congrFun (hinv h k hk) ⟨g, hg⟩
    rw [hWt, hWt] at this
    exact this

theorem cut_S₂ {φ φ' : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ') (S : Finset Place)
    {g₀ g₀' : AdelicGL (m + 1)} (hg₀ : ∀ v ∈ S, localComponent v g₀.2 = 1)
    (hg₀' : ∀ v ∈ S, localComponent v g₀'.2 = 1) (hne : whit φ g₀ ≠ 0) (hne' : whit φ' g₀' ≠ 0) :
    ∃ Φ Φ', Reach (S : Set Place) φ Φ ∧ Reach (S : Set Place) φ' Φ' ∧ WhitOK Φ ∧ WhitOK Φ' ∧
      ∃ M M' : ℕ, M ≠ 0 ∧ M' ≠ 0 ∧
      (∀ g : AdelicGL (m + 1), (∀ v ∈ S, localComponent v g.2 = 1) → whit Φ g = M * whit φ g) ∧
      (∀ g : AdelicGL (m + 1), (∀ v ∈ S, localComponent v g.2 = 1) →
        whit Φ' g = M' * whit φ' g) ∧
      ∀ v ∈ S, ∃ J : ℕ, 1 ≤ J ∧ CutAt v J Φ ∧ CutAt v J Φ' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨φ, φ', Reach.refl, Reach.refl, hφ, hφ', 1, 1, one_ne_zero, one_ne_zero,
      fun g _ => by rw [Nat.cast_one, one_mul], fun g _ => by rw [Nat.cast_one, one_mul],
      fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v S hvS ih =>
    obtain ⟨Φ₁, Φ₁', hF₁, hF₁', hΦ₁, hΦ₁', M₁, M₁', hM₁0, hM₁0', hM₁, hM₁', hC₁⟩ :=
      ih (fun w hw => hg₀ w (Finset.mem_insert_of_mem hw))
        (fun w hw => hg₀' w (Finset.mem_insert_of_mem hw))
    have hne₁ : whit Φ₁ g₀ ≠ 0 := by
      rw [hM₁ g₀ fun w hw => hg₀ w (Finset.mem_insert_of_mem hw)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hM₁0) hne
    have hne₁' : whit Φ₁' g₀' ≠ 0 := by
      rw [hM₁' g₀' fun w hw => hg₀' w (Finset.mem_insert_of_mem hw)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hM₁0') hne'
    obtain ⟨J₀, hJ₀⟩ := cut_place_at hΦ₁ v (hg₀ v (Finset.mem_insert_self v S)) hne₁
    obtain ⟨J₀', hJ₀'⟩ := cut_place_at hΦ₁' v (hg₀' v (Finset.mem_insert_self v S)) hne₁'
    obtain ⟨t, c, ht, M₂, hM₂0, hval, hC⟩ := hJ₀ (max (max J₀ J₀') 1)
      (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    obtain ⟨t', c', ht', M₂', hM₂0', hval', hC'⟩ := hJ₀' (max (max J₀ J₀') 1)
      (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    refine ⟨convF t c Φ₁, convF t' c' Φ₁',
      Reach.step v (by simp) t c (hF₁.mono (by intro w hw; simp [hw])) ht,
      Reach.step v (by simp) t' c' (hF₁'.mono (by intro w hw; simp [hw])) ht',
      hΦ₁.convF t c, hΦ₁'.convF t' c', M₂ * M₁, M₂' * M₁', mul_ne_zero hM₂0 hM₁0,
      mul_ne_zero hM₂0' hM₁0', fun g hg => ?_, fun g hg => ?_, fun w hw => ?_⟩
    · rw [hval g (hg v (Finset.mem_insert_self v S)),
        hM₁ g fun w hw => hg w (Finset.mem_insert_of_mem hw)]
      push_cast
      ring
    · rw [hval' g (hg v (Finset.mem_insert_self v S)),
        hM₁' g fun w hw => hg w (Finset.mem_insert_of_mem hw)]
      push_cast
      ring
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨_, le_max_right _ _, hC, hC'⟩
      · obtain ⟨J', hJ', hCa, hCb⟩ := hC₁ w hwS
        exact ⟨J', hJ', hCa.convF hΦ₁ c (liftGL_ne_one (fun e : w = v => hvS (e ▸ hwS)) ht),
          hCb.convF hΦ₁' c' (liftGL_ne_one (fun e : w = v => hvS (e ▸ hwS)) ht')⟩

end Cut2

section Base2

variable {r : ℕ}

theorem exists_badCls₂ {V W V' W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)}
    (hVW : IsAutomorphicRep V W) (hVW' : IsAutomorphicRep V' W')
    {ψ ψ' : AdelicGL (r + 1) → ℂ} (hψ : ψ ∈ V) (hψ' : ψ' ∈ V') {τ τ' : ℝ}
    (hτ : UnitCentral τ ψ) (hτ' : UnitCentral τ' ψ') {N : ℕ} {β γ : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt ψ' (pr v) (γ (pr v)))
    {y₀ y₀' : GL (Fin (r + 1)) ℝ} (hy₀ : whit ψ (y₀, 1) ≠ 0) (hy₀' : whit ψ' (y₀', 1) ≠ 0) :
    ∃ φ ∈ V, ∃ φ' ∈ V',
      (∀ Q : Submodule ℂ (AdelicGL (r + 1) → ℂ), IsStable Q → ψ ∈ Q → φ ∈ Q) ∧
      (∀ Q : Submodule ℂ (AdelicGL (r + 1) → ℂ), IsStable Q → ψ' ∈ Q → φ' ∈ Q) ∧
      (∀ y, whit φ (y, 1) = whit ψ (y, 1)) ∧ (∀ y, whit φ' (y, 1) = whit ψ' (y, 1)) ∧
      UnitCentral τ φ ∧ UnitCentral τ' φ' ∧
      (∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) ∧
      (∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v))) ∧
      ∃ L J : Place → ℕ, (∀ v ∈ JPSS.smallS N, 1 ≤ J v ∧ J v ≤ L v) ∧
        BadCls (JPSS.smallS N) L J φ ∧ BadCls (JPSS.smallS N) L J φ' := by
  classical
  set S := JPSS.smallS N
  have h1 : ∀ (y : GL (Fin (r + 1)) ℝ), ∀ v ∈ S,
      localComponent v ((y, 1) : AdelicGL (r + 1)).2 = 1 := fun _ v _ => localComponent_one v
  obtain ⟨Φ₁, Φ₁', hR, hR', hΦ₁W, hΦ₁W', M, M', hM0, hM0', hM, hM', hC⟩ :=
    cut_S₂ (hVW.1 ψ hψ).whitOK (hVW'.1 ψ' hψ').whitOK S (h1 y₀) (h1 y₀') hy₀ hy₀'
  set Ψ : AdelicGL (r + 1) → ℂ := ((M : ℂ)⁻¹) • Φ₁
  set Ψ' : AdelicGL (r + 1) → ℂ := ((M' : ℂ)⁻¹) • Φ₁'
  have hΨV : Ψ ∈ V := V.smul_mem _ (Fspan_le_of_stable hVW.2.1.1 hψ hR.mem_Fspan)
  have hΨV' : Ψ' ∈ V' := V'.smul_mem _ (Fspan_le_of_stable hVW'.2.1.1 hψ' hR'.mem_Fspan)
  have hΨW : WhitOK Ψ := (hVW.1 Ψ hΨV).whitOK
  have hΨW' : WhitOK Ψ' := (hVW'.1 Ψ' hΨV').whitOK
  have hnS : ∀ v ∉ S, N ≤ pr v := fun v hv => by
    by_contra h
    exact hv (JPSS.mem_smallS.mpr (by omega))
  have hsm : ∀ v : Place, N ≤ pr v → ∀ w ∈ (S : Set Place),
      w.asIdeal ≠ Ideal.span {((pr v : ℕ) : ℤ)} := by
    intro v hv w hw hwv
    have e1 : pr w = pr v := pr_eq hwv
    have e2 := JPSS.mem_smallS.mp (Finset.mem_coe.mp hw)
    omega
  have hEΨ : ∀ v : Place, N ≤ pr v → ExactAt Ψ (pr v) (β (pr v)) := fun v hv =>
    ExactAt.smul (JPSS.Reach.exactAt hR (hE v hv) fun w hw hwv => hsm v hv w hw hwv) _
  have hEΨ' : ∀ v : Place, N ≤ pr v → ExactAt Ψ' (pr v) (γ (pr v)) := fun v hv =>
    ExactAt.smul (JPSS.Reach.exactAt hR' (hE' v hv) fun w hw hwv => hsm v hv w hw hwv) _
  let J : Place → ℕ := fun v => if h : v ∈ S then Classical.choose (hC v h) else 0
  have hJ : ∀ v ∈ S, 1 ≤ J v ∧ CutAt v (J v) Ψ ∧ CutAt v (J v) Ψ' := fun v hv => by
    have := Classical.choose_spec (hC v hv)
    simp only [J, hv, ↓reduceDIte]
    exact ⟨this.1, this.2.1.smul hΦ₁W _, this.2.2.smul hΦ₁W' _⟩
  obtain ⟨U, hUo, hU⟩ := hΨW.loc
  obtain ⟨U', hUo', hU'⟩ := hΨW'.loc
  let L : Place → ℕ := fun v =>
    max (max (Classical.choose (exists_congr_le (n := r + 1) v hUo))
      (Classical.choose (exists_congr_le (n := r + 1) v hUo'))) (J v)
  refine ⟨Ψ, hΨV, Ψ', hΨV', fun Q hQ hψQ => Q.smul_mem _ (Fspan_le_of_stable hQ.1 hψQ hR.mem_Fspan),
    fun Q hQ hψQ => Q.smul_mem _ (Fspan_le_of_stable hQ.1 hψQ hR'.mem_Fspan), fun y => ?_,
    fun y => ?_, (hR.unitCentral hτ).smul _, (hR'.unitCentral hτ').smul _, hEΨ, hEΨ', L, J,
    fun v hv => ⟨(hJ v hv).1, le_max_right _ _⟩,
    { whitOK := hΨW
      cut := fun v hv => (hJ v hv).2.1
      inv := fun v _ k hk => hU _ (Classical.choose_spec (exists_congr_le (n := r + 1) v hUo) k
        (congr_anti (le_trans (le_max_left _ _) (le_max_left _ _)) hk))
      kinv := fun v hv => ((hEΨ v (hnS v hv)) v (asIdeal_eq_span_pr v)).1 },
    { whitOK := hΨW'
      cut := fun v hv => (hJ v hv).2.2
      inv := fun v _ k hk => hU' _ (Classical.choose_spec (exists_congr_le (n := r + 1) v hUo') k
        (congr_anti (le_trans (le_max_right _ _) (le_max_left _ _)) hk))
      kinv := fun v hv => ((hEΨ' v (hnS v hv)) v (asIdeal_eq_span_pr v)).1 }⟩
  · rw [whit_smul hΦ₁W, hM (y, 1) (h1 y), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM0),
      one_mul]
  · rw [whit_smul hΦ₁W', hM' (y, 1) (h1 y), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM0'), one_mul]

end Base2

section Fam

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {ι : X → GL (Fin n) ℝ} {α : X → ℂ}

omit [TopologicalSpace X] [OpensMeasurableSpace X] [IsLocallyFiniteMeasure μ] in
theorem UnitCentral.avgR {τ : ℝ} {b : AdelicGL n → ℂ} (hb : UnitCentral τ b) :
    UnitCentral τ (RS.avgR μ ι α b) := by
  intro c hc x
  show ∫ t, α t * b (Selberg.Automorphic.Measure.scal c x.1 * ι t, x.2) ∂μ =
    (c : ℂ) ^ ((τ : ℂ) * Complex.I) * ∫ t, α t * b (x.1 * ι t, x.2) ∂μ
  rw [← integral_const_mul]
  congr 1
  funext t
  have e := hb c hc (x.1 * ι t, x.2)
  simp only at e
  rw [← scal_mul_right, e]
  ring

theorem ExactAt.avgR {b : AdelicGL n → ℂ} (hb : WhitOK b) (hι : Continuous ι) (hα : Continuous α)
    (hαc : HasCompactSupport α) {p : ℕ} {β : Fin n → ℂ} (h : ExactAt b p β) :
    ExactAt (RS.avgR μ ι α b) p β := by
  intro v hv
  obtain ⟨hK, hH⟩ := h v hv
  refine ⟨fun κ hκ => avgR_inv (hK κ hκ), fun k hk1 hk2 R hR => ?_⟩
  have hint : ∀ (x : AdelicGL n) (r : GL (Fin n) FiniteAdeles),
      Integrable (fun t => α t * b (x.1 * ι t, x.2 * r)) μ := fun x r =>
    (hα.mul ((hb.cont (x.2 * r)).comp (continuous_const.mul hι))).integrable_of_hasCompactSupport
      hαc.mul_right
  have e : heckeL R (RS.avgR μ ι α b) = RS.avgR μ ι α (heckeL R b) := by
    funext x
    rw [heckeL_apply, heckeL_apply]
    simp only [Finset.sum_apply]
    show ∑ r ∈ R, ∫ t, α t * b (x.1 * ι t, x.2 * r) ∂μ =
      ∫ t, α t * (∑ r ∈ R, Selberg.rightFinite r b) (x.1 * ι t, x.2) ∂μ
    rw [← integral_finsetSum R fun r _ => hint x r]
    congr 1
    funext t
    rw [Finset.sum_apply, Finset.mul_sum]
    rfl
  rw [e, hH k hk1 hk2 R hR]
  funext x
  show ∫ t, α t * (satakeCoef n p k β * b (x.1 * ι t, x.2)) ∂μ =
    satakeCoef n p k β * ∫ t, α t * b (x.1 * ι t, x.2) ∂μ
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

end Fam

section Tr

variable {n : ℕ}

theorem trSpan_good {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    {φ : AdelicGL n → ℂ} (hφ : φ ∈ V) {τ : ℝ} (hτ : UnitCentral τ φ) {N : ℕ}
    {β : ℕ → Fin n → ℂ} (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) :
    ∀ ψ ∈ TrSpan φ, UnitCentral τ ψ ∧ ∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v)) := by
  let U : Submodule ℂ (AdelicGL n → ℂ) :=
    { carrier := {Z | Z ∈ V ∧ UnitCentral τ Z ∧ ∀ v : Place, N ≤ pr v → ExactAt Z (pr v) (β (pr v))}
      add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, ha.2.1.add hb.2.1,
        fun v hv => ExactAt.add (ha.2.2 v hv) (hb.2.2 v hv)⟩
      zero_mem' := ⟨V.zero_mem, UnitCentral.zero τ, fun _ _ => ExactAt.zero⟩
      smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1, ha.2.1.smul c,
        fun v hv => ExactAt.smul (ha.2.2 v hv) c⟩ }
  have hle : ArchSpan φ ≤ U := archSpan_le (U := U) ⟨hφ, hτ, hE⟩
    (fun ψ hψ X => ⟨hVW.2.1.2.2 ψ hψ.1 X, hψ.2.1.lieDeriv X,
      fun v hv => exactAt_lieDeriv (hVW.1 ψ hψ.1).realSmooth (hψ.2.2 v hv) X⟩)
    (fun ψ hψ k hk => ⟨hVW.2.1.2.1 ψ hψ.1 k hk, hψ.2.1.rightReal k,
      fun v hv => exactAt_rightReal (hψ.2.2 v hv) k⟩)
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, a, ha, rfl⟩ := hx
    exact ⟨(hle ha).2.1.rightReal g, fun v hv => exactAt_rightReal ((hle ha).2.2 v hv) g⟩
  | zero => exact ⟨UnitCentral.zero τ, fun _ _ => ExactAt.zero⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun v hv => ExactAt.add (hx.2 v hv) (hy.2 v hv)⟩
  | smul c x _ hx => exact ⟨hx.1.smul c, fun v hv => ExactAt.smul (hx.2 v hv) c⟩

theorem eventually_exactAt_of {φ : AdelicGL n → ℂ} {N : ℕ} {β : ℕ → Fin n → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) :
    ∀ᶠ p in atTop, p.Prime → ExactAt φ p (β p) := by
  filter_upwards [eventually_ge_atTop N] with p hp _ v hv
  have e : pr v = p := pr_eq hv
  have h1 := hE v (by rw [e]; exact hp)
  rw [e] at h1
  exact h1 v hv

end Tr

section Orth2

variable {n : ℕ}

theorem _root_.Selberg.Automorphic.RSGlobal.IsSmoothAuto.rightFinite {φ : AdelicGL n → ℂ} (hφ : RSGlobal.IsSmoothAuto φ)
    (h : GL (Fin n) FiniteAdeles) : RSGlobal.IsSmoothAuto (Selberg.rightFinite h φ) where
  rational γ x := by
    show φ ((rationalPoint γ).1 * x.1, (rationalPoint γ).2 * x.2 * h) = φ (x.1, x.2 * h)
    rw [mul_assoc]
    exact hφ.rational γ (x.1, x.2 * h)
  smooth h' := hφ.smooth (h' * h)
  locallyConstant := by
    obtain ⟨U, hU, h₁⟩ := hφ.locallyConstant
    have hc : Continuous fun k : GL (Fin n) FiniteAdeles => h⁻¹ * k * h⁻¹⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine ⟨U.comap (MulAut.conj h⁻¹).toMonoidHom, hU.preimage hc, fun k hk => ?_⟩
    have hu : h⁻¹ * k * h ∈ U := by simpa [MulAut.conj_apply] using hk
    funext g
    have e : k * h = h * (h⁻¹ * k * h) := by group
    show φ (g.1, g.2 * k * h) = φ (g.1, g.2 * h)
    rw [mul_assoc, e, ← mul_assoc]
    exact congrFun (h₁ _ hu) (g.1, g.2 * h)
  moderate h' := hφ.moderate (h' * h)

theorem satake_rel_gen (hn : 2 ≤ n) {V' W' : Submodule ℂ (AdelicGL n → ℂ)}
    (hVW' : IsAutomorphicRep V' W') (hc' : ∀ ψ ∈ V', IsCuspForm ψ) {φ φ' : AdelicGL n → ℂ}
    (hφ : RSGlobal.IsSmoothAuto φ) (hφ' : φ' ∈ V')
    {β β' : ℕ → Fin n → ℂ} (he : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ p (β p))
    (he' : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ' p (β' p)) {μ μ' : ℂ}
    (hμ : RealCentral φ μ) (hμ' : RealCentral φ' μ') {σ σ' : ℕ → Multiset ℂ}
    (hσ : ∀ᶠ p : ℕ in atTop, p.Prime → σ p = Finset.univ.val.map (β p))
    (hσ' : ∀ᶠ p : ℕ in atTop, p.Prime → σ' p = Finset.univ.val.map (β' p)) (hX : ip φ φ' ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      σ' p = (σ p).map (· * Complex.exp ((μ - μ') * Real.log p / n)) := by
  have hI : ∀ h h', Integrable (fun x => Selberg.rightFinite h φ x *
      starRingEnd ℂ (Selberg.rightFinite h' φ' x)) (rsMeasure n) := fun h h' => by
    have h0 := (RSGlobal.admissible_cusp hVW' hn (hVW'.2.1.1 φ' hφ' h')
      (hc' _ (hVW'.2.1.1 φ' hφ' h')) (hφ.rightFinite h)).integrable
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp h0).congr
      (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have hI' : ∀ h h', Integrable (fun x => Selberg.rightFinite h φ' x *
      starRingEnd ℂ (Selberg.rightFinite h' φ' x)) (rsMeasure n) := fun h h' =>
    (RSGlobal.admissible_cusp hVW' hn (hVW'.2.1.1 φ' hφ' h) (hc' _ (hVW'.2.1.1 φ' hφ' h))
      (hVW'.1 _ (hVW'.2.1.1 φ' hφ' h')).toSmoothAuto).integrable
  have hl : LeftInv φ := hφ.rational
  have hl' : LeftInv φ' := (hVW'.1 φ' hφ').rational
  filter_upwards [he, he', hσ, hσ'] with p h1 h2 h3 h4 hp
  have hpv := pr_symm hp
  set v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hg := g1par_eq (v := v) hl hl' (hpv ▸ h1 hp) (hpv ▸ h2 hp) hμ hμ' hI hI' hX
  simp only [g1par, hpv] at hg
  have hc0 : Complex.exp (μ' * Real.log p / n) ≠ 0 := Complex.exp_ne_zero _
  have e := congrArg (Multiset.map (· * (Complex.exp (μ' * Real.log p / n))⁻¹)) hg
  simp only [Multiset.map_map, Function.comp_def, mul_assoc, mul_inv_cancel₀ hc0, mul_one] at e
  rw [h4 hp, ← e, h3 hp, Multiset.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  congr 1
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

theorem twist_of_loc (hn : 1 ≤ n) {σ σ' : ℕ → Multiset ℂ} {β : ℕ → Fin n → ℂ} {d : ℂ}
    (hloc : ∀ᶠ p : ℕ in atTop, p.Prime →
      σ' p = (σ p).map (· * Complex.exp (d * Real.log p / n)))
    (hσ : ∀ᶠ p : ℕ in atTop, p.Prime → σ p = Finset.univ.val.map (β p))
    (hN : ∀ᶠ p : ℕ in atTop, p.Prime → ‖(σ p).prod‖ = 1)
    (hN' : ∀ᶠ p : ℕ in atTop, p.Prime → ‖(σ' p).prod‖ = 1) :
    ∃ t : ℝ, AgreeAlmostAll σ' fun p => (σ p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I))) := by
  have hre : d.re = 0 := by
    have hall := hloc.and (hσ.and (hN.and hN'))
    rw [eventually_atTop] at hall
    obtain ⟨N, hNp⟩ := hall
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
    have hh := hNp p (le_of_max_le_left hpN)
    have h1 := hh.1 hp
    have h2 := hh.2.1 hp
    have h3 := hh.2.2.1 hp
    have h4 := hh.2.2.2 hp
    have hcard : Multiset.card (σ p) = n := by rw [h2]; simp
    rw [h1, prod_map_mul_const, norm_mul, norm_pow, h3, one_mul, hcard, Complex.norm_exp] at h4
    have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (le_of_max_le_right hpN))
    rw [← Real.exp_nat_mul, Real.exp_eq_one_iff] at h4
    have hre' : (d * Real.log p / n).re = d.re * Real.log p / n := by
      have e : d * (Real.log p : ℂ) / n = d * ((Real.log p / n : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hre'] at h4
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp at h4
    rcases mul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h hlog.ne'
  refine ⟨-(d.im / n), ?_⟩
  filter_upwards [hloc] with p h hp
  rw [h hp]
  congr 1
  funext z
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd' : d = (d.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
  conv_lhs => rw [hd']
  congr 1
  push_cast
  ring

theorem orth_gen (hn : 2 ≤ n) {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    (hc : ∀ ψ ∈ V, IsCuspForm ψ) {φ φ' : AdelicGL n → ℂ} (hφ : φ ∈ V)
    (hφ' : RSGlobal.IsSmoothAuto φ')
    {β β' : ℕ → Fin n → ℂ} (he : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ p (β p))
    (he' : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ' p (β' p)) {τ τ' : ℝ}
    (hτ : UnitCentral τ φ) (hτ' : UnitCentral τ' φ') {σ σ' : ℕ → Multiset ℂ}
    (hσ : ∀ᶠ p : ℕ in atTop, p.Prime → σ p = Finset.univ.val.map (β p))
    (hσ' : ∀ᶠ p : ℕ in atTop, p.Prime → σ' p = Finset.univ.val.map (β' p))
    (hN : ∀ᶠ p : ℕ in atTop, p.Prime → ‖(σ p).prod‖ = 1)
    (hN' : ∀ᶠ p : ℕ in atTop, p.Prime → ‖(σ' p).prod‖ = 1)
    (htw : ∀ t : ℝ, ¬ AgreeAlmostAll σ fun p => (σ' p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I)))) :
    ∫ x, φ x * starRingEnd ℂ (φ' x) ∂rsMeasure n = 0 := by
  by_contra hX
  have hX' : ip φ' φ ≠ 0 := by
    intro h0
    apply hX
    have e : ∫ x, φ x * starRingEnd ℂ (φ' x) ∂rsMeasure n = starRingEnd ℂ (ip φ' φ) := by
      rw [ip, ← integral_conj]
      congr 1
      funext x
      simp [mul_comm]
    rw [e, h0, map_zero]
  obtain ⟨t, ht⟩ := twist_of_loc (by omega) (satake_rel_gen hn hVW hc hφ' hφ he' he
    hτ'.realCentral hτ.realCentral hσ' hσ hX') hσ' hN' hN
  exact htw t ht

end Orth2

section Tw

variable {n : ℕ}

theorem stage_mulC {c : GL (Fin n) ℝ → ℂ}
    (hc : ∀ (j : ℕ) (a : Fin n → ℝ) (y : GL (Fin n) ℝ), c (colGL j a * y) = c y) (M : ℕ)
    (f : GL (Fin n) ℝ → ℂ) : ∀ d, stage M (fun y => f y * c y) d = fun y => stage M f d y * c y
  | 0 => rfl
  | d + 1 => by
    funext y
    show colAvg M (n - 1 - d) (stage M (fun y => f y * c y) d) y =
      colAvg M (n - 1 - d) (stage M f d) y * c y
    rw [stage_mulC hc M f d]
    simp only [colAvg, torusAvg, hc]
    rw [← integral_mul_const]
    congr 1
    funext t
    ring

theorem whit_mul_of {c : AdelicGL n → ℂ}
    (hc : ∀ (j : ℕ) (a : Fin n → ℝ) (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles),
      c (colGL j a * y, h) = c (y, h))
    {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hφc : WhitOK fun g => φ g * c g) (g : AdelicGL n) :
    whit (fun g => φ g * c g) g = whit φ g * c g := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  have hP' : PerR M (fun y => φ (y, g.2) * c (y, g.2)) := fun j k y => by
    have e := hP j k y
    simp only at e ⊢
    rw [e, hc]
  rw [whit_eq (hφc.cont g.2) hM hP', whit_eq (hφ.cont g.2) hM hP, whitR, whitR]
  exact congrFun (stage_mulC (fun j a y => hc j a y g.2) M _ n) g.1

theorem nω_colGL (s : ℂ) (j : ℕ) (a : Fin n → ℝ) (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    nω s ((colGL j a * y, h) : AdelicGL n) = nω s (y, h) := by
  have e : ((colGL j a * y, h) : AdelicGL n) = (colGL j a, 1) * (y, h) :=
    Prod.ext rfl (one_mul h).symm
  rw [e, nω_mul, nω_of_adNorm_one s (by rw [adNorm_real, det_colGL_real, abs_one]), one_mul]

theorem whit_normTw (s : ℂ) {φ : AdelicGL n → ℂ} (hφ : WhitOK φ)
    (hφc : WhitOK ((normTw (n := n) s).tw φ)) (g : AdelicGL n) :
    whit ((normTw (n := n) s).tw φ) g = whit φ g * nω s g :=
  whit_mul_of (c := nω s) (nω_colGL s) hφ hφc g

theorem zEig_tw (χ : TwChar n) {V : Submodule ℂ (AdelicGL n → ℂ)} {c : ℕ → ℂ}
    {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ Arch.KirLie.zEig V c) :
    ∃ c' : ℕ → ℂ, χ.tw ψ ∈ Arch.KirLie.zEig (χ.twS V) c' := by
  refine ⟨fun k => ∑ m ∈ Finset.range (k + 1),
    ((k.choose m : ℂ) * χ.c ^ (k - m)) * (if m = 0 then (n : ℂ) else c m),
    χ.tw_mem_twS.mpr hψ.1, χ.realSmooth_tw hψ.2.1, fun k hk hkn => ?_⟩
  rw [casimir_shift (T := χ.tw) χ.c (fun _ h => χ.realSmooth_tw h) χ.tw_add χ.tw_smul
    (fun _ h a b => χ.lieDeriv_tw_single h a b) hψ.2.1 k hk]
  have hz : ∀ m ∈ Finset.range (k + 1), casZ m ψ = (if m = 0 then (n : ℂ) else c m) • ψ := by
    intro m hm
    unfold casZ
    split_ifs with h0
    · rfl
    · exact hψ.2.2 m (Nat.one_le_iff_ne_zero.mpr h0)
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hkn)
  rw [Finset.sum_congr rfl fun m hm => by rw [hz m hm, smul_smul], ← Finset.sum_smul, χ.tw_smul]

theorem exactAt_normTw (s : ℂ) {φ : AdelicGL n → ℂ} {p : ℕ} (hp : p.Prime) {β : Fin n → ℂ}
    (h : ExactAt φ p β) :
    ExactAt ((normTw (n := n) s).tw φ) p fun i => (normTw (n := n) s).zp p * β i :=
  exactAt_tw _ (fun v _ κ hκ => nω_of_adNorm_one s (by
    rw [adNorm_of_mem_Kf (x := ((1, κ) : AdelicGL n)) (localMaximalCompact_le_Kf v hκ),
      Units.val_one, Matrix.det_one, abs_one])) (fun v hv k hk t ht => nω_heckePoint s hp hv hk ht) h

end Tw

section Assemble

variable {m : ℕ}

def K0Core (m : ℕ) : Prop :=
  ∀ (V W : Submodule ℂ (AdelicGL (m + 2) → ℂ)) (φ : AdelicGL (m + 2) → ℂ) (τ : ℝ) (N : ℕ)
    (β : ℕ → Fin (m + 2) → ℂ) (L J : Place → ℕ), KirHyp V W φ τ →
    (∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v))) →
    (∀ v ∈ JPSS.smallS N, 1 ≤ J v ∧ J v ≤ L v) → BadCls (JPSS.smallS N) L J φ →
    (∃ g : GL (Fin (m + 2)) ℝ, whit φ (g, 1) ≠ 0) →
    (∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK m)) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ a ∈ ArchSpan φ, ∀ ψ ∈ TrSpan φ,
      ∫ p, kirF a (Arch.iwPt p) * starRingEnd ℂ (kirF ψ (Arch.iwPt p)) ∂Arch.μK m =
        κ * ∫ g, a g * starRingEnd ℂ (ψ g) ∂rsMeasure (m + 2)

def D3e (m : ℕ) : Prop :=
  ∀ (V W : Submodule ℂ (AdelicGL (m + 2) → ℂ)) (φ : AdelicGL (m + 2) → ℂ) (τ : ℝ), KirHyp V W φ τ →
    ∀ ψ ∈ TrSpan φ, ∀ α : GL (Fin (m + 2)) ℝ → ℂ, Continuous α → HasCompactSupport α →
      Arch.Smooth α → RSGlobal.IsSmoothAuto (gardF α ψ) ∧ IsCuspForm (gardF α ψ) ∧
        RSGlobal.Admissible (rsMeasure (m + 2)) fun g => gardF α ψ g * starRingEnd ℂ (gardF α ψ g)

structure ArchFam (m : ℕ) (y τ τ' : ℝ) (φ₁ φ₂ : AdelicGL (m + 2) → ℂ) where
  ι : Type
  F : ℝ → Filter ι
  neBot : ∀ t, (F t).NeBot
  D : Set ℂ
  isOpen : IsOpen D
  isPreconnected : IsPreconnected D
  mem : ∀ t : ℝ, y ≤ t → (t : ℂ) ∈ D
  re_pos : ∀ s ∈ D, 0 < s.re
  shift : ∀ s ∈ D, s + ((τ - τ' : ℝ) : ℂ) * Complex.I / ((m + 1 + 1 : ℕ) : ℂ) = 1 → s = 1
  α : ℝ → ι → GL (Fin (m + 2)) ℝ → ℂ
  ψ : ℝ → ι → AdelicGL (m + 2) → ℂ
  cont : ∀ t i, Continuous (α t i)
  supp : ∀ t i, HasCompactSupport (α t i)
  smooth : ∀ t i, Arch.Smooth (α t i)
  tr : ∀ t i, ψ t i ∈ TrSpan φ₂
  Φ : ℝ → ι → 𝓢(Eisenstein.Euc (m + 2), ℂ)
  nonneg : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ x, 0 ≤ Φ t i x
  C : ℝ → ι → ℂ
  c : ℝ → ι → ℂ
  A : ℝ → ι → ℂ → ℂ
  P : ℝ → ℂ → ℂ
  H : ℝ → ℂ → ℂ
  arch : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, ∀ σ : ℝ, 1 < σ →
    Arch.rsArch (m + 1) σ (fun g => whit φ₁ (g, 1)) (fun g => whit (gardF (α t i) (ψ t i)) (g, 1))
      (Φ t i) = C t i * A t i σ
  C_ne : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, C t i ≠ 0
  hP : ∀ t : ℝ, y ≤ t → AnalyticOnNhd ℂ (P t) D
  hPt : ∀ t : ℝ, y ≤ t → analyticOrderAt (P t) t ≠ ⊤
  hPA : ∀ t : ℝ, y ≤ t → ∀ᶠ i in F t, AnalyticOnNhd ℂ (fun s => P t s * A t i s) D
  hlim : ∀ t : ℝ, y ≤ t → ∃ U ∈ 𝓝 (t : ℂ),
    TendstoUniformlyOn (fun i s => c t i * (P t s * A t i s)) (H t) (F t) U
  hH : ∀ t : ℝ, y ≤ t → analyticOrderAt (H t) t ≤ analyticOrderAt (P t) t

def ArchPkg (m : ℕ) (y : ℝ) : Prop :=
  ∀ (V W V' W' : Submodule ℂ (AdelicGL (m + 2) → ℂ)) (φ₁ φ₂ : AdelicGL (m + 2) → ℂ) (τ τ' : ℝ)
    (N : ℕ) (β γ : ℕ → Fin (m + 2) → ℂ) (L J : Place → ℕ),
    KirHyp V W φ₁ τ → KirHyp V' W' φ₂ τ' →
    (∀ v : Place, N ≤ pr v → ExactAt φ₁ (pr v) (β (pr v))) →
    (∀ v : Place, N ≤ pr v → ExactAt φ₂ (pr v) (γ (pr v))) →
    (∀ v ∈ JPSS.smallS N, 1 ≤ J v ∧ J v ≤ L v) →
    BadCls (JPSS.smallS N) L J φ₁ → BadCls (JPSS.smallS N) L J φ₂ →
    (∃ g : GL (Fin (m + 2)) ℝ, whit φ₁ (g, 1) ≠ 0) → (∃ g : GL (Fin (m + 2)) ℝ, whit φ₂ (g, 1) ≠ 0) →
    (∀ ψ ∈ TrSpan φ₁, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK m)) →
    (∀ ψ ∈ TrSpan φ₂, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK m)) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ ψ₁ ∈ TrSpan φ₁, ∀ ψ₂ ∈ TrSpan φ₁,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK m =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (m + 2)) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ ψ₁ ∈ TrSpan φ₂, ∀ ψ₂ ∈ TrSpan φ₂,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK m =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (m + 2)) →
    Nonempty (ArchFam m y τ τ' φ₁ φ₂)

theorem rc_at (hK0 : K0Core m) (hD3 : D3e m) {y : ℝ} (hAP : ArchPkg m y) (hy1 : y ≤ 1)
    {V W V' W' : Submodule ℂ (AdelicGL (m + 2) → ℂ)} (hVW : IsAutomorphicRep V W)
    (hVW' : IsAutomorphicRep V' W') (hc : ∀ ψ ∈ V, IsCuspForm ψ) (hc' : ∀ ψ ∈ V', IsCuspForm ψ)
    {c₁ c₂ : ℕ → ℂ} {ψc ψd : AdelicGL (m + 2) → ℂ} (hzc : ψc ∈ Arch.KirLie.zEig V c₁)
    (hzd : ψd ∈ Arch.KirLie.zEig V' c₂) {y₁ y₂ : GL (Fin (m + 2)) ℝ} (hy₁ : whit ψc (y₁, 1) ≠ 0)
    (hy₂ : whit ψd (y₂, 1) ≠ 0) {τ τ' : ℝ} (hτc : UnitCentral τ ψc) (hτd : UnitCentral τ' ψd)
    {N : ℕ} {β γ : ℕ → Fin (m + 2) → ℂ}
    (hEN : ∀ v : Place, N ≤ pr v → ExactAt ψc (pr v) (β (pr v)))
    (hEN' : ∀ v : Place, N ≤ pr v → ExactAt ψd (pr v) (γ (pr v))) {S T : ParameterSystem}
    (hSN : ∀ p ∈ primesFrom N, S p = Finset.univ.val.map (β p))
    (hTN : ∀ p ∈ primesFrom N, T p = Finset.univ.val.map (γ p))
    (hNS : ∀ᶠ p in atTop, p.Prime → ‖(S p).prod‖ = 1)
    (hNT : ∀ᶠ p in atTop, p.Prime → ‖(T p).prod‖ = 1) {e : ℕ}
    (he : e = 1 ∨ e = 0 ∧ (τ ≠ τ' ∨ ∀ t : ℝ,
      ¬ AgreeAlmostAll S fun p => (T p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I))))) :
    RealContinuation S T N y e := by
  classical
  have hn1 : 1 ≤ m + 2 := by omega
  have hS : ∀ᶠ p in atTop, p.Prime → S p = Finset.univ.val.map (β p) := by
    filter_upwards [eventually_ge_atTop N] with p hp hpr
    exact hSN p ⟨hpr, hp⟩
  have hT : ∀ᶠ p in atTop, p.Prime → T p = Finset.univ.val.map (γ p) := by
    filter_upwards [eventually_ge_atTop N] with p hp hpr
    exact hTN p ⟨hpr, hp⟩
  obtain ⟨φ₁, hφ₁V, φ₂, hφ₂V, hst₁, hst₂, hw₁, hw₂, hτ₁, hτ₂, hE₁, hE₂, L, J, hJ, hcl₁, hcl₂⟩ :=
    exists_badCls₂ (r := m + 1) hVW hVW' hzc.1 hzd.1 hτc hτd hEN hEN' hy₁ hy₂
  have hK₁ : KirHyp V W φ₁ τ :=
    ⟨hVW, by omega, hc, hφ₁V, hτ₁, c₁, hst₁ _ (Arch.KirLie.zEig_stable hn1 hVW c₁) hzc⟩
  have hK₂ : KirHyp V' W' φ₂ τ' :=
    ⟨hVW', by omega, hc', hφ₂V, hτ₂, c₂, hst₂ _ (Arch.KirLie.zEig_stable hn1 hVW' c₂) hzd⟩
  have hne₁ : ∃ g : GL (Fin (m + 2)) ℝ, whit φ₁ (g, 1) ≠ 0 := ⟨y₁, by rw [hw₁]; exact hy₁⟩
  have hne₂ : ∃ g : GL (Fin (m + 2)) ℝ, whit φ₂ (g, 1) ≠ 0 := ⟨y₂, by rw [hw₂]; exact hy₂⟩
  have hL₁ := hL_of_archSpan hK₁ (memLp_kirF_archSpan hVW hc hφ₁V hτ₁ hE₁)
  have hL₂ := hL_of_archSpan hK₂ (memLp_kirF_archSpan hVW' hc' hφ₂V hτ₂ hE₂)
  obtain ⟨κ₁, hκ₁, hcore₁⟩ := hK0 V W φ₁ τ N β L J hK₁ hE₁ hJ hcl₁ hne₁ hL₁
  obtain ⟨κ₂, hκ₂, hcore₂⟩ := hK0 V' W' φ₂ τ' N γ L J hK₂ hE₂ hJ hcl₂ hne₂ hL₂
  obtain ⟨Fm⟩ := hAP V W V' W' φ₁ φ₂ τ τ' N β γ L J hK₁ hK₂ hE₁ hE₂ hJ hcl₁ hcl₂ hne₁ hne₂ hL₁ hL₂
    ⟨κ₁, hκ₁, hK0_of_core hK₁ hcore₁ hL₁⟩ ⟨κ₂, hκ₂, hK0_of_core hK₂ hcore₂ hL₂⟩
  have := Fm.neBot
  have hW₁ : WhitOK φ₁ := hcl₁.whitOK
  have hφ₁0 : φ₁ ≠ 0 := by
    obtain ⟨g, hg⟩ := hne₁
    intro h
    apply hg
    have e : φ₁ = (0 : ℂ) • φ₁ := by rw [h, smul_zero]
    rw [e, whit_smul hW₁, zero_mul]
  have hfam : ∀ t i, RSGlobal.IsSmoothAuto (gardF (Fm.α t i) (Fm.ψ t i)) ∧
      IsCuspForm (gardF (Fm.α t i) (Fm.ψ t i)) ∧ UnitCentral τ' (gardF (Fm.α t i) (Fm.ψ t i)) ∧
      RSGlobal.Admissible (rsMeasure (m + 1 + 1)) (fun g => gardF (Fm.α t i) (Fm.ψ t i) g *
        starRingEnd ℂ (gardF (Fm.α t i) (Fm.ψ t i) g)) ∧
      (∀ v : Place, N ≤ pr v → ExactAt (gardF (Fm.α t i) (Fm.ψ t i)) (pr v) (γ (pr v))) ∧
      BadCls (JPSS.smallS N) L J (gardF (Fm.α t i) (Fm.ψ t i)) := fun t i => by
    obtain ⟨hs, hcu, had⟩ := hD3 V' W' φ₂ τ' hK₂ _ (Fm.tr t i) _ (Fm.cont t i) (Fm.supp t i) (Fm.smooth t i)
    obtain ⟨hut, hex⟩ := trSpan_good hVW' hφ₂V hτ₂ hE₂ _ (Fm.tr t i)
    have hb := badCls_trSpan hVW' hφ₂V hcl₂ _ (Fm.tr t i)
    refine ⟨hs, hcu, ?_, had, fun v hv => ?_, hb.gardF (Fm.cont t i) (Fm.supp t i)⟩
    · rw [gardF_eq_avgR]
      exact hut.avgR
    · rw [gardF_eq_avgR]
      exact ExactAt.avgR hb.whitOK continuous_id (Fm.cont t i) (Fm.supp t i) (hex v hv)
  have hgood : ∀ v : Place, N ≤ pr v → GoodPhi (finSBS (r := m + 1) (JPSS.smallS N) L) v :=
    fun v hv => finSBS_good L fun h => (JPSS.mem_smallS.mp h).not_ge hv
  have hφ₂0 : φ₂ ≠ 0 := by
    obtain ⟨g, hg⟩ := hne₂
    intro h
    apply hg
    have e : φ₂ = (0 : ℂ) • φ₂ := by rw [h, smul_zero]
    rw [e, whit_smul hcl₂.whitOK, zero_mul]
  refine rc_kirHurwitz_cls (r := m + 1) (by omega) hVW hφ₁V (hc φ₁ hφ₁V) hτ₁
    (RSGlobal.admissible_cusp hVW (by omega) hφ₁V (hc φ₁ hφ₁V) (hVW.1 φ₁ hφ₁V).toSmoothAuto) hE₁
    hSN hTN
    (hd_of_ne hVW (by omega) hc hφ₁V hφ₁0 hτ₁ hE₁ (finSBS_nonneg _ _) hgood
      (finMass_finSBS_ne_zero _ _))
    (hd_of_ne hVW' (by omega) hc' hφ₂V hφ₂0 hτ₂ hE₂ (finSBS_nonneg _ _) hgood
      (finMass_finSBS_ne_zero _ _))
    hJ hcl₁ hy1 Fm.isOpen Fm.isPreconnected Fm.mem Fm.re_pos Fm.shift (F := Fm.F)
    (φ' := fun t i => gardF (Fm.α t i) (Fm.ψ t i)) (Φ := Fm.Φ) (C := Fm.C) (c := Fm.c) (A := Fm.A)
    (P := Fm.P) (H := Fm.H)
    (fun t _ => Eventually.of_forall fun i => ⟨(hfam t i).1, (hfam t i).2.1, (hfam t i).2.2.1,
      (hfam t i).2.2.2.1, (hfam t i).2.2.2.2.1, (hfam t i).2.2.2.2.2⟩)
    Fm.nonneg (fun t ht => ?_) Fm.C_ne ?_ Fm.hP Fm.hPt Fm.hPA Fm.hlim Fm.hH
  · filter_upwards [Fm.arch t ht, Fm.nonneg t ht] with i h1 h2 σ hσ
    have h3 := iwInt_norm_eq_rsArch (fun g => whit φ₁ (g, 1))
      (fun g => whit (gardF (Fm.α t i) (Fm.ψ t i)) (g, 1)) h2 (σ : ℂ)
    simp only at h3
    rw [iwInt_psiW, finPart_finSBS_one, norm_one, Complex.ofReal_one, one_mul, h3]
    exact h1 σ hσ
  · rcases he with h | ⟨h0, hne | htw⟩
    · exact Or.inl h
    · exact Or.inr ⟨h0, Or.inl hne⟩
    · refine Or.inr ⟨h0, Or.inr fun t _ => Eventually.of_forall fun i => ?_⟩
      exact orth_gen (by omega) hVW hc hφ₁V (hfam t i).1 (eventually_exactAt_of hE₁)
        (eventually_exactAt_of (hfam t i).2.2.2.2.1) hτ₁ (hfam t i).2.2.1 hS hT hNS hNT htw


theorem rc_core (hK0 : K0Core m) (hD3 : D3e m) {y : ℝ} (hAP : ArchPkg m y) (hy1 : y ≤ 1)
    {V W V' W' : Submodule ℂ (AdelicGL (m + 2) → ℂ)} (hVW : IsAutomorphicRep V W)
    (hVW' : IsAutomorphicRep V' W') (hc : ∀ ψ ∈ V, IsCuspForm ψ) (hc' : ∀ ψ ∈ V', IsCuspForm ψ)
    {ψ₁ ψ₂ : AdelicGL (m + 2) → ℂ} (hψ₁ : ψ₁ ∈ V) (hψ₂ : ψ₂ ∈ V') (h0₁ : ψ₁ ≠ 0) (h0₂ : ψ₂ ≠ 0)
    {τ τ' : ℝ} (hτ : UnitCentral τ ψ₁) (hτ' : UnitCentral τ' ψ₂) {β γ : ℕ → Fin (m + 2) → ℂ}
    (hE : ∀ᶠ p in atTop, p.Prime → ExactAt ψ₁ p (β p))
    (hE' : ∀ᶠ p in atTop, p.Prime → ExactAt ψ₂ p (γ p)) {S T : ParameterSystem}
    (hS : ∀ᶠ p in atTop, p.Prime → S p = Finset.univ.val.map (β p))
    (hT : ∀ᶠ p in atTop, p.Prime → T p = Finset.univ.val.map (γ p))
    (hNS : ∀ᶠ p in atTop, p.Prime → ‖(S p).prod‖ = 1)
    (hNT : ∀ᶠ p in atTop, p.Prime → ‖(T p).prod‖ = 1) {e : ℕ}
    (he : e = 1 ∨ e = 0 ∧ (τ ≠ τ' ∨ ∀ t : ℝ,
      ¬ AgreeAlmostAll S fun p => (T p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I))))) :
    ∀ᶠ N in atTop, RealContinuation S T N y e := by
  classical
  have hn1 : 1 ≤ m + 2 := by omega
  obtain ⟨c₁, ψa, hza, h0a, hτa, hEa⟩ := exists_zEig_good hVW hn1 hψ₁ h0₁ hτ hE
  obtain ⟨c₂, ψb, hzb, h0b, hτb, hEb⟩ := exists_zEig_good hVW' hn1 hψ₂ h0₂ hτ' hE'
  obtain ⟨ψc, hψcV, hstc, ⟨y₁, hy₁⟩, hτc, hEc⟩ :=
    exists_one_ne hVW (by omega) hc hza.1 h0a hτa hEa
  obtain ⟨ψd, hψdV, hstd, ⟨y₂, hy₂⟩, hτd, hEd⟩ :=
    exists_one_ne hVW' (by omega) hc' hzb.1 h0b hτb hEb
  have hzc : ψc ∈ Arch.KirLie.zEig V c₁ := hstc _ (Arch.KirLie.zEig_stable hn1 hVW c₁) hza
  have hzd : ψd ∈ Arch.KirLie.zEig V' c₂ := hstd _ (Arch.KirLie.zEig_stable hn1 hVW' c₂) hzb
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hEc.and hEd).and (hS.and hT))
  filter_upwards [eventually_ge_atTop N₁] with N hN
  have hpr : ∀ v : Place, (pr v).Prime := fun v => Fact.out
  exact rc_at hK0 hD3 hAP hy1 hVW hVW' hc hc' hzc hzd hy₁ hy₂ hτc hτd
    (fun v hv => (hN₁ (pr v) (hN.trans hv)).1.1 (hpr v))
    (fun v hv => (hN₁ (pr v) (hN.trans hv)).1.2 (hpr v))
    (fun p hp => (hN₁ p (hN.trans hp.2)).2.1 hp.1) (fun p hp => (hN₁ p (hN.trans hp.2)).2.2 hp.1)
    hNS hNT he

end Assemble

section Wrap

variable {m : ℕ}

theorem rc_self (hK0 : K0Core m) (hD3 : D3e m) {y : ℝ} (hAP : ArchPkg m y) (hy1 : y ≤ 1)
    {S : ParameterSystem} (hS : S ∈ CuspSet (m + 2)) :
    ∀ᶠ N in atTop, RealContinuation S S N y 1 := by
  obtain ⟨V, W, β, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hβ, hN⟩ := exists_unfoldClass (by omega) hS
  exact rc_core hK0 hD3 hAP hy1 hVW hVW hc hc hφV hφV hφ0 hφ0 hτ hτ hU.exact hU.exact
    (hβ.mono fun p hp hpr => (hp hpr).2) (hβ.mono fun p hp hpr => (hp hpr).2) hN hN (Or.inl rfl)

theorem rc_orth (hK0 : K0Core m) (hD3 : D3e m) {y : ℝ} (hAP : ArchPkg m y) (hy1 : y ≤ 1)
    {S T : ParameterSystem} (hS : S ∈ CuspSet (m + 2)) (hT : T ∈ CuspSet (m + 2))
    (htw : ∀ t : ℝ, ¬ AgreeAlmostAll S fun p => (T p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I)))) :
    ∀ᶠ N in atTop, RealContinuation S T N y 0 := by
  obtain ⟨V, W, β, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hβ, hN⟩ := exists_unfoldClass (by omega) hS
  obtain ⟨V', W', γ, φ', τ', hVW', hc', hφV', hφ0', hU', hτ', hγ, hN'⟩ :=
    exists_unfoldClass (by omega) hT
  exact rc_core hK0 hD3 hAP hy1 hVW hVW' hc hc' hφV hφV' hφ0 hφ0' hτ hτ' hU.exact hU'.exact
    (hβ.mono fun p hp hpr => (hp hpr).2) (hγ.mono fun p hp hpr => (hp hpr).2) hN hN'
    (Or.inr ⟨rfl, Or.inr htw⟩)

theorem rc_shift (hK0 : K0Core m) (hD3 : D3e m) {y : ℝ} (hAP : ArchPkg m y) (hy1 : y ≤ 1)
    {S : ParameterSystem} (hS : S ∈ CuspSet (m + 2)) :
    ∀ᶠ N in atTop, ∀ u : ℝ, u ≠ 0 → RealContinuation S (shiftSystem S (u * Complex.I)) N y 0 := by
  classical
  obtain ⟨V, W, β, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hβ, hN⟩ := exists_unfoldClass (by omega) hS
  have hn1 : 1 ≤ m + 2 := by omega
  obtain ⟨c₁, ψa, hza, h0a, hτa, hEa⟩ := exists_zEig_good hVW hn1 hφV hφ0 hτ hU.exact
  obtain ⟨ψc, hψcV, hstc, ⟨y₁, hy₁⟩, hτc, hEc⟩ :=
    exists_one_ne hVW (by omega) hc hza.1 h0a hτa hEa
  have hzc : ψc ∈ Arch.KirLie.zEig V c₁ := hstc _ (Arch.KirLie.zEig_stable hn1 hVW c₁) hza
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hEc.and hβ)
  filter_upwards [eventually_ge_atTop N₁] with N hNN u hu
  have hpr : ∀ v : Place, (pr v).Prime := fun v => Fact.out
  set χ : TwChar (m + 2) := normTw (((-u : ℝ) : ℂ) * Complex.I) with hχ
  have hVW' := χ.isAutomorphicRep_tw hVW
  have hc' : ∀ ψ ∈ χ.twS V, IsCuspForm ψ := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact χ.isCuspForm_tw (hVW.1 ψ hψ) (hc ψ hψ)
  obtain ⟨c₂, hzd⟩ := zEig_tw χ hzc
  have hWc : WhitOK ψc := (hVW.1 ψc hψcV).whitOK
  have hWd : WhitOK (χ.tw ψc) := (hVW'.1 _ hzd.1).whitOK
  have hy₂ : whit (χ.tw ψc) (y₁, 1) ≠ 0 := by
    have h := whit_normTw (n := m + 2) (((-u : ℝ) : ℂ) * Complex.I) hWc hWd (y₁, 1)
    intro h0
    exact mul_ne_zero hy₁ (Complex.exp_ne_zero _) (h.symm.trans h0)
  have hEN : ∀ v : Place, N ≤ pr v → ExactAt ψc (pr v) (β (pr v)) := fun v hv =>
    (hN₁ (pr v) (hNN.trans hv)).1 (hpr v)
  have hSN : ∀ p ∈ primesFrom N, S p = Finset.univ.val.map (β p) := fun p hp =>
    ((hN₁ p (hNN.trans hp.2)).2 hp.1).2
  have hTN : ∀ p ∈ primesFrom N, shiftSystem S (u * Complex.I) p =
      Finset.univ.val.map fun i => χ.zp p * β p i := by
    intro p hp
    rw [shiftSystem, hSN p hp, Multiset.map_map]
    congr 1
    funext i
    show β p i * (p : ℂ) ^ (-((u : ℂ) * Complex.I)) = (p : ℂ) ^ (((-u : ℝ) : ℂ) * Complex.I) * β p i
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hNT : ∀ᶠ p in atTop, p.Prime → ‖(shiftSystem S (u * Complex.I) p).prod‖ = 1 := by
    filter_upwards [hN] with p hp hpr
    rw [shiftSystem, prod_map_mul_const, norm_mul, norm_pow, hp hpr, one_mul,
      Complex.norm_natCast_cpow_of_pos hpr.pos]
    simp
  have hττ : τ ≠ τ - ((m + 2 : ℕ) : ℝ) * (-u) := by
    intro h
    apply hu
    have h2 : ((m + 2 : ℕ) : ℝ) * u = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  exact rc_at hK0 hD3 hAP hy1 hVW hVW' hc hc' hzc hzd hy₁ hy₂ hτc (unitCentral_tw hτc (-u)) hEN
    (γ := fun p i => χ.zp p * β p i)
    (fun v hv => exactAt_normTw (((-u : ℝ) : ℂ) * Complex.I) (hpr v) (hEN v hv)) hSN hTN hN hNT
    (Or.inr ⟨rfl, Or.inl hττ⟩)

end Wrap

section NV

variable {m : ℕ}

theorem cuspSet_bound {S : ParameterSystem} (hS : S ∈ CuspSet (m + 2)) :
    ∀ᶠ N in atTop, ∀ p, p.Prime → N ≤ p →
      (∀ α ∈ S p, ‖α‖ ^ 2 ≤ p) ∧ ‖(S p).prod‖ = 1 ∧ Multiset.card (S p) = m + 2 := by
  obtain ⟨V, W, β, φ, τ, hVW, hc, hφV, hφ0, hU, hτ, hβ, hN⟩ := exists_unfoldClass (by omega) hS
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hU.exact.and hβ).and hN)
  filter_upwards [eventually_ge_atTop N₁] with N hN p hp hNp
  have hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)) := fun v hv =>
    (hN₁ (pr v) (hN.trans hv)).1.1 Fact.out
  have hd := hd_of_ne (r := m + 1) hVW (by omega) hc hφV hφ0 hτ hE
    (finSBS_nonneg ∅ fun _ => 0) (fun v _ => finSBS_good _ (Finset.notMem_empty v))
    (finMass_finSBS_ne_zero _ _)
  have hb := hβ_of_diag N β hd
  have hS' := ((hN₁ p (hN.trans hNp)).1.2 hp).2
  refine ⟨fun α hα => ?_, (hN₁ p (hN.trans hNp)).2 hp, by rw [hS']; simp⟩
  rw [hS'] at hα
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hα
  exact hb p ⟨hp, hNp⟩ i

theorem cuspSet_shift {n : ℕ} {S : ParameterSystem} (hS : S ∈ CuspSet n) (u : ℝ) :
    shiftSystem S (u * Complex.I) ∈ CuspSet n := by
  obtain ⟨hn, ⟨V, W, hVW, hc, s, hs⟩, hN⟩ := hS
  refine ⟨hn, ⟨V, W, hVW, hc, s + -(u * Complex.I), ?_⟩, ?_⟩
  · filter_upwards [hs] with p hp hpr
    obtain ⟨β, hβ, he⟩ := hp hpr
    refine ⟨β, hβ, ?_⟩
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    rw [shiftSystem, he, Multiset.map_map]
    congr 1
    funext z
    simp only [Function.comp_apply]
    rw [Complex.cpow_add _ _ hp0, mul_assoc]
  · filter_upwards [hN] with p hp hpr
    rw [shiftSystem, prod_map_mul_const, norm_mul, norm_pow, hp hpr, one_mul,
      Complex.norm_natCast_cpow_of_pos hpr.pos]
    simp

theorem rankinFactor_shift_self (S : ParameterSystem) (u : ℝ) {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    rankinFactor (shiftSystem S (u * Complex.I)) (shiftSystem S (u * Complex.I)) p s =
      rankinFactor S S p s := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h1 : (p : ℂ) ^ (-((u : ℂ) * Complex.I)) * (p : ℂ) ^ (-((u : ℂ) * -Complex.I)) = 1 := by
    rw [← Complex.cpow_add _ _ hp']
    ring_nf
    exact Complex.cpow_zero _
  unfold rankinFactor shiftSystem
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp_apply]
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply, map_mul, conj_natCast_cpow, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  linear_combination (α * starRingEnd ℂ β * (p : ℂ) ^ (-s)) * h1

theorem rc_shift_self {S : ParameterSystem} {N : ℕ} {y : ℝ} {e : ℕ} (u : ℝ)
    (h : RealContinuation S S N y e) :
    RealContinuation (shiftSystem S (u * Complex.I)) (shiftSystem S (u * Complex.I)) N y e := by
  obtain ⟨L, g, hA, he, hr, hp⟩ := h
  refine ⟨L, g, hA, he, hr, ?_⟩
  filter_upwards [hp] with s hs
  have e : (fun p : primesFrom N => rankinFactor (shiftSystem S (u * Complex.I))
      (shiftSystem S (u * Complex.I)) p (s : ℂ)) = fun p : primesFrom N => rankinFactor S S p (s : ℂ) :=
    funext fun p => rankinFactor_shift_self S u p.2.1.ne_zero _
  rw [e]
  exact hs

theorem shift_bound {S : ParameterSystem} (u : ℝ) {p : ℕ} (hp : p.Prime)
    (h : (∀ α ∈ S p, ‖α‖ ^ 2 ≤ p) ∧ ‖(S p).prod‖ = 1 ∧ Multiset.card (S p) = m + 2) :
    (∀ α ∈ shiftSystem S (u * Complex.I) p, ‖α‖ ^ 2 ≤ p) ∧
      ‖(shiftSystem S (u * Complex.I) p).prod‖ = 1 ∧
        Multiset.card (shiftSystem S (u * Complex.I) p) = m + 2 := by
  have hn : ‖(p : ℂ) ^ (-((u : ℂ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp
  refine ⟨fun α hα => ?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hα
    rw [norm_mul, hn, mul_one]
    exact h.1 a ha
  · rw [shiftSystem, prod_map_mul_const, norm_mul, norm_pow, h.2.1, hn, one_pow, one_mul]
  · rw [shiftSystem, Multiset.card_map, h.2.2]

theorem nv_cusp (hK0 : K0Core m) (hD3 : D3e m) (hAP : ArchPkg m ((2 * (m + 2) : ℕ) : ℝ)⁻¹)
    {S T : ParameterSystem} (hS : S ∈ CuspSet (m + 2)) (hT : T ∈ CuspSet (m + 2))
    (htw : ∀ t : ℝ, ¬ AgreeAlmostAll S fun p => (T p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I)))) :
    ∀ᶠ N in atTop, PoleData S T N 0 := by
  have hy1 : ((2 * (m + 2) : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  filter_upwards [cuspSet_bound hS, cuspSet_bound hT, rc_self hK0 hD3 hAP hy1 hS,
    rc_self hK0 hD3 hAP hy1 hT, rc_orth hK0 hD3 hAP hy1 hS hT htw] with N h1 h2 h3 h4 h5
  refine nv_main (d := 2 * (m + 2)) (by omega) (fun p hp hNp => (h1 p hp hNp).1)
    (fun p hp hNp => (h2 p hp hNp).1) (fun p hp hNp => ?_) (fun p hp hNp => (h1 p hp hNp).2.1)
    (fun p hp hNp => (h2 p hp hNp).2.1) h3 h4 h5
  rw [(h1 p hp hNp).2.2, (h2 p hp hNp).2.2]
  exact ⟨by omega, by omega⟩

theorem nv_shift (hK0 : K0Core m) (hD3 : D3e m) (hAP : ArchPkg m ((2 * (m + 2) : ℕ) : ℝ)⁻¹)
    {S : ParameterSystem} (hS : S ∈ CuspSet (m + 2)) :
    ∀ᶠ N in atTop, ∀ u : ℝ, u ≠ 0 → PoleData S (shiftSystem S (u * Complex.I)) N 0 := by
  have hy1 : ((2 * (m + 2) : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  filter_upwards [cuspSet_bound hS, rc_self hK0 hD3 hAP hy1 hS, rc_shift hK0 hD3 hAP hy1 hS]
    with N h1 h3 h5 u hu
  have h2 := fun p (hp : p.Prime) (hNp : N ≤ p) => shift_bound u hp (h1 p hp hNp)
  refine nv_main (d := 2 * (m + 2)) (by omega) (fun p hp hNp => (h1 p hp hNp).1)
    (fun p hp hNp => (h2 p hp hNp).1) (fun p hp hNp => ?_) (fun p hp hNp => (h1 p hp hNp).2.1)
    (fun p hp hNp => (h2 p hp hNp).2.1) h3 (rc_shift_self u h3) (h5 u hu)
  rw [(h1 p hp hNp).2.2, (h2 p hp hNp).2.2]
  exact ⟨by omega, by omega⟩

end NV

end Selberg.Automorphic.RS
