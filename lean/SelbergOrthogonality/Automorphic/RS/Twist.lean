module

public import SelbergOrthogonality.Automorphic.RS.CasShift
public import SelbergOrthogonality.Automorphic.RS.Conv
public import SelbergOrthogonality.Automorphic.Cusp.Exact
public import SelbergOrthogonality.Automorphic.Cusp.TorusCalc
public import SelbergOrthogonality.Automorphic.Cusp.Intertwine

@[expose] public section

noncomputable section

open Finset Matrix Filter Topology IsDedekindDomain

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce

variable {n : ℕ}

structure TwChar (n : ℕ) where
  om : AdelicGL n → ℂ
  c : ℂ
  zp : ℕ → ℂ
  mul : ∀ g g', om (g * g') = om g * om g'
  ne : ∀ g, om g ≠ 0
  rat : ∀ γ, om (rationalPoint γ) = 1
  loc : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
    ∀ h ∈ U, om (1, h) = 1
  smooth : RealSmooth om
  lie : ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X om = fun g => (c * ((trace X : ℝ) : ℂ)) * om g
  growth : FormGrowth om
  growthInv : FormGrowth fun g => (om g)⁻¹
  unip : ∀ (a : ℕ) (x : Idx n → ℝ), om (Cusp.unip a x, 1) = 1
  hecke : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} →
    ∀ κ ∈ localMaximalCompact (n := n) v, om (1, κ) = 1
  point : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} →
    ∀ k : ℕ, k ≤ n → ∀ t ∈ heckePoint (n := n) v p k, om (1, t) = zp p ^ k

namespace TwChar

variable (χ : TwChar n)

def tw (ψ : Fn n) : Fn n := fun g => ψ g * χ.om g

theorem tw_add (ψ φ : Fn n) : χ.tw (ψ + φ) = χ.tw ψ + χ.tw φ := by
  funext g; simp [tw, add_mul]

theorem tw_smul (x : ℂ) (ψ : Fn n) : χ.tw (x • ψ) = x • χ.tw ψ := by
  funext g; simp [tw, mul_assoc]

def twL : Fn n ≃ₗ[ℂ] Fn n where
  toFun := χ.tw
  invFun ψ := fun g => ψ g * (χ.om g)⁻¹
  map_add' := χ.tw_add
  map_smul' := χ.tw_smul
  left_inv ψ := by funext g; simp [tw, mul_assoc, mul_inv_cancel₀ (χ.ne g)]
  right_inv ψ := by funext g; simp [tw, mul_assoc, inv_mul_cancel₀ (χ.ne g)]

theorem twL_apply (ψ : Fn n) : χ.twL ψ = χ.tw ψ := rfl

theorem mul_fin (g : AdelicGL n) (h : GL (Fin n) FiniteAdeles) :
    χ.om (g.1, g.2 * h) = χ.om g * χ.om (1, h) := by
  rw [← χ.mul]
  congr 1
  exact Prod.ext (mul_one _).symm rfl

theorem mul_real (g : AdelicGL n) (k : GL (Fin n) ℝ) :
    χ.om (g.1 * k, g.2) = χ.om g * χ.om (k, 1) := by
  rw [← χ.mul]
  congr 1
  exact Prod.ext rfl (mul_one _).symm

theorem rightFinite_tw (h : GL (Fin n) FiniteAdeles) (ψ : Fn n) :
    rightFinite h (χ.tw ψ) = χ.om (1, h) • χ.tw (rightFinite h ψ) := by
  funext g
  simp only [rightFinite, tw, Pi.smul_apply, smul_eq_mul, χ.mul_fin]
  ring

theorem rightReal_tw (k : GL (Fin n) ℝ) (ψ : Fn n) :
    rightReal k (χ.tw ψ) = χ.om (k, 1) • χ.tw (rightReal k ψ) := by
  funext g
  simp only [rightReal, tw, Pi.smul_apply, smul_eq_mul, χ.mul_real]
  ring

theorem realSmooth_mul {ψ φ : Fn n} (hψ : RealSmooth ψ) (hφ : RealSmooth φ) :
    RealSmooth fun g => ψ g * φ g := by
  rw [realSmooth_iff] at hψ hφ ⊢
  intro h
  refine ((hψ h).mul (hφ h)).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [realFun, dite_eq_left hM']

theorem realSmooth_tw {ψ : Fn n} (hψ : RealSmooth ψ) : RealSmooth (χ.tw ψ) :=
  realSmooth_mul hψ χ.smooth

theorem hasDerivAt_om (X : Matrix (Fin n) (Fin n) ℝ) (g : AdelicGL n) :
    HasDerivAt (fun t : ℝ => χ.om (g.1 * expGL (t • X), g.2)) ((χ.c * ((trace X : ℝ) : ℂ)) * χ.om g) 0 := by
  have h := χ.smooth.hasDerivAt_lie X g.1 g.2 0
  have e : (g.1 * expGL ((0 : ℝ) • X), g.2) = g := by
    rw [zero_smul, expGL_zero, mul_one]
  rw [e, χ.lie X] at h
  exact h

theorem lieDeriv_tw {ψ : Fn n} (hψ : RealSmooth ψ) (X : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv X (χ.tw ψ) = χ.tw (lieDeriv X ψ + (χ.c * ((trace X : ℝ) : ℂ)) • ψ) := by
  funext g
  have h1 := hψ.hasDerivAt_lie X g.1 g.2 0
  have e : (g.1 * expGL ((0 : ℝ) • X), g.2) = g := by
    rw [zero_smul, expGL_zero, mul_one]
  rw [e] at h1
  have h2 := χ.hasDerivAt_om X g
  have hm : HasDerivAt (fun t : ℝ => ψ (g.1 * expGL (t • X), g.2) * χ.om (g.1 * expGL (t • X), g.2))
      (lieDeriv X ψ g * χ.om (g.1 * expGL ((0 : ℝ) • X), g.2) +
        ψ (g.1 * expGL ((0 : ℝ) • X), g.2) * ((χ.c * ((trace X : ℝ) : ℂ)) * χ.om g)) 0 :=
    h1.mul h2
  show deriv (fun t : ℝ => ψ (g.1 * expGL (t • X), g.2) * χ.om (g.1 * expGL (t • X), g.2)) 0 = _
  rw [hm.deriv]
  simp only [e, tw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lieDeriv_tw_single {ψ : Fn n} (hψ : RealSmooth ψ) (a b : Fin n) :
    lieDeriv (single a b (1 : ℝ)) (χ.tw ψ) = χ.tw (Dop χ.c a b ψ) := by
  rw [χ.lieDeriv_tw hψ]
  have e : χ.c * (((trace (single a b (1 : ℝ))) : ℝ) : ℂ) = if a = b then χ.c else 0 := by
    by_cases h : a = b
    · subst h
      simp [trace_single_eq_same]
    · simp [trace_single_eq_of_ne a b (1 : ℝ) h, h]
  rw [e]
  rfl

def smoothSub (n : ℕ) : Submodule ℂ (Fn n) where
  carrier := {ψ | RealSmooth ψ}
  add_mem' := RealSmooth.add
  zero_mem' := realSmooth_zero
  smul_mem' c _ h := h.smul c

theorem casZ_mem {W : Submodule ℂ (Fn n)}
    (hW : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W) {m : ℕ} (hm : m ≤ n)
    {ψ : Fn n} (hψ : ψ ∈ W) : casZ m ψ ∈ W := by
  unfold casZ
  split_ifs with h
  · exact W.smul_mem _ hψ
  · exact hW m (Nat.one_le_iff_ne_zero.mpr h) hm ψ hψ

theorem zFinite_tw {φ : Fn n} (hφs : RealSmooth φ)
    (hφ : ∃ W : Submodule ℂ (Fn n), FiniteDimensional ℂ W ∧ φ ∈ W ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W) :
    ∃ W : Submodule ℂ (Fn n), FiniteDimensional ℂ W ∧ χ.tw φ ∈ W ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W := by
  obtain ⟨W, hWf, hφW, hW⟩ := hφ
  set W₀ := W ⊓ smoothSub n
  have hW₀ : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W₀, casimir k ψ ∈ W₀ := by
    intro k hk hkn ψ hψ
    refine ⟨hW k hk hkn ψ hψ.1, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    show RealSmooth _
    rw [casimir_eq_opw hψ.2]
    exact realSmooth_sum _ fun a _ => realSmooth_opw hψ.2 0 _ a a
  have hW₀f : FiniteDimensional ℂ W₀ := Submodule.finiteDimensional_inf_left W (smoothSub n)
  refine ⟨W₀.map χ.twL.toLinearMap, inferInstance, ⟨φ, ⟨hφW, hφs⟩, rfl⟩, ?_⟩
  rintro k hk hkn _ ⟨ψ, hψ, rfl⟩
  have hs := casimir_shift (T := χ.tw) χ.c (fun _ h => χ.realSmooth_tw h) χ.tw_add χ.tw_smul
    (fun _ h a b => χ.lieDeriv_tw_single h a b) hψ.2 k hk
  simp only [LinearEquiv.coe_coe, twL_apply]
  rw [hs]
  refine ⟨_, W₀.sum_mem fun m hm => W₀.smul_mem _ ?_, rfl⟩
  have hmk : m ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hm)).trans hkn
  refine ⟨casZ_mem hW hmk hψ.1, ?_⟩
  show RealSmooth _
  unfold casZ
  split_ifs with h
  · exact hψ.2.smul _
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [casimir_eq_opw hψ.2]
    exact realSmooth_sum _ fun a _ => realSmooth_opw hψ.2 0 _ a a

theorem kFinite_tw {φ : Fn n}
    (hφ : FiniteDimensional ℂ
      (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ})) :
    FiniteDimensional ℂ
      (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k (χ.tw φ)}) := by
  set S := Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ}
  refine Submodule.finiteDimensional_of_le (S₂ := S.map χ.twL.toLinearMap) ?_
  rw [Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  rw [χ.rightReal_tw]
  exact Submodule.smul_mem _ _ ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, rfl⟩

theorem moderate_tw {φ : Fn n} (hφ : FormGrowth φ) : FormGrowth (χ.tw φ) := by
  intro h
  obtain ⟨C, N, hC0, hC⟩ := (hφ h).exists_nonneg
  obtain ⟨D, M, hD0, hD⟩ := (χ.growth h).exists_nonneg
  refine ⟨C * D, N + M, fun g => ?_⟩
  show ‖φ (g, h) * χ.om (g, h)‖ ≤ _
  rw [norm_mul, pow_add]
  calc ‖φ (g, h)‖ * ‖χ.om (g, h)‖ ≤ (C * realHeight g ^ N) * (D * realHeight g ^ M) :=
        mul_le_mul (hC g) (hD g) (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (realHeight_pos g).le N))
    _ = C * D * (realHeight g ^ N * realHeight g ^ M) := by ring

theorem rational_tw {φ : Fn n} (hφ : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n),
    φ (rationalPoint γ * g) = φ g) (γ : GL (Fin n) ℚ) (g : AdelicGL n) :
    χ.tw φ (rationalPoint γ * g) = χ.tw φ g := by
  simp only [tw, χ.mul, χ.rat, one_mul, hφ]

theorem loc_tw {φ : Fn n} (hφ : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ) :
    ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
      IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h (χ.tw φ) = χ.tw φ := by
  obtain ⟨U, hU, hφU⟩ := hφ
  obtain ⟨U', hU', homU⟩ := χ.loc
  refine ⟨U ⊓ U', hU.inter hU', fun h hh => ?_⟩
  rw [χ.rightFinite_tw, homU h hh.2, one_smul, hφU h hh.1]

theorem isAutomorphicForm_tw {φ : Fn n} (hφ : IsAutomorphicForm φ) :
    IsAutomorphicForm (χ.tw φ) where
  rational := χ.rational_tw hφ.rational
  smooth := χ.realSmooth_tw hφ.realSmooth
  locallyConstant := χ.loc_tw hφ.locallyConstant
  kFinite := χ.kFinite_tw hφ.kFinite
  zFinite := χ.zFinite_tw hφ.realSmooth hφ.zFinite
  moderate h := χ.moderate_tw hφ.formGrowth h

theorem tw_sub (ψ φ : Fn n) : χ.tw (ψ - φ) = χ.tw ψ - χ.tw φ := χ.twL.map_sub ψ φ

def twS (S : Submodule ℂ (Fn n)) : Submodule ℂ (Fn n) := S.map (χ.twL : Fn n →ₗ[ℂ] Fn n)

theorem tw_mem_twS {S : Submodule ℂ (Fn n)} {ψ : Fn n} : χ.tw ψ ∈ χ.twS S ↔ ψ ∈ S := by
  constructor
  · rintro ⟨ψ', h, e⟩
    rwa [← χ.twL.injective e]
  · intro h
    exact ⟨ψ, h, rfl⟩

theorem om_fin_mul (a b : GL (Fin n) FiniteAdeles) : χ.om (1, a * b) = χ.om (1, a) * χ.om (1, b) := by
  rw [← χ.mul]
  congr 1
  exact Prod.ext (mul_one 1).symm rfl

theorem om_unip_mul (a : ℕ) (x : Idx n → ℝ) (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    χ.om (Cusp.unip a x * y, h) = χ.om (y, h) := by
  have e : ((Cusp.unip a x * y, h) : AdelicGL n) = (Cusp.unip a x, 1) * (y, h) :=
    Prod.ext rfl (one_mul h).symm
  rw [e, χ.mul, χ.unip, one_mul]

theorem per_tw {a : ℕ} {φ : Fn n} {h : GL (Fin n) FiniteAdeles} {L : ℕ} (hP : Per a φ h L) :
    Per a (χ.tw φ) h L := by
  intro k y
  show φ (_, h) * χ.om (_, h) = φ (y, h) * χ.om (y, h)
  rw [hP k y, χ.om_unip_mul]

theorem ct_tw {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (hs : RealSmooth φ) (g : AdelicGL n) :
    ct a (χ.tw φ) g = χ.om g * ct a φ g := by
  obtain ⟨L, hL, hP⟩ := hφ.per g.2
  rw [ct_eq ((χ.realSmooth_tw hs).continuous g.2) hL (χ.per_tw hP), ct_eq (hφ.cont g.2) hL hP]
  unfold ctAux
  rw [← smul_eq_mul, ← torusAvg_smul_fun]
  congr 1
  funext x
  show φ _ * χ.om _ = χ.om g • φ _
  rw [χ.om_unip_mul, smul_eq_mul, mul_comm]

theorem isCuspForm_tw {φ : Fn n} (hA : IsAutomorphicForm φ) (hc : IsCuspForm φ) :
    IsCuspForm (χ.tw φ) := by
  intro a ha han
  funext g
  rw [χ.ct_tw (hA.nice a) hA.realSmooth, hc a ha han]
  simp

theorem isStable_twS {S : Submodule ℂ (Fn n)} (hS : IsStable S) (hsm : ∀ ψ ∈ S, RealSmooth ψ) :
    IsStable (χ.twS S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩ h
    show rightFinite h (χ.tw ψ) ∈ _
    rw [χ.rightFinite_tw]
    exact Submodule.smul_mem _ _ ⟨_, hS.1 ψ hψ h, rfl⟩
  · rintro _ ⟨ψ, hψ, rfl⟩ k hk
    show rightReal k (χ.tw ψ) ∈ _
    rw [χ.rightReal_tw]
    exact Submodule.smul_mem _ _ ⟨_, hS.2.1 ψ hψ k hk, rfl⟩
  · rintro _ ⟨ψ, hψ, rfl⟩ X
    show lieDeriv X (χ.tw ψ) ∈ _
    rw [χ.lieDeriv_tw (hsm ψ hψ)]
    exact ⟨_, S.add_mem (hS.2.2 ψ hψ X) (S.smul_mem _ hψ), rfl⟩

theorem isStable_comap {U : Submodule ℂ (Fn n)} (hU : IsStable U)
    (hsm : ∀ ψ, χ.tw ψ ∈ U → RealSmooth ψ) :
    IsStable (U.comap (χ.twL : Fn n →ₗ[ℂ] Fn n)) := by
  refine ⟨fun ψ hψ h => ?_, fun ψ hψ k hk => ?_, fun ψ hψ X => ?_⟩
  · have hψ' : χ.tw ψ ∈ U := hψ
    show χ.tw (rightFinite h ψ) ∈ U
    have e : χ.tw (rightFinite h ψ) = (χ.om (1, h))⁻¹ • rightFinite h (χ.tw ψ) := by
      rw [χ.rightFinite_tw, smul_smul, inv_mul_cancel₀ (χ.ne _), one_smul]
    rw [e]
    exact U.smul_mem _ (hU.1 _ hψ' h)
  · have hψ' : χ.tw ψ ∈ U := hψ
    show χ.tw (rightReal k ψ) ∈ U
    have e : χ.tw (rightReal k ψ) = (χ.om (k, 1))⁻¹ • rightReal k (χ.tw ψ) := by
      rw [χ.rightReal_tw, smul_smul, inv_mul_cancel₀ (χ.ne _), one_smul]
    rw [e]
    exact U.smul_mem _ (hU.2.1 _ hψ' k hk)
  · have hψ' : χ.tw ψ ∈ U := hψ
    show χ.tw (lieDeriv X ψ) ∈ U
    have e : χ.tw (lieDeriv X ψ) =
        lieDeriv X (χ.tw ψ) - (χ.c * ((trace X : ℝ) : ℂ)) • χ.tw ψ := by
      rw [χ.lieDeriv_tw (hsm ψ hψ), χ.tw_add, χ.tw_smul, add_sub_cancel_right]
    rw [e]
    exact U.sub_mem (hU.2.2 _ hψ' X) (U.smul_mem _ hψ')

theorem isAutomorphicRep_tw {V W : Submodule ℂ (Fn n)} (h : IsAutomorphicRep V W) :
    IsAutomorphicRep (χ.twS V) (χ.twS W) := by
  obtain ⟨hA, hV, hW, hlt, hirr⟩ := h
  have hsm : ∀ ψ ∈ V, RealSmooth ψ := fun ψ hψ => (hA ψ hψ).realSmooth
  refine ⟨?_, χ.isStable_twS hV hsm, χ.isStable_twS hW fun ψ hψ => hsm ψ (hlt.le hψ), ?_, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact χ.isAutomorphicForm_tw (hA ψ hψ)
  · exact Submodule.map_strictMono_of_injective χ.twL.injective hlt
  · intro U hU hWU hUV
    have hUV' : ∀ ψ, χ.tw ψ ∈ U → ψ ∈ V := fun ψ hψ => χ.tw_mem_twS.mp (hUV hψ)
    have hU0 := χ.isStable_comap hU fun ψ hψ => hsm ψ (hUV' ψ hψ)
    have h1 : W ≤ U.comap (χ.twL : Fn n →ₗ[ℂ] Fn n) := Submodule.map_le_iff_le_comap.mp hWU
    have h2 : U.comap (χ.twL : Fn n →ₗ[ℂ] Fn n) ≤ V := fun ψ hψ => hUV' ψ hψ
    have hU' : U = χ.twS (U.comap (χ.twL : Fn n →ₗ[ℂ] Fn n)) :=
      (Submodule.map_comap_eq_of_surjective χ.twL.surjective U).symm
    rcases hirr _ hU0 h1 h2 with e | e
    · left
      rw [hU', e]
    · right
      rw [hU', e]

theorem satakeAt_tw {V W : Submodule ℂ (Fn n)} {p : ℕ}
    (hH : ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ κ ∈ localMaximalCompact (n := n) v, χ.om (1, κ) = 1)
    (hP : ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ k : ℕ, k ≤ n → ∀ t ∈ heckePoint (n := n) v p k, χ.om (1, t) = χ.zp p ^ k)
    {β : Fin n → ℂ} (h : SatakeAt V W p β) :
    SatakeAt (χ.twS V) (χ.twS W) p fun i => χ.zp p * β i := by
  have hinv : ∀ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} → ∀ φ : Fn n,
      ∀ κ ∈ localMaximalCompact (n := n) v,
        rightFinite κ (χ.tw φ) - χ.tw φ = χ.tw (rightFinite κ φ - φ) := by
    intro v hv φ κ hκ
    rw [χ.rightFinite_tw, hH v hv κ hκ, one_smul, χ.tw_sub]
  refine ⟨fun v hv => ?_, fun v hv φ' hφ' hI k hk1 hkn R hR => ?_⟩
  · obtain ⟨φ, hφV, hφW, hφI⟩ := h.1 v hv
    refine ⟨χ.tw φ, ⟨φ, hφV, rfl⟩, fun hm => hφW (χ.tw_mem_twS.mp hm), fun κ hκ => ?_⟩
    rw [hinv v hv φ κ hκ]
    exact ⟨_, hφI κ hκ, rfl⟩
  · obtain ⟨φ, hφV, rfl⟩ := hφ'
    have hφI : InvariantModulo W (localMaximalCompact v) φ := fun κ hκ => by
      have := hI κ hκ
      rw [show (χ.twL : Fn n →ₗ[ℂ] Fn n) φ = χ.tw φ from rfl, hinv v hv φ κ hκ] at this
      exact χ.tw_mem_twS.mp this
    have hS := h.2 v hv φ hφV hφI k hk1 hkn R hR
    have hr : ∀ r ∈ R, rightFinite r (χ.tw φ) = χ.zp p ^ k • χ.tw (rightFinite r φ) := by
      intro r hr
      obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hR.1 r hr
      rw [χ.rightFinite_tw, χ.om_fin_mul, χ.om_fin_mul, hH v hv κ₁ h1, hH v hv κ₂ h2,
        hP v hv k hkn t ht, one_mul, mul_one]
    have hes : (univ.val.map fun i => χ.zp p * β i).esymm k =
        χ.zp p ^ k * (univ.val.map β).esymm k := by
      rw [← smul_eq_mul, Multiset.pow_smul_esymm, Multiset.map_map]
      rfl
    show (∑ r ∈ R, rightFinite r (χ.tw φ)) - _ • χ.tw φ ∈ _
    rw [sum_congr rfl hr, ← smul_sum, hes]
    refine ⟨χ.zp p ^ k • _, W.smul_mem _ hS, ?_⟩
    show χ.twL _ = _
    rw [map_smul, map_sub, map_sum, map_smul, smul_sub, smul_smul]
    congr 1
    congr 1
    ring

theorem nearSatake_tw {V W : Submodule ℂ (Fn n)} {S : ℕ → Multiset ℂ}
    (hS : ∀ᶠ p in atTop, p.Prime → ∃ β : Fin n → ℂ, SatakeAt V W p β ∧
      S p = (univ.val.map β).map (· * χ.zp p)) :
    ∀ᶠ p in atTop, p.Prime → ∃ β : Fin n → ℂ, SatakeAt (χ.twS V) (χ.twS W) p β ∧
      S p = univ.val.map β := by
  filter_upwards [hS, χ.hecke, χ.point] with p hp hH hP hpr
  obtain ⟨β, hβ, e⟩ := hp hpr
  refine ⟨_, χ.satakeAt_tw (hH hpr) (hP hpr) hβ, ?_⟩
  rw [e, Multiset.map_map]
  congr 1
  funext i
  exact mul_comm _ _

theorem cuspSet_exact_of {σ : ℕ → Multiset ℂ} (hσ : σ ∈ CuspSet n) (s : ℂ)
    {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hc : ∀ φ ∈ V, IsCuspForm φ)
    (hs : ∀ᶠ p in atTop, p.Prime →
      ∃ β : Fin n → ℂ, SatakeAt V W p β ∧ σ p = (univ.val.map β).map (· * (p : ℂ) ^ s))
    (hz : ∀ᶠ p in atTop, p.Prime → χ.zp p = (p : ℂ) ^ s) :
    ∃ V' W' : Submodule ℂ (Fn n), IsAutomorphicRep V' W' ∧ (∀ φ ∈ V', IsCuspForm φ) ∧
      (∀ᶠ p in atTop, p.Prime → ∃ β : Fin n → ℂ, SatakeAt V' W' p β ∧ σ p = univ.val.map β) ∧
      ∀ᶠ p in atTop, p.Prime → ‖(σ p).prod‖ = 1 := by
  refine ⟨χ.twS V, χ.twS W, χ.isAutomorphicRep_tw hVW, ?_, χ.nearSatake_tw ?_, hσ.2.2⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact χ.isCuspForm_tw (hVW.1 φ hφ) (hc φ hφ)
  · filter_upwards [hs, hz] with p hp hzp hpr
    rw [hzp hpr]
    exact hp hpr

end TwChar

end Selberg.Automorphic.RS
