module

public import SelbergDefinitions.Artin.MovingSetup
public import SelbergOrthogonality.Artin.RH
public import SelbergOrthogonality.Artin.TwistsData
public import SelbergOrthogonality.Artin.MovingCont
public import SelbergOrthogonality.NearOne.StartSel
public import SelbergOrthogonality.Boundary.Convolution
public import SelbergOrthogonality.TwistPrimitive.Completed
public import SelbergOrthogonality.ZeroCount.HeckeCount

@[expose] public section

noncomputable section

open Complex Filter Set PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection PowerRH

lemma geom_mul_rescale (x t : ℂ) : Boundary.geom (x * t) = rescale t (Boundary.geom x) := by
  ext n
  simp [Boundary.geom, coeff_rescale, mul_pow]
  ring

lemma unitFactor_rescale {d : ℕ} (x : Fin d → ℂ) (t : ℂ) :
    unitFactor (fun j => x j * t) = rescale t (unitFactor x) := by
  rw [Boundary.unitFactor_eq, Boundary.unitFactor_eq, map_prod]
  exact Finset.prod_congr rfl fun j _ => geom_mul_rescale _ _

lemma twist_mult {a : Coeff} (ha : a.IsMultiplicative) (χ : PrimChar) :
    (twist a χ).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · simp [twist, ha.map_one]
  · simp only [twist, ArithmeticFunction.coe_mk, ha.map_mul_of_coprime hmn, Nat.cast_mul, map_mul]
    ring

theorem twist_eulerCoeff_unit {d : ℕ} (α : ℕ → Fin d → ℂ) (χ : PrimChar) :
    twist (eulerCoeff fun p => unitFactor (α p)) χ =
      eulerCoeff fun p => unitFactor (fun j => α p j * χ.χ p) := by
  have h1 : ∀ x : Fin d → ℂ, constantCoeff (unitFactor x) = 1 := fun x => by
    rw [Boundary.unitFactor_eq, map_prod]
    exact Finset.prod_eq_one fun j _ => by simp [Boundary.geom]
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (twist_mult (Boundary.eulerCoeff_isMultiplicative _) χ) _
    (Boundary.eulerCoeff_isMultiplicative _)).mpr fun p k hp => ?_
  simp only [twist, ArithmeticFunction.coe_mk]
  rw [Boundary.eulerCoeff_prime_pow _ hp (h1 _) k, Boundary.eulerCoeff_prime_pow _ hp (h1 _) k,
    unitFactor_rescale, coeff_rescale, Nat.cast_pow, map_pow]
  ring

theorem twist_unit_eq_prod {d : ℕ} (α : ℕ → Fin d → ℂ) (χ : PrimChar) :
    twist (eulerCoeff fun p => unitFactor (α p)) χ =
      ∏ j, cmult fun p => α p j * χ.χ p := by
  rw [twist_eulerCoeff_unit]
  have e : (fun p => unitFactor (fun j => α p j * χ.χ p)) =
      fun p => ∏ j, (1 - C (α p j * χ.χ p) * X)⁻¹ := by
    funext p
    unfold unitFactor
    rw [Boundary.inv_prod]
  rw [e, NearOne.eulerCoeff_prod' _ fun j _ p _ => NearOne.cc_inv_linear _]
  exact Finset.prod_congr rfl fun j _ => NearOne.eulerCoeff_geom _

theorem ramanujan_globalEuler_twist {d : ℕ} {a : Coeff} {α : ℕ → Fin d → ℂ}
    (h : UnitEuler d a α) (χ : PrimChar) : Ramanujan (twist a χ) ∧ GlobalEuler (twist a χ) := by
  have hmul : ∀ a b : Coeff, Ramanujan a ∧ GlobalEuler a → Ramanujan b ∧ GlobalEuler b →
      Ramanujan (a * b) ∧ GlobalEuler (a * b) := fun a b ha hb =>
    ⟨ha.1.mul hb.1, ha.2.mul hb.2 fun s hs =>
      ArithmeticFunction.LSeries_mul' (ha.1.summable hs) (hb.1.summable hs)⟩
  have hone : Ramanujan (1 : Coeff) ∧ GlobalEuler (1 : Coeff) :=
    ⟨SelbergClass.one.2.1, SelbergClass.one.2.2.1⟩
  have hc : ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ ≤ 1) →
      Ramanujan (cmult c) ∧ GlobalEuler (cmult c) := fun c hc =>
    ⟨cmult_ramanujan hc, globalEuler_of_local (cmult_mult c) (cmult_ramanujan hc) (cmult_euler hc)⟩
  rw [h.2, twist_unit_eq_prod]
  refine Finset.prod_induction _ _ hmul hone fun j _ => hc _ fun p hp => ?_
  rw [norm_mul, (h.1 p hp).1 j, one_mul]
  exact χ.χ.norm_le_one _

theorem selbergClass_twist {d : ℕ} {a : Coeff} {α : ℕ → Fin d → ℂ} (h : UnitEuler d a α)
    (χ : PrimChar) (hE : IsEntire (twist a χ)) : SelbergClass (twist a χ) := by
  obtain ⟨A, g, hg⟩ := hE
  have h1 : twist a χ 1 = 1 := by
    simp only [twist, ArithmeticFunction.coe_mk, Nat.cast_one, map_one, mul_one]
    rw [h.2]
    exact Boundary.eulerCoeff_one_apply _
  obtain ⟨hr, he⟩ := ramanujan_globalEuler_twist h χ
  exact ⟨h1, hr, he, A, 0, g, hg⟩

theorem twRootUnit_eq (d L : ℕ) (χ : PrimChar) :
    twRootUnit d L χ = ⟨twistRoot d L χ, Automorphic.twistRoot_norm d L χ⟩ := by
  apply Subtype.ext
  unfold twRootUnit
  have h : ∃ z : {w : ℂ // ‖w‖ = 1}, z.val = twistRoot d L χ :=
    ⟨⟨_, Automorphic.twistRoot_norm d L χ⟩, rfl⟩
  exact Classical.epsilon_spec h

theorem twArch_eq (d L : ℕ) (χ : PrimChar) :
    twArch d L χ = twistArchimedean d L (twistE d χ) χ.pos (Automorphic.twistRoot_norm d L χ) :=
  congrArg (fun w : {z : ℂ // ‖z‖ = 1} => twistArchimedean d L (twistE d χ) χ.pos w.property)
    (twRootUnit_eq d L χ)

theorem twist_xi {d L : ℕ} {χ : PrimChar} {a : Coeff} {Λ : ℂ → ℂ}
    (hc : TwistCompletion d L χ a Λ) (hg : QuadraticGrowth Λ)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (twist a χ) s) :
    Continuation (twist a χ) (twArch d L χ) 0 (twistFinitePart (twArch d L χ) (twC d L χ) Λ) ∧
      ∀ s, Explicit.xi (twArch d L χ) 0 (twistFinitePart (twArch d L χ) (twC d L χ) Λ) s =
        ((twC d L χ : ℝ) : ℂ)⁻¹ * Λ s := by
  obtain ⟨hd, h1, hfe⟩ := hc
  have hw := Automorphic.twistRoot_norm d L χ
  have hC := twistGammaConstant_pos d L (twistE d χ)
  have hser : ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => LSeries.term (twist a χ) s n *
      ((twC d L χ : ℂ) * (twArch d L χ).factor s)) (Λ s) := by
    intro s hs'
    have e1 : (twC d L χ : ℂ) * (twArch d L χ).factor s =
        (χ.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L χ s := by
      rw [twC, twArch_eq, ← twistGamma_factor d L _ χ.pos hw s, scale_cpow, twistGammaFactor_eq]
    rw [e1, h1 s hs']
    have h := HasSum.mul_right ((χ.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L χ s)
      (hs s hs').LSeriesHasSum
    convert h using 1
    ring
  have hcont := twistFinitePart_continuation hC hd hg hser (by rw [twArch_eq]; exact hfe)
  refine ⟨hcont, fun s => ?_⟩
  have hpos : ∀ z : ℂ, 0 < z.re → Explicit.xiR (twArch d L χ) 0
      (twistFinitePart (twArch d L χ) (twC d L χ) Λ) z = ((twC d L χ : ℝ) : ℂ)⁻¹ * Λ z := by
    intro z hz
    have hf := (twArch d L χ).factor_ne hz
    unfold Explicit.xiR twistFinitePart
    rw [(twArch d L χ).reciprocal_eq, pow_zero, one_mul]
    field_simp
  unfold Explicit.xi
  split_ifs with h0
  · exact hpos s h0
  · have hre : 0 < (1 - conj s).re := by
      simp only [sub_re, one_re, conj_re]; linarith [not_lt.mp h0]
    rw [hpos _ hre, map_mul, map_inv₀, Complex.conj_ofReal]
    have hr : (twArch d L χ).root = twistRoot d L χ := by rw [twArch_eq]; rfl
    rw [hr, hfe s]
    ring

theorem ne_one_of_xi_zero {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (hc : Continuation a A 0 g)
    {s : ℂ} (hs : 0 < s.re) (hz : Explicit.xi A 0 g s = 0) : a ≠ 1 := by
  rintro rfl
  have h1 : ∀ z : ℂ, 1 < z.re → g z = 1 := by
    intro z hz
    have h := hc.series z hz
    rw [pow_zero, div_one] at h
    have h' : LSeriesHasSum (⇑(1 : Coeff)) z 1 := by
      unfold LSeriesHasSum
      convert hasSum_single (f := LSeries.term (⇑(1 : Coeff)) z) 1 (fun n hn => ?_) using 1
      · simp [LSeries.term]
      · rcases eq_or_ne n 0 with rfl | h0
        · simp [LSeries.term]
        · simp [LSeries.term, h0, ArithmeticFunction.one_apply_ne hn]
    exact h.unique h'
  have hg1 : g = fun _ => 1 := by
    have ha : AnalyticOnNhd ℂ g Set.univ := fun z _ => hc.entire.analyticAt z
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) Set.univ := fun z _ => analyticAt_const
    refine ha.eq_of_eventuallyEq hb (z₀ := 2) ?_
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact h1 z hz
  unfold Explicit.xi at hz
  split_ifs at hz
  rw [Explicit.xiR, hg1, pow_zero, one_mul, mul_one] at hz
  exact (A.factor_ne hs) hz

theorem movAt_of {d L : ℕ} {χ : PrimChar} {a : Coeff} {α : ℕ → Fin d → ℂ} {M Lam : ℂ → ℂ}
    (hU : UnitEuler d a α) (hE : IsEntire (twist a χ))
    (hc : TwistCompletion d L χ a fun s => M s * Lam s) (hg : QuadraticGrowth fun s => M s * Lam s)
    (hz : ∃ s : ℂ, 0 < s.re ∧ Lam s = 0) : MovAt d L χ a M Lam := by
  have hsel := selbergClass_twist hU χ hE
  obtain ⟨hcont, hxi⟩ := twist_xi hc hg fun s hs => hsel.2.1.summable hs
  obtain ⟨s, hs, h0⟩ := hz
  exact ⟨hsel, ne_one_of_xi_zero hcont hs (by rw [hxi, h0]; simp), hcont, hxi⟩

theorem family_setup {d L : ℕ} (hL1 : 1 ≤ L) (T : Types d) (P : Params) (hts : P.ts ≤ 1 / 2)
    (hts4 : 1 / 4 ≤ P.ts) (hCL : T.CLval ≤ P.CL) {CH : ℝ} (hCH : 0 ≤ CH)
    {ι : Type} [DecidableEq ι] (X : Chars ι) (f : ι → PrimChar)
    (hval : ∀ i n, X.val i n = (f i).χ n)
    (K : Kernel X (3 / 4 - P.θ) CH) (Γ : GammaData P X)
    (G J M : ι → ℂ → ℂ) (v ω : ι → ℂ)
    (e1 : ∀ i s, Γ.G i s = G i s) (e2 : ∀ i, Γ.ω i = ω i)
    (e3 : ∀ i t, Γ.ℓ i t = Real.log (X.q i * (L + |t|)))
    (e4 : ∀ i t, lstar P (1 / 4) ≤ Γ.ℓ i t) (e5 : Γ.η ≤ etastar P CH)
    (hG : ∀ i, HG (G i))
    (hGJ : ∀ i (s : ℂ), 1 < s.re →
      G i s * J i s = ((f i).q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L (f i) s)
    (hMd : ∀ i, Differentiable ℂ (M i)) (hMg : ∀ i, QuadraticGrowth (M i))
    (hM1 : ∀ i (s : ℂ), 1 < s.re → M i s = J i s * LSeries (twist T.Ac (f i)) s)
    (hMfe : ∀ i s, M i s = v i * conj (M i (1 - conj s)))
    (hvω : ∀ i, ω i * v i = twistRoot d L (f i)) :
    ∃ (A : Data ι) (hS : A.Small), A.P = P ∧ A.κ = 1 / 4 ∧ (∀ i n, A.X.val i n = (f i).χ n) ∧
      (∀ i, A.X.q i = X.q i) ∧ (∀ i s, A.Γ.G i s = G i s) ∧
      (∀ i t, A.Γ.ℓ i t = Real.log (A.X.q i * (L + |t|))) ∧ (∀ i t, A.Γ.E i t = Γ.E i t) ∧
      ∀ (u : Nat.Primes → ℝ) (hu : ∀ p, |u p| ≤ A.κ / (p : ℝ)) (F : (A.withU u hu).Fix),
        (∀ p, |famτ _ F p| < 1) ∧ Summable (fun p : Nat.Primes => |famτ _ F p| / (p : ℝ)) ∧
        ∀ i : ι, IsEntire (twist (T.Fc (famτ _ F)) (f i)) ∧
          HasDegree (twist (T.Fc (famτ _ F)) (f i)) d ∧
          (∀ s, (F.toSol (A.small_withU hS hu)).Lam i s = 0 →
            s.re = 1 / 2 ∧ deriv ((F.toSol (A.small_withU hS hu)).Lam i) s ≠ 0) ∧
          TwistCompletion d L (f i) (T.Fc (famτ _ F))
            (fun s => M i s * (F.toSol (A.small_withU hS hu)).Lam i s) ∧
          FiniteOrder (fun s => M i s * (F.toSol (A.small_withU hS hu)).Lam i s) ∧
          BoundedStrips (fun s => M i s * (F.toSol (A.small_withU hS hu)).Lam i s) ∧
          MovAt d L (f i) (T.Fc (famτ _ F)) (M i) ((F.toSol (A.small_withU hS hu)).Lam i) := by
  have h0 : ∀ p : Nat.Primes, |(0 : Nat.Primes → ℝ) p| ≤ (1 / 4) / (p : ℝ) := fun p => by
    simp only [Pi.zero_apply, abs_zero]
    positivity
  refine ⟨famData T P hts hCL hCH K Γ 0 h0,
    small_of (famData T P hts hCL hCH K Γ 0 h0) hts4 le_rfl e4 e5, rfl, rfl, hval,
    fun _ => rfl, e1, e3, fun _ _ => rfl, fun u hu F => ?_⟩
  obtain ⟨hτ, hτs, h⟩ := family_fix hL1 T P hts hCL hCH X f hval K Γ G J M v ω e1 e2 e3 hG hGJ
    hMd hMg hM1 hMfe hvω u hu _ F
  refine ⟨hτ, hτs, fun i => ?_⟩
  obtain ⟨hI, hD, hz, hc, hF, hB, hg⟩ := h i
  refine ⟨hI, hD, hz, hc, hF, hB, movAt_of (T.unitEuler_Fc hτ) hI hc hg ⟨_, ?_,
    (Sol.Lam_zero_iff _ i _).mpr ⟨0, rfl⟩⟩⟩
  simp

open Classical in
theorem rh_setup {d : ℕ} (hd : 9 ≤ d) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 1 ≤ L ∧ ∃ (A : Data PrimChar) (hS : A.Small),
      A.P.r = r ∧ A.P.θ = 7 / 30 ∧ A.κ = 1 / 4 ∧ (∀ χ n, A.X.val χ n = χ.χ n) ∧ (∀ χ, A.X.q χ = χ.q) ∧
      (∀ χ s, A.Γ.G χ s = archG charsP par (archTwists d L) χ s) ∧
      (∀ χ t, A.Γ.ℓ χ t = Real.log (A.X.q χ * (L + |t|))) ∧
      (∃ CE : ℝ, ∀ χ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-(((d : ℝ) - 2 * r) * (7 / 30)))) ∧
      ∀ (u : Nat.Primes → ℝ) (hu : ∀ p, |u p| ≤ A.κ / (p : ℝ)) (F : (A.withU u hu).Fix),
        RHData d L (fun _ => True) ((rhTypes d (by omega)).Fc (famτ _ F))
          ((rhTypes d (by omega)).alp (famτ _ F)) ∧
        ∀ χ, MovAt d L χ ((rhTypes d (by omega)).Fc (famτ _ F)) (fun _ => 1)
          ((F.toSol (A.small_withU hS hu)).Lam χ) := by
  classical
  have hd5 : 5 ≤ d := by omega
  set T := rhTypes d hd5 with hT
  set P := artP T.CLval r hr0 with hP
  have hθ : P.θ = 7 / 30 := rfl
  have hr : P.r = r := rfl
  have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CH, hCH, ⟨K⟩⟩ := kernel_dir (σ₀ := 3 / 4 - P.θ) (by rw [hθ]; norm_num)
  have hη := (prop_rh.{0} P CH (1 / 4) hCH (by norm_num)
    (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num) le_rfl).1
  have hev := rhGamma P (by rw [hr]; linarith) (d := d) (A := 2)
    (by rw [hθ, hr]; linarith) (by rw [hθ, hr]; linarith) charsP par (fun _ => rfl) par_bar
    (fun a ha => summable_primChar ha) hη (lstar P (1 / 4))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hΓ, hL1⟩ := hL₀ L hL
  refine ⟨hL1, ?_⟩
  obtain ⟨Γ, e1, e2, e3, e4, e5, e6⟩ := hΓ (twistRoot d L) (Automorphic.twistRoot_norm d L)
    (fun χ => Automorphic.twistRoot_conj d L (χ := χ) (χ' := pbar χ) ⟨rfl, val_inv χ⟩)
  obtain ⟨A, hS, hAP, hAκ, hAv, hAq, hAG, hAℓ, hAE, h⟩ := family_setup hL1 T P le_rfl
    (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num) (le_max_right _ _) hCH charsP id (fun _ _ => rfl)
    K Γ (archG charsP par (archTwists d L)) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1)
    (twistRoot d L) e1 e2 e3 e4 e5 (fun χ => HG_archG charsP par (adm_archTwists d L) χ)
    (fun χ s _ => archG_mul d L χ s) (fun _ => differentiable_const 1) (fun _ => qg_const 1)
    (fun χ s hs => by rw [id_eq, lseries_Ac_rh hd5 χ hs]; ring) (fun χ s => by simp)
    (fun χ => mul_one _)
  refine ⟨A, hS, by rw [hAP]; exact hr, by rw [hAP]; exact hθ, hAκ, hAv, hAq, hAG, hAℓ,
    ⟨_, fun i t => by rw [hAE i t]; have h6 := e6 i t; rwa [hr, hθ] at h6⟩, fun u hu F => ?_⟩
  obtain ⟨hτ, hτs, hall⟩ := h u hu F
  refine ⟨rhData_of hd5 trivial hτ hτs fun χ _ => ?_, fun χ => (hall χ).2.2.2.2.2.2⟩
  obtain ⟨hI, hD, hz, hc, hF, hB, -⟩ := hall χ
  refine ⟨hI, hD, _, hc, hF, hB, fun s h0 => ?_⟩
  simp only [one_mul] at h0 ⊢
  exact hz s h0

theorem rh_setup0 {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 1 ≤ L ∧ ∃ (A : Data Unit) (hS : A.Small),
      A.P.r = r ∧ A.P.θ = 7 / 30 ∧ A.κ = 1 / 4 ∧ (∀ i n, A.X.val i n = PrimChar.one.χ n) ∧
      (∀ i, A.X.q i = 1) ∧
      (∀ i s, A.Γ.G i s = archG chars0 (fun _ => par PrimChar.one) (archTwists d L) i s) ∧
      (∀ i t, A.Γ.ℓ i t = Real.log (A.X.q i * (L + |t|))) ∧
      (∃ CE : ℝ, ∀ i t, A.Γ.E i t ≤ CE * (2 + |t|) ^ (-(((d : ℝ) - 2 * r) * (7 / 30)))) ∧
      ∀ (u : Nat.Primes → ℝ) (hu : ∀ p, |u p| ≤ A.κ / (p : ℝ)) (F : (A.withU u hu).Fix),
        RHData d L (fun χ => χ.q = 1) ((rhTypes d hd).Fc (famτ _ F))
          ((rhTypes d hd).alp (famτ _ F)) ∧
        MovAt d L PrimChar.one ((rhTypes d hd).Fc (famτ _ F)) (fun _ => 1)
          ((F.toSol (A.small_withU hS hu)).Lam ()) := by
  classical
  set T := rhTypes d hd with hT
  set P := artP T.CLval r hr0 with hP
  have hθ : P.θ = 7 / 30 := rfl
  have hr : P.r = r := rfl
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CH, hCH, ⟨K⟩⟩ := kernel_zeta (X := chars0) (fun _ _ => rfl) (fun _ => rfl)
    (σ₀ := 3 / 4 - P.θ) (by rw [hθ]; norm_num)
  have hη := (prop_rh.{0} P CH (1 / 4) hCH (by norm_num)
    (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num) le_rfl).1
  have hev := rhGamma P (by rw [hr]; linarith) (d := d) (A := 0)
    (by rw [hθ, hr]; linarith) (by rw [hθ, hr]; linarith) chars0 (fun _ => par PrimChar.one)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => Summable.of_finite)
    hη (lstar P (1 / 4))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hΓ, hL1⟩ := hL₀ L hL
  refine ⟨hL1, ?_⟩
  have hc1 : twistRoot d L PrimChar.one = conj (twistRoot d L PrimChar.one) :=
    Automorphic.twistRoot_conj d L (χ := PrimChar.one) (χ' := PrimChar.one)
      ⟨rfl, fun n => by rw [one_char_apply', map_one]⟩
  obtain ⟨Γ, e1, e2, e3, e4, e5, e6⟩ := hΓ (fun _ => twistRoot d L PrimChar.one)
    (fun _ => Automorphic.twistRoot_norm d L _) (fun _ => hc1)
  obtain ⟨A, hS, hAP, hAκ, hAv, hAq, hAG, hAℓ, hAE, h⟩ := family_setup hL1 T P le_rfl
    (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num) (le_max_right _ _) hCH chars0
    (fun _ => PrimChar.one) (fun _ n => (one_char_apply' _).symm)
    K Γ (archG chars0 (fun _ => par PrimChar.one) (archTwists d L)) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ => 1) (fun _ => twistRoot d L PrimChar.one)
    e1 e2 e3 e4 e5 (fun i => HG_archG chars0 _ (adm_archTwists d L) i)
    (fun _ s _ => archG_mul0 d L s) (fun _ => differentiable_const 1) (fun _ => qg_const 1)
    (fun _ s hs => by rw [lseries_Ac_rh hd PrimChar.one hs]; ring) (fun _ s => by simp)
    (fun _ => mul_one _)
  refine ⟨A, hS, by rw [hAP]; exact hr, by rw [hAP]; exact hθ, hAκ, hAv, fun i => hAq i, hAG, hAℓ,
    ⟨_, fun i t => by rw [hAE i t]; have h6 := e6 i t; rwa [hr, hθ] at h6⟩, fun u hu F => ?_⟩
  obtain ⟨hτ, hτs, hall⟩ := h u hu F
  refine ⟨rhData_of hd (X := fun χ => χ.q = 1) rfl hτ hτs fun χ hχ => ?_, (hall ()).2.2.2.2.2.2⟩
  obtain rfl := eq_one_of_q hχ
  obtain ⟨hI, hD, hz, hc, hF, hB, -⟩ := hall ()
  refine ⟨hI, hD, _, hc, hF, hB, fun s h0 => ?_⟩
  simp only [one_mul] at h0 ⊢
  exact hz s h0

open Classical in
theorem artin_setup (hM : HeckeCompletion) {d : ℕ} (hd : 11 ≤ d) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) :
    ∃ (M : PrimChar → ℂ → ℂ) (v : PrimChar → ℂ), (∀ χ : PrimChar,
      Differentiable ℂ (M χ) ∧ QuadraticGrowth (M χ) ∧
      (∀ s : ℂ, 1 < s.re → M χ s = Jf χ.q s * LSeries (twist artinL χ) s) ∧
      ‖v χ‖ = 1 ∧ v (pbar χ) = conj (v χ) ∧
      (∀ s, M χ s = v χ * conj (M χ (1 - conj s))) ∧
      ∀ s, M χ s = 0 → s.re = 1 / 2) ∧
    (∀ χ : PrimChar, M χ 2 ≠ 0 ∧
      (∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
        zerosIn (M χ) t₀ U ≤ 2 / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀)) ∧
      (∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn (M χ) (-t) (2 * t) ≤ C * t * Real.log (2 + t)) ∧
      Summable fun ρ : {ρ : ℂ // M χ ρ = 0} =>
        (analyticOrderNatAt (M χ) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2) ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 1 ≤ L ∧ ∃ (A : Data PrimChar) (hS : A.Small),
      A.P.r = r ∧ A.P.θ = 7 / 30 ∧ A.κ = 1 / 4 ∧ (∀ χ n, A.X.val χ n = χ.χ n) ∧ (∀ χ, A.X.q χ = χ.q) ∧
      (∀ χ s, A.Γ.G χ s = artG d L χ s) ∧
      (∀ χ t, A.Γ.ℓ χ t = Real.log (A.X.q χ * (L + |t|))) ∧
      (∃ CE : ℝ, ∀ χ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-(((d : ℝ) - 2 - 2 * r) * (7 / 30)))) ∧
      ∀ (u : Nat.Primes → ℝ) (hu : ∀ p, |u p| ≤ A.κ / (p : ℝ)) (F : (A.withU u hu).Fix),
        ArtinGood d L hd (famτ _ F) ∧
        ∀ χ, MovAt d L χ ((artinTypes d hd).Fc (famτ _ F)) (M χ)
          ((F.toSol (A.small_withU hS hu)).Lam χ) := by
  classical
  obtain ⟨M, v, hMv⟩ := hM
  refine ⟨M, v, hMv, fun χ => ⟨hecke_ne_two (hMv χ).1 (hMv χ).2.1 (hMv χ).2.2.1 (hMv χ).2.2.2.1
    (hMv χ).2.2.2.2.2.1, hecke_counts (hMv χ).1 (hMv χ).2.1 (hMv χ).2.2.1 (hMv χ).2.2.2.1
    (hMv χ).2.2.2.2.2.1⟩, ?_⟩
  set T := artinTypes d hd with hT
  set P := artP T.CLval r hr0 with hP
  have hθ : P.θ = 7 / 30 := rfl
  have hr : P.r = r := rfl
  have hd' : (11 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CH, hCH, ⟨K⟩⟩ := kernel_dir (σ₀ := 3 / 4 - P.θ) (by rw [hθ]; norm_num)
  have hη := (prop_rh.{0} P CH (1 / 4) hCH (by norm_num) (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num)
    le_rfl).1
  have hev := artinGamma P (by rw [hr]; linarith) (d := d)
    (by rw [hθ, hr]; linarith) hη (lstar P (1 / 4))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hΓ, hL1⟩ := hL₀ L hL
  refine ⟨hL1, ?_⟩
  set ω : PrimChar → ℂ := fun χ => twistRoot d L χ * conj (v χ) with hωdef
  have hvn : ∀ χ, ‖v χ‖ = 1 := fun χ => (hMv χ).2.2.2.1
  have hω : ∀ χ, ‖ω χ‖ = 1 := fun χ => by
    simp only [hωdef, norm_mul, Complex.norm_conj, hvn, Automorphic.twistRoot_norm, mul_one]
  have hωb : ∀ χ, ω (charsP.bar χ) = conj (ω χ) := fun χ => by
    show twistRoot d L (pbar χ) * conj (v (pbar χ)) = conj (twistRoot d L χ * conj (v χ))
    rw [Automorphic.twistRoot_conj d L (χ := χ) (χ' := pbar χ) ⟨rfl, val_inv χ⟩,
      (hMv χ).2.2.2.2.1, map_mul]
  have hvω : ∀ χ, ω χ * v χ = twistRoot d L χ := fun χ => by
    simp only [hωdef]
    rw [mul_assoc, Complex.conj_mul', hvn]
    simp
  obtain ⟨Γ, e1, e2, e3, e4, e5, e6⟩ := hΓ ω hω hωb
  obtain ⟨A, hS, hAP, hAκ, hAv, hAq, hAG, hAℓ, hAE, h⟩ := family_setup hL1 T P le_rfl
    (by show (1 / 4 : ℝ) ≤ 1 / 2; norm_num) (le_max_right _ _) hCH charsP id (fun _ _ => rfl)
    K Γ (artG d L) (fun χ => Jf χ.q) M v ω e1 e2 e3 e4 e5
    (HG_artG d L) (fun χ s hs => artG_mul d L χ (by linarith)) (fun χ => (hMv χ).1)
    (fun χ => (hMv χ).2.1) (fun χ s hs => (hMv χ).2.2.1 s hs) (fun χ => (hMv χ).2.2.2.2.2.1) hvω
  refine ⟨A, hS, by rw [hAP]; exact hr, by rw [hAP]; exact hθ, hAκ, hAv, hAq, hAG, hAℓ,
    ⟨_, fun i t => by rw [hAE i t]; have h6 := e6 i t; rwa [hr, hθ] at h6⟩, fun u hu F => ?_⟩
  obtain ⟨hτ, hτs, hall⟩ := h u hu F
  refine ⟨⟨hτ, hτs, fun χ => ?_⟩, fun χ => (hall χ).2.2.2.2.2.2⟩
  obtain ⟨hI, -, hz, hc, hF, hB, -⟩ := hall χ
  refine ⟨hI, _, hc, hF, hB, fun s h0 => ?_⟩
  rcases mul_eq_zero.mp h0 with h | h
  · exact (hMv χ).2.2.2.2.2.2 s h
  · exact (hz s h).1

end Selberg.Artin
