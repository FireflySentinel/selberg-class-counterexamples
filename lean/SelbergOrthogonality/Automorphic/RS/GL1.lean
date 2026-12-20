module

public import SelbergOrthogonality.Automorphic.RS.Orth
public import SelbergOrthogonality.Automorphic.RS.TwistNorm
public import SelbergOrthogonality.Automorphic.Reduce.HCFinOne
public import SelbergOrthogonality.Automorphic.Reduce.KN
public import SelbergOrthogonality.Automorphic.Reduce.Idele
public import SelbergOrthogonality.Automorphic.Cusp.SatakeNorm

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce

variable {n : ℕ}

theorem finAdeleUnit_inv_apply (c : FiniteAdelesˣ) (w : Place) :
    ((c⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w = ((c : FiniteAdeles) w)⁻¹ := by
  have h1 : ((c : FiniteAdeles) w) * (((c⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w) = 1 := by
    rw [← finiteAdeles_mul_apply, Units.mul_inv]
    rfl
  exact eq_inv_of_mul_eq_one_right h1

theorem finAdeleUnit_mul_apply (c d : FiniteAdelesˣ) (w : Place) :
    ((c * d : FiniteAdelesˣ) : FiniteAdeles) w = (c : FiniteAdeles) w * (d : FiniteAdeles) w := by
  rw [Units.val_mul, finiteAdeles_mul_apply]

theorem local_cong {w : Place} {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (hb : b ∉ w.asIdeal)
    (hab : (N : ℤ) ∣ a - b) :
    (algebraMap ℚ (Loc w) ((a : ℚ) / b) - 1) * ((N : Loc w))⁻¹ ∈ w.adicCompletionIntegers ℚ := by
  obtain ⟨m, hm⟩ := hab
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := fun h => hb (h ▸ zero_mem _)
    exact_mod_cast this
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have ha : (a : ℚ) = b + N * m := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hm
    push_cast at this
    linarith
  have e : (algebraMap ℚ (Loc w) ((a : ℚ) / b) - 1) * ((N : Loc w))⁻¹ =
      algebraMap ℚ (Loc w) ((m : ℚ) / b) := by
    have hN' : (N : Loc w) = algebraMap ℚ (Loc w) (N : ℚ) := by simp
    rw [hN', ← map_one (algebraMap ℚ (Loc w)), ← map_sub, ← map_inv₀, ← map_mul, ha]
    congr 1
    field_simp
    ring
  rw [e, mem_adicCompletionIntegers, valued_algebraMap, map_div₀]
  have hbv : w.valuation ℚ (b : ℚ) = 1 := by
    rw [show ((b : ℚ)) = algebraMap ℤ ℚ b by simp, valuation_of_algebraMap,
      intValuation_eq_one_iff.mpr hb]
  rw [hbv, div_one]
  exact valuation_int_le_one w m

theorem congN_scGL {N : ℕ} (hN : N ≠ 0) (d : FiniteAdelesˣ)
    (hd : ∀ w, Valued.v ((d : FiniteAdeles) w) = 1)
    (hdc : ∀ w : Place, (N : ℤ) ∈ w.asIdeal → ∃ a b : ℤ, b ∉ w.asIdeal ∧ (N : ℤ) ∣ a - b ∧
      (d : FiniteAdeles) w = algebraMap ℚ (Loc w) ((a : ℚ) / b)) :
    CongN N ((scGL d : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) := by
  refine congN_of_local fun w i j => ?_
  have hX : ((scGL d : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j w =
      if i = j then (d : FiniteAdeles) w else 0 := by
    rw [scGL_val, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> rfl
  rw [hX]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hw : (N : ℤ) ∈ w.asIdeal
    · obtain ⟨a, b, hb, hab, he⟩ := hdc w hw
      rw [he, Matrix.one_apply_eq]
      exact local_cong hN hb hab
    · exact local_term_mem ((mem_adicCompletionIntegers ℤ ℚ w).mpr (hd w).le) hw
  · rw [ite_eq_right hij, Matrix.one_apply_ne hij, sub_zero, zero_mul]
    exact zero_mem _

theorem unitPart_apply_ne {p : ℕ} (hp : p.Prime) {w : Place} (hw : w ≠ primePlace p hp) :
    (unitPart p hp : FiniteAdeles) w = algebraMap ℚ (Loc w) ((p : ℚ))⁻¹ := by
  have e1 : (((finUnit (ratUnit p hp.ne_zero))⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w =
      algebraMap ℚ (Loc w) ((p : ℚ))⁻¹ := rfl
  show (((finUnit (ratUnit p hp.ne_zero))⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w *
    ((localUnit (primePlace p hp) (pLoc _ p hp.ne_zero) : FiniteAdelesˣ) : FiniteAdeles) w = _
  rw [e1, localUnit_ne hw, mul_one]

theorem natCast_notMem_of_lt {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : N < p) {w : Place}
    (hw : (N : ℤ) ∈ w.asIdeal) : (p : ℤ) ∉ w.asIdeal := by
  intro h
  have e := (natCast_mem_asIdeal_iff hp w).mp h
  subst e
  have h1 : (p : ℤ) ∣ N := Ideal.mem_span_singleton.mp hw
  have h2 : p ∣ N := by exact_mod_cast h1
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h2) (not_le.mpr hpN)

theorem scGL_unitPart_mem_KN {N p q r : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpN : N < p) (hqN : N < q) (hrN : N < r) (hpqr : (r : ZMod N) = p * q) :
    (scGL (unitPart p hp * unitPart q hq * (unitPart r hr)⁻¹) : GL (Fin n) FiniteAdeles) ∈
      KN n N := by
  set c := unitPart p hp * unitPart q hq * (unitPart r hr)⁻¹ with hcdef
  have hval : ∀ d : FiniteAdelesˣ, (∀ w, Valued.v ((d : FiniteAdeles) w) = 1) →
      ∀ w, Valued.v (((d⁻¹ : FiniteAdelesˣ) : FiniteAdeles) w) = 1 := fun d hd w => by
    rw [finAdeleUnit_inv_apply, map_inv₀, hd w, inv_one]
  have hc : ∀ w, Valued.v ((c : FiniteAdeles) w) = 1 := fun w => by
    rw [hcdef, finAdeleUnit_mul_apply, finAdeleUnit_mul_apply, map_mul, map_mul, unitPart_apply,
      unitPart_apply, hval _ (unitPart_apply r hr) w, one_mul, one_mul]
  have hci := hval c hc
  have hne : ∀ {x : ℕ} (hx : x.Prime), N < x → ∀ w : Place, (N : ℤ) ∈ w.asIdeal →
      w ≠ primePlace x hx := fun hx hxN w hw h =>
    natCast_notMem_of_lt hx hN hxN hw ((natCast_mem_asIdeal_iff hx w).mpr h)
  have hcw : ∀ w : Place, (N : ℤ) ∈ w.asIdeal →
      (c : FiniteAdeles) w = algebraMap ℚ (Loc w) (((r : ℤ) : ℚ) / (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)) :=
    fun w hw => by
      rw [hcdef, finAdeleUnit_mul_apply, finAdeleUnit_mul_apply, finAdeleUnit_inv_apply,
        unitPart_apply_ne hp (hne hp hpN w hw), unitPart_apply_ne hq (hne hq hqN w hw),
        unitPart_apply_ne hr (hne hr hrN w hw), ← map_inv₀, ← map_mul, ← map_mul]
      congr 1
      push_cast
      rw [inv_inv, div_eq_mul_inv, mul_inv]
      ring
  have hdvd : (N : ℤ) ∣ (r : ℤ) - (p : ℤ) * (q : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((p : ℤ) * (q : ℤ)) (r : ℤ) N).mp (by
      push_cast
      exact hpqr.symm)
  have hb : ∀ w : Place, (N : ℤ) ∈ w.asIdeal → (p : ℤ) * (q : ℤ) ∉ w.asIdeal := fun w hw h =>
    (w.isPrime.mem_or_mem h).elim (natCast_notMem_of_lt hp hN hpN hw)
      (natCast_notMem_of_lt hq hN hqN hw)
  refine mem_KN.mpr ⟨scGL_mem_Kf c hc,
    congN_scGL hN c hc fun w hw => ⟨r, (p : ℤ) * (q : ℤ), hb w hw, hdvd, hcw w hw⟩, ?_⟩
  rw [show ((scGL c : GL (Fin n) FiniteAdeles))⁻¹ = scGL c⁻¹ by simp only [scGL, map_inv]]
  refine congN_scGL hN c⁻¹ hci fun w hw =>
    ⟨(p : ℤ) * (q : ℤ), r, natCast_notMem_of_lt hr hN hrN hw, ?_, ?_⟩
  · have := dvd_neg.mpr hdvd
    rwa [neg_sub] at this
  · rw [finAdeleUnit_inv_apply, hcw w hw, ← map_inv₀, inv_div]

theorem rsc_eq_scGL_inv {p : ℕ} (hp : p ≠ 0) :
    ((scGL (realUnit (ratUnit p hp)) : GL (Fin n) ℝ))⁻¹ = rsc (-Real.log p) := by
  have e : ((scGL (realUnit (ratUnit p hp)) : GL (Fin n) ℝ))⁻¹ =
      scGL (realUnit (ratUnit p hp))⁻¹ := by
    simp only [scGL, map_inv]
  rw [e]
  apply Units.ext
  rw [scGL_val, rsc_val, Real.exp_neg, Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hp)]
  congr 1
  simp [realUnit, ratUnit]

theorem univ_map_fin_one (b : Fin 1 → ℂ) : (univ : Finset (Fin 1)).val.map b = {b 0} := by
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  rfl

theorem unitPart_eigen {φ : Fn 1} (hA : IsAutomorphicForm φ) {μ : ℂ} (hμ : RealCentral φ μ)
    {p : ℕ} (hp : p.Prime) {b : Fin 1 → ℂ} (hE : ExactAt φ p b) :
    rightFinite (scGL (unitPart p hp)) φ = (Complex.exp (μ * Real.log p) * b 0) • φ := by
  have hT := (hE (primePlace p hp) rfl).2 1 le_rfl le_rfl {heckePt (primePlace p hp) p hp.ne_zero}
    (isCosetReps_heckePt (n := 1) (primePlace p hp) p hp.ne_zero)
  have hsc : satakeCoef 1 p 1 b = b 0 := by
    rw [satakeCoef, esymm_card_eq_prod, univ_map_fin_one, Multiset.prod_singleton]
    simp
  rw [heckeL_apply, Finset.sum_singleton, hsc, heckePt_eq, scGL_comm, ← rightFinite_rightFinite,
    ← hA.rightReal_scGL, rsc_eq_scGL_inv, hμ (-Real.log p), rightFinite_smul] at hT
  have e : Complex.exp (μ * Real.log p) * Complex.exp (μ * ((-Real.log p : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show μ * (Real.log p : ℂ) + μ * ((-Real.log p : ℝ) : ℂ) = 0 by
      push_cast; ring, Complex.exp_zero]
  rw [mul_smul, ← hT, smul_smul, e, one_smul]

theorem cuspSet_one_dirichlet {σ : ℕ → Multiset ℂ} (hσ : σ ∈ CuspSet 1) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ (χ : DirichletCharacter ℂ N) (t : ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      σ p = {χ (p : ZMod N) * (p : ℂ) ^ (-((t : ℂ) * Complex.I))} := by
  classical
  obtain ⟨V, W, hVW, hc, hβ, hnorm⟩ := cuspSet_exact hσ
  let β : ℕ → Fin 1 → ℂ := fun p =>
    if h : ∃ b : Fin 1 → ℂ, SatakeAt V W p b ∧ σ p = univ.val.map b then h.choose else 0
  have hβ' : ∀ᶠ p in atTop, p.Prime → SatakeAt V W p (β p) ∧ σ p = univ.val.map (β p) := by
    filter_upwards [hβ] with p hp hpr
    have h := hp hpr
    simp only [β, h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨φ₀, h0V, h00, hex0⟩ := exists_exact_eigen_of hcFinite_one le_rfl hVW hc
    (hβ'.mono fun p hp hpr => (hp hpr).1)
  obtain ⟨φ, hφV, hφ0, hex, μ, hμ⟩ := exists_realCentral hVW le_rfl h0V h00 hex0
  have hA := hVW.1 φ hφV
  obtain ⟨U, hUo, hU⟩ := hA.locallyConstant
  obtain ⟨N, hN0, hNU⟩ := exists_KN_le (n := 1) U hUo
  have : NeZero N := ⟨hN0⟩
  have hKN : ∀ k ∈ KN 1 N, rightFinite k φ = φ := fun k hk => hU k (hNU hk)
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp ((hex.and hβ').and hnorm)
  set M := max N P₀ with hM
  have hNM : ∀ {x : ℕ}, M < x → N < x := fun h => lt_of_le_of_lt (le_max_left _ _) h
  have hPM : ∀ {x : ℕ}, M < x → P₀ ≤ x := fun h => (lt_of_le_of_lt (le_max_right _ _) h).le
  set lam : ℕ → ℂ := fun p => Complex.exp (μ * Real.log p) * β p 0 with hlamdef
  have hlam : ∀ p (hp : p.Prime), M < p → rightFinite (scGL (unitPart p hp)) φ = lam p • φ :=
    fun p hp hpM => unitPart_eigen hA hμ hp ((hP₀ p (hPM hpM)).1.1 hp)
  obtain ⟨g₀, hg₀⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ0 (funext h)
  have hcancel : ∀ a b : ℂ, a • φ = b • φ → a = b := fun a b h => by
    have := congrFun h g₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hg₀ this
  have hlam0 : ∀ p (hp : p.Prime), M < p → lam p ≠ 0 := fun p hp hpM h0 => by
    have h1 := hlam p hp hpM
    rw [h0, zero_smul] at h1
    apply hφ0
    have := congrArg (rightFinite (scGL (unitPart p hp) : GL (Fin 1) FiniteAdeles)⁻¹) h1
    rwa [rightFinite_rightFinite, inv_mul_cancel, rightFinite_one, rightFinite_zero] at this
  have hmul : ∀ p q r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime), M < p → M < q → M < r →
      (r : ZMod N) = p * q → lam p * lam q = lam r := by
    intro p q r hp hq hr hpM hqM hrM hpqr
    have hk := scGL_unitPart_mem_KN (n := 1) hN0 hp hq hr (hNM hpM) (hNM hqM) (hNM hrM) hpqr
    have e : (scGL (unitPart p hp) : GL (Fin 1) FiniteAdeles) * scGL (unitPart q hq) =
        scGL (unitPart r hr) * scGL (unitPart p hp * unitPart q hq * (unitPart r hr)⁻¹) := by
      rw [← scGL_mul, ← scGL_mul, mul_comm (unitPart r hr), inv_mul_cancel_right]
    apply hcancel
    rw [mul_comm, mul_smul, ← hlam p hp hpM, ← rightFinite_smul, ← hlam q hq hqM,
      rightFinite_rightFinite, e, ← rightFinite_rightFinite, hKN _ hk, hlam r hr hrM]
  have hex' : ∀ a : (ZMod N)ˣ, ∃ p > M, p.Prime ∧ (p : ZMod N) = a := fun a =>
    Nat.forall_exists_prime_gt_and_eq_mod a.isUnit M
  choose P hPgt hPp hPa using hex'
  have hone : lam (P 1) = 1 := by
    have h := hmul (P 1) (P 1) (P 1) (hPp 1) (hPp 1) (hPp 1) (hPgt 1) (hPgt 1) (hPgt 1)
      (by rw [hPa]; simp)
    exact mul_left_cancel₀ (hlam0 _ (hPp 1) (hPgt 1)) (h.trans (mul_one _).symm)
  let f : (ZMod N)ˣ →* ℂˣ :=
    { toFun := fun a => Units.mk0 (lam (P a)) (hlam0 _ (hPp a) (hPgt a))
      map_one' := Units.ext (by rw [Units.val_mk0, Units.val_one]; exact hone)
      map_mul' := fun a b => Units.ext (by
        rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
        exact (hmul _ _ _ (hPp a) (hPp b) (hPp (a * b)) (hPgt a) (hPgt b) (hPgt (a * b))
          (by rw [hPa, hPa, hPa, Units.val_mul])).symm) }
  set χ : DirichletCharacter ℂ N := MulChar.ofUnitHom f with hχdef
  have hunit : ∀ p, p.Prime → M < p → ∃ a : (ZMod N)ˣ, (a : ZMod N) = p := fun p hp hpM =>
    ⟨ZMod.unitOfCoprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd) (not_le.mpr (hNM hpM))),
      ZMod.coe_unitOfCoprime _ _⟩
  have hχp : ∀ p, p.Prime → M < p → χ p = lam p := by
    intro p hp hpM
    obtain ⟨a, ha⟩ := hunit p hp hpM
    have h := hmul p (P 1) (P a) hp (hPp 1) (hPp a) hpM (hPgt 1) (hPgt a)
      (by rw [hPa, hPa, ha, Units.val_one, mul_one])
    rw [hone, mul_one] at h
    rw [← ha, hχdef, MulChar.ofUnitHom_coe]
    exact h.symm
  have hχn : ∀ p, p.Prime → M < p → ‖χ p‖ = 1 := by
    intro p hp hpM
    obtain ⟨a, ha⟩ := hunit p hp hpM
    rw [← ha]
    exact χ.unit_norm_eq_one a
  have hb : ∀ p, β p 0 = Complex.exp (-(μ * Real.log p)) * lam p := fun p => by
    rw [hlamdef, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hσp : ∀ p, p.Prime → M < p → σ p = {β p 0} := fun p hp hpM => by
    rw [((hP₀ p (hPM hpM)).1.2 hp).2, univ_map_fin_one]
  have hμre : μ.re = 0 := by
    obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
    have hpM' : M < p := hpM
    have h1 := (hP₀ p (hPM hpM')).2 hp
    rw [hσp p hp hpM', Multiset.prod_singleton, hb, norm_mul, ← hχp p hp hpM', hχn p hp hpM',
      mul_one, Complex.norm_exp] at h1
    have h2 := (Real.exp_eq_one_iff _).mp h1
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_eq_zero] at h2
    have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact (mul_eq_zero.mp h2).resolve_right hlog.ne'
  refine ⟨N, hN0, χ, μ.im, ?_⟩
  filter_upwards [eventually_gt_atTop M] with p hpM hp
  rw [hσp p hp hpM, hb, hχp p hp hpM, mul_comm]
  congr 2
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg p)]
  congr 1
  have hμ' : μ = (μ.im : ℂ) * Complex.I := Complex.ext (by simp [hμre]) (by simp)
  conv_lhs => rw [hμ']
  ring

end Selberg.Automorphic.RS
