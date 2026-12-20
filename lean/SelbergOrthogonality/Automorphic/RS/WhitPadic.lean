module

public import SelbergOrthogonality.Automorphic.RS.WhitGlobal
public import SelbergOrthogonality.Automorphic.RS.Coset
public import SelbergOrthogonality.Automorphic.Local.Char
public import SelbergOrthogonality.Automorphic.Reduce.Strong

@[expose] public section

noncomputable section

open Finset Matrix Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Rat.HeightOneSpectrum Selberg.Automorphic.Cusp Selberg.Automorphic.Local Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem pr_mem_iff {v w : Place} : ((pr v : ℕ) : ℤ) ∈ w.asIdeal ↔ w = v := by
  constructor
  · intro h
    have h1 : natGenerator w ∣ pr v := by
      rw [natGenerator_dvd_iff, Ideal.mem_map_of_equiv]
      simpa using h
    have h2 : natGenerator w = pr v :=
      (Nat.prime_dvd_prime_iff_eq (prime_natGenerator w) (primesEquiv v).2).mp h1
    have h3 : primesEquiv w = primesEquiv v := Subtype.ext h2
    exact (primesEquiv (R := ℤ)).injective h3
  · rintro rfl
    have h1 : natGenerator w ∣ pr w := dvd_rfl
    rw [natGenerator_dvd_iff, Ideal.mem_map_of_equiv] at h1
    simpa using h1

theorem valuation_pr_ne {v w : Place} (h : w ≠ v) : w.valuation ℚ ((pr v : ℕ) : ℚ) = 1 := by
  have e : ((pr v : ℕ) : ℚ) = algebraMap ℤ ℚ ((pr v : ℕ) : ℤ) := by simp
  rw [e, valuation_of_algebraMap, intValuation_eq_one_iff_mem_primeCompl]
  exact fun hm => h (pr_mem_iff.mp hm)

theorem valuation_frac_le {v w : Place} (h : w ≠ v) (a : ℤ) (k : ℕ) :
    w.valuation ℚ ((a : ℚ) / ((pr v : ℕ) : ℚ) ^ k) ≤ 1 := by
  rw [map_div₀, map_pow, valuation_pr_ne h, one_pow, div_one]
  have e : (a : ℚ) = algebraMap ℤ ℚ a := by simp
  rw [e]
  exact w.valuation_le_one a

theorem eL_algebraMap (v : Place) (q : ℚ) :
    eL v (algebraMap ℚ (v.adicCompletion ℚ) q) = (q : ℚ_[pr v]) := by
  rw [eq_ratCast (algebraMap ℚ (v.adicCompletion ℚ)) q, map_ratCast]

theorem integral_iff_norm (v : Place) (q : ℚ) :
    v.valuation ℚ q ≤ 1 ↔ ‖(q : ℚ_[pr v])‖ ≤ 1 := by
  rw [← valued_algebraMap, ← mem_adicCompletionIntegers, mem_integers_iff, eL_algebraMap]

theorem stdChar_of_approx (v : Place) (c : Loc v) (q : ℚ)
    (h : singleAt v c - algebraMap ℚ FiniteAdeles q ∈ intAdeles) :
    stdChar (pr v) (eL v c) = Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) := by
  obtain ⟨r, hr⟩ := exists_frac (eL v c)
  set t : ℚ := q - (r.1 : ℚ) / ((pr v : ℕ) : ℚ) ^ r.2 with ht
  have hall : ∀ w : Place, w.valuation ℚ t ≤ 1 := by
    intro w
    by_cases hw : w = v
    · subst hw
      rw [integral_iff_norm]
      have hv := (mem_intAdeles.mp h) w
      rw [finiteAdeles_sub_apply, finiteAdeles_algebraMap_apply, singleAt_self] at hv
      have hv' : ‖eL w (c - algebraMap ℚ (Loc w) q)‖ ≤ 1 :=
        (mem_integers_iff w _).mp hv
      rw [map_sub, eL_algebraMap] at hv'
      have e2 : ((t : ℚ) : ℚ_[pr w]) = -(eL w c - (q : ℚ_[pr w])) +
          (eL w c - (r.1 : ℚ_[pr w]) / ((pr w : ℕ) : ℚ_[pr w]) ^ r.2) := by
        rw [ht]
        push_cast
        ring
      rw [e2]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ hr)
      rwa [norm_neg]
    · have hv := (mem_intAdeles.mp h) w
      rw [finiteAdeles_sub_apply, finiteAdeles_algebraMap_apply, singleAt_of_ne hw, zero_sub,
        Valuation.map_neg, valued_algebraMap] at hv
      rw [ht]
      exact (Valuation.map_sub _ _ _).trans (max_le hv (valuation_frac_le hw r.1 r.2))
  obtain ⟨m, hm⟩ := mem_integers_of_valuation_le_one ℚ t hall
  have hm' : (m : ℚ) = t := by simpa using hm
  rw [stdChar_apply hr, fracExp, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  have hq : (q : ℝ) = (r.1 : ℝ) / ((pr v : ℕ) : ℝ) ^ r.2 + m := by
    have : (q : ℚ) = (r.1 : ℚ) / ((pr v : ℕ) : ℚ) ^ r.2 + m := by rw [hm', ht]; ring
    exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) this
  have hq' : (q : ℂ) = (((r.1 : ℝ) / ((pr v : ℕ) : ℝ) ^ r.2 : ℝ) : ℂ) + m := by
    rw [← Complex.ofReal_ratCast, hq]
    push_cast
    ring
  rw [hq']
  push_cast
  ring

theorem addChar_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    {ι : Type*} (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

def linP {R : Type*} [AddCommMonoid R] (j : ℕ) (z : Fin n → R) : R :=
  ∑ r : Fin n, if (r : ℕ) + 1 = j ∧ j < n then z r else 0

theorem stdChar_linP (v : Place) (j : ℕ) (c : Fin n → Loc v) (q : Fin n → ℚ)
    (h : ∀ r, singleAt v (c r) - algebraMap ℚ FiniteAdeles (q r) ∈ intAdeles) :
    stdChar (pr v) (linP j fun r => eL v (c r)) = chi j (fun r => (q r : ℝ)) := by
  rw [linP, addChar_sum, chi, lin, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  refine prod_congr rfl fun r _ => ?_
  split_ifs
  · rw [stdChar_of_approx v (c r) (q r) (h r)]
    push_cast
    rfl
  · simp

theorem liftGL_colGL (v : Place) (j : ℕ) (c : Fin n → ℚ_[pr v]) :
    liftGL v (ofP v (colGL j c)) = colGL j (fun r => singleAt v ((eL v).symm (c r))) := by
  apply Units.ext
  apply matrix_ext_loc
  intro w
  have hloc : ∀ z : Fin n → FiniteAdeles, loc w ((colGL j z : GL (Fin n) FiniteAdeles) :
      Matrix (Fin n) (Fin n) FiniteAdeles) = ((colGL j fun r => z r w : GL (Fin n) (Loc w)) :
      Matrix (Fin n) (Fin n) (Loc w)) := by
    intro z
    have := congrArg (fun g : GL (Fin n) (Loc w) => (g : Matrix (Fin n) (Fin n) (Loc w)))
      (colGL_map (evalAt w) j z)
    simpa [loc] using this
  rw [hloc]
  by_cases hw : w = v
  · subst hw
    rw [loc_liftGL_self]
    have := congrArg (fun g : GL (Fin n) (Loc w) => (g : Matrix (Fin n) (Fin n) (Loc w)))
      (colGL_map (eL w).symm.toRingHom j c)
    simp only [ofP]
    rw [this]
    simp [singleAt_self]
  · have h1 := loc_liftMat_of_ne hw (((ofP v (colGL j c)) : GL (Fin n) (Loc v)) :
      Matrix (Fin n) (Fin n) (Loc v))
    change loc w (liftMat v _) = _
    rw [h1]
    have e : (fun r : Fin n => (singleAt v ((eL v).symm (c r))) w) = 0 :=
      funext fun r => singleAt_of_ne hw _
    simp only [e, colGL_zero]
    rfl

theorem exists_rat_col (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) (h : GL (Fin n) FiniteAdeles) (j : ℕ)
    (z : Fin n → FiniteAdeles) {V : Set FiniteAdeles} (hV : V ∈ 𝓝 0) :
    ∃ q : Fin n → ℚ, (∀ r, z r - algebraMap ℚ FiniteAdeles (q r) ∈ V) ∧
      h⁻¹ * colGL j (z - fun r => algebraMap ℚ FiniteAdeles (q r)) * h ∈ U := by
  classical
  set f : (Fin n → FiniteAdeles) → GL (Fin n) FiniteAdeles := fun y => h⁻¹ * colGL j y * h
  have hfc : Continuous f := (continuous_const.mul (continuous_colGL j)).mul continuous_const
  have hadd : ∀ y y', f (y + y') = f y * f y' := by
    intro y y'
    simp only [f, ← colGL_mul]
    group
  have h0 : f 0 = 1 := by simp [f, colGL_zero]
  have hP : ∀ r : Fin n, ((fun c : FiniteAdeles => f (Pi.single r c)) ⁻¹' (U : Set _)) ∩ V ∈
      𝓝 (0 : FiniteAdeles) := by
    intro r
    refine inter_mem ?_ hV
    refine (hU.preimage (hfc.comp (continuous_single r))).mem_nhds ?_
    simp [Pi.single_zero, h0, U.one_mem]
  choose q hq using fun r => exists_rat_sub_mem (z r) (hP r)
  refine ⟨q, fun r => (hq r).2, ?_⟩
  have hsum : (z - fun r => algebraMap ℚ FiniteAdeles (q r)) =
      ∑ r, Pi.single r (z r - algebraMap ℚ FiniteAdeles (q r)) := by
    rw [Finset.univ_sum_single]
    rfl
  have hall : ∀ (s : Finset (Fin n)), f (∑ r ∈ s, Pi.single r (z r - algebraMap ℚ FiniteAdeles (q r)))
      ∈ U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0, U.one_mem]
    | insert e s he ih =>
      rw [Finset.sum_insert he, hadd]
      exact U.mul_mem (hq e).1 ih
  show f _ ∈ U
  rw [hsum]
  exact hall _

theorem whit_padic_col {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) (j : ℕ)
    (c : Fin n → ℚ_[pr v]) (g : AdelicGL n) :
    whit φ (g.1, liftGL v (ofP v (colGL j c)) * g.2) = stdChar (pr v) (linP j c) * whit φ g := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  set z : Fin n → FiniteAdeles := fun r => singleAt v ((eL v).symm (c r))
  obtain ⟨q, hq, hqU⟩ := exists_rat_col U hU g.2 j z (isOpen_intAdeles.mem_nhds (zero_mem _))
  rw [liftGL_colGL, whit_fin hφ hinv j z q g hqU]
  congr 1
  have := stdChar_linP v j (fun r => (eL v).symm (c r)) q hq
  simp only [RingEquiv.apply_symm_apply] at this
  rw [this]

section decomp

variable {R : Type*} [CommRing R]

def colOf (u : Matrix (Fin n) (Fin n) R) (k : ℕ) : Fin n → R :=
  fun r => if hk : k < n then (if (r : ℕ) < k then u r ⟨k, hk⟩ else 0) else 0

def colProd (u : Matrix (Fin n) (Fin n) R) : ℕ → GL (Fin n) R
  | 0 => 1
  | k + 1 => colGL k (colOf u k) * colProd u k

theorem colProd_val (u : Matrix (Fin n) (Fin n) R) : ∀ k,
    (colProd u k : Matrix (Fin n) (Fin n) R) = 1 + ∑ j ∈ range k, colN j (colOf u j)
  | 0 => by simp [colProd]
  | k + 1 => by
    rw [colProd, Units.val_mul, coe_colGL, colProd_val u k, colM, sum_range_succ]
    have h0 : colN k (colOf u k) * ∑ j ∈ range k, colN j (colOf u j) = 0 := by
      rw [Finset.mul_sum]
      exact sum_eq_zero fun j hj => colN_mul_colN_gt (mem_range.mp hj) _ _
    rw [add_mul, one_mul, mul_add, mul_one, h0, add_zero]
    abel

theorem colProd_unip {p : ℕ} [Fact p.Prime] {u : Matrix (Fin n) (Fin n) ℚ_[p]} (hu : Unip u) :
    (colProd u n : Matrix (Fin n) (Fin n) ℚ_[p]) = u := by
  ext r c
  rw [colProd_val, Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_single (c : ℕ)]
  · simp only [colN, of_apply, colOf, c.2, dite_true, true_and]
    rcases lt_trichotomy r c with h | h | h
    · have h' : (r : ℕ) < c := h
      simp [h', Matrix.one_apply_ne (ne_of_lt h)]
    · subst h
      simp [hu.1 r]
    · have h' : ¬ (r : ℕ) < c := by
        have : (c : ℕ) < r := h
        omega
      simp [h', Matrix.one_apply_ne (ne_of_gt h), hu.2 r c h]
  · intro j _ hj
    simp only [colN, of_apply]
    exact ite_eq_right_iff.mpr fun h => absurd h.1.symm hj
  · intro h
    exact absurd (mem_range.mpr c.2) h

end decomp

theorem sum_linP_colOf {p : ℕ} [Fact p.Prime] (u : Matrix (Fin n) (Fin n) ℚ_[p]) :
    ∑ k ∈ range n, linP k (colOf u k) = superSum u := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => linP k (colOf u k)), superSum]
  simp only [linP]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  simp only [colOf, j.2, dite_true, and_true]
  by_cases h : (r : ℕ) + 1 = j
  · have h' : (r : ℕ) < j := by omega
    simp [h, h']
  · have h' : ¬ (j : ℕ) = r + 1 := fun e => h e.symm
    simp [h, h']

theorem whit_colProd {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place)
    (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) : ∀ k (g : AdelicGL n),
    whit φ (g.1, liftGL v (ofP v (colProd u k)) * g.2) =
      stdChar (pr v) (∑ j ∈ range k, linP j (colOf u j)) * whit φ g
  | 0, g => by simp [colProd]
  | k + 1, g => by
    rw [colProd, map_mul, map_mul, mul_assoc]
    have h1 := whit_padic_col hφ v k (colOf u k) (g.1, liftGL v (ofP v (colProd u k)) * g.2)
    rw [h1, whit_colProd hφ v u k g, sum_range_succ, AddChar.map_add_eq_mul]
    ring

theorem whit_unip {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) (g : AdelicGL n)
    (u : GL (Fin n) ℚ_[pr v]) (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v])) :
    whit φ (g.1, liftGL v (ofP v u) * g.2) =
      psiN (stdChar (pr v)) (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) * whit φ g := by
  have e : colProd (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) n = u := Units.ext (colProd_unip hu)
  rw [← e, whit_colProd hφ v _ n g, sum_linP_colOf, e, psiN]

theorem whit_Kv {φ : AdelicGL n → ℂ} (v : Place) (hK : ∀ κ ∈ localMaximalCompact v,
    rightFinite κ φ = φ) (g : AdelicGL n) (κ : GL (Fin n) FiniteAdeles)
    (hκ : κ ∈ localMaximalCompact v) : whit φ (g.1, g.2 * κ) = whit φ g := by
  rw [← whit_rightFinite, hK κ hκ]

end Selberg.Automorphic.RS
