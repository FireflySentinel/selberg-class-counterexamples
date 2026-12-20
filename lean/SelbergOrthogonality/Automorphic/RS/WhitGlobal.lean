module

public import SelbergOrthogonality.Automorphic.RS.Whittaker
public import SelbergOrthogonality.Automorphic.Cusp.Calculus
public import SelbergOrthogonality.Automorphic.Reduce.Dense

@[expose] public section

noncomputable section

open Finset Matrix Filter Topology Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem exists_hom_period {ι : Type*} [Fintype ι] (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles)))
    (f : (ι → FiniteAdeles) → GL (Fin n) FiniteAdeles) (hfc : Continuous f)
    (hadd : ∀ y z, f (y + z) = f y * f z) (h0 : f 0 = 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ι → ℤ, f (fun e => ((L * k e : ℤ) : FiniteAdeles)) ∈ U := by
  classical
  have hcoord : ∀ e : ι, ∃ N : ℕ, N ≠ 0 ∧ ∀ m : ℤ,
      f (Pi.single e ((N : FiniteAdeles) * (m : FiniteAdeles))) ∈ U := by
    intro e
    have hopen : IsOpen ((fun c : FiniteAdeles => f (Pi.single e c)) ⁻¹' (U : Set _)) :=
      hU.preimage (hfc.comp (continuous_single e))
    have hz : (0 : FiniteAdeles) ∈ (fun c : FiniteAdeles => f (Pi.single e c)) ⁻¹' (U : Set _) := by
      simp [Pi.single_zero, h0, U.one_mem]
    obtain ⟨N, hN, hNx⟩ := Reduce.exists_natCast_mul_mem_of_isCompact Reduce.isCompact_intAdeles
      (hopen.mem_nhds hz)
    exact ⟨N, hN, fun m => hNx _ (Reduce.intCast_mem_intAdeles m)⟩
  choose N hN hNm using hcoord
  refine ⟨∏ e, N e, Finset.prod_pos fun e _ => Nat.pos_of_ne_zero (hN e), fun k => ?_⟩
  have hsum : (fun e => (((∏ e', N e') * k e : ℤ) : FiniteAdeles)) =
      ∑ e, Pi.single e ((N e : FiniteAdeles) *
        (((∏ e' ∈ Finset.univ.erase e, N e') * k e : ℤ) : FiniteAdeles)) := by
    funext e'
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · simp only [Pi.single_eq_same]
      rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ e')]
      push_cast
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hall : ∀ (s : Finset ι) (g : ι → ι → FiniteAdeles), (∀ e, f (g e) ∈ U) →
      f (∑ e ∈ s, g e) ∈ U := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert e s he ih =>
      rw [Finset.sum_insert he, hadd]
      exact U.mul_mem (hg e) ih
  have e1 : (fun e => ((((∏ e', N e' : ℕ) : ℤ) * k e : ℤ) : FiniteAdeles)) =
      (fun e => (((∏ e', N e') * k e : ℤ) : FiniteAdeles)) := by
    funext e
    push_cast
    rfl
  rw [e1, hsum]
  exact hall _ _ fun e => hNm e _

def intAf (k : Fin n → ℤ) (M : ℕ) : Fin n → FiniteAdeles := fun r => ((M * k r : ℤ) : FiniteAdeles)

theorem exists_colPeriod (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) (h : GL (Fin n) FiniteAdeles) :
    ∃ M : ℕ, 0 < M ∧ ∀ (j : ℕ) (k : Fin n → ℤ), h⁻¹ * colGL j (intAf k M) * h ∈ U := by
  have hj : ∀ j : Fin n, ∃ L : ℕ, 0 < L ∧ ∀ k : Fin n → ℤ,
      h⁻¹ * colGL (j : ℕ) (intAf k L) * h ∈ U := by
    intro j
    obtain ⟨L, hL, hk⟩ := exists_hom_period U hU (fun y => h⁻¹ * colGL (j : ℕ) y * h)
      ((continuous_const.mul (continuous_colGL _)).mul continuous_const)
      (fun y z => by rw [← colGL_mul]; group) (by rw [colGL_zero]; group)
    exact ⟨L, hL, fun k => hk k⟩
  choose L hL hLk using hj
  refine ⟨∏ j, L j, Finset.prod_pos fun j _ => hL j, fun j k => ?_⟩
  by_cases hjn : j < n
  · have e : intAf k (∏ j, L j) =
        intAf (fun r => ((∏ j' ∈ univ.erase ⟨j, hjn⟩, L j' : ℕ) : ℤ) * k r) (L ⟨j, hjn⟩) := by
      funext r
      simp only [intAf]
      rw [← Finset.mul_prod_erase univ L (mem_univ ⟨j, hjn⟩)]
      push_cast
      ring
    rw [e]
    exact hLk ⟨j, hjn⟩ _
  · rw [colGL_of_le (not_lt.mp hjn), mul_one, inv_mul_cancel]
    exact U.one_mem

structure WhitOK (φ : AdelicGL n → ℂ) : Prop where
  rat : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n), φ (rationalPoint γ * g) = φ g
  loc : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ
  cont : ∀ h, Continuous fun y : GL (Fin n) ℝ => φ (y, h)

theorem _root_.Selberg.IsAutomorphicForm.whitOK {φ : AdelicGL n → ℂ} (hφ : IsAutomorphicForm φ) :
    WhitOK φ :=
  ⟨hφ.rational, hφ.locallyConstant, hφ.realSmooth.continuous⟩

theorem rationalPoint_colGL (j : ℕ) (q : Fin n → ℚ) :
    rationalPoint (colGL j q) =
      (colGL j (fun r => (q r : ℝ)), colGL j (fun r => algebraMap ℚ FiniteAdeles (q r))) := by
  simp only [rationalPoint, colGL_map]
  rfl

theorem rat_colGL {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (j : ℕ) (q : Fin n → ℚ)
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    φ (y, colGL j (fun r => algebraMap ℚ FiniteAdeles (q r)) * h) =
      φ (colGL j (fun r => -(q r : ℝ)) * y, h) := by
  have e : ((y, colGL j (fun r => algebraMap ℚ FiniteAdeles (q r)) * h) : AdelicGL n) =
      rationalPoint (colGL j q) * (colGL j (fun r => -(q r : ℝ)) * y, h) := by
    rw [rationalPoint_colGL, Prod.mk_mul_mk, ← mul_assoc, colGL_mul]
    congr 1
    have : ((fun r => (q r : ℝ)) + fun r => -(q r : ℝ)) = 0 := by
      funext r
      simp
    rw [this, colGL_zero, one_mul]
  rw [e, hφ.rat]

theorem perR_of {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (h : GL (Fin n) FiniteAdeles) :
    ∃ M, 0 < M ∧ PerR M (fun y => φ (y, h)) := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  obtain ⟨M, hM, hper⟩ := exists_colPeriod U hU h
  refine ⟨M, hM, fun j k y => ?_⟩
  have e1 := rat_colGL hφ j (fun r => ((M * (-k r) : ℤ) : ℚ)) y h
  have e2 : (fun r => -(((M * (-k r) : ℤ) : ℚ) : ℝ)) = (M : ℝ) • intV k := by
    funext r
    simp [intV]
  have e3 : (fun r => algebraMap ℚ FiniteAdeles (((M * (-k r) : ℤ) : ℚ))) = intAf (-k) M := by
    funext r
    simp [intAf]
  rw [e2, e3] at e1
  show φ (colGL j ((M : ℝ) • intV k) * y, h) = φ (y, h)
  rw [← e1]
  have e4 : colGL j (intAf (-k) M) * h = h * (h⁻¹ * colGL j (intAf (-k) M) * h) := by group
  rw [e4]
  have := congrFun (hinv _ (hper j (-k))) (y, h)
  exact this

open Classical in
def whit (φ : AdelicGL n → ℂ) (g : AdelicGL n) : ℂ :=
  if h : ∃ M, 0 < M ∧ PerR M (fun y => φ (y, g.2)) then
    whitR (Classical.choose h) (fun y => φ (y, g.2)) g.1 else 0

theorem whit_eq {φ : AdelicGL n → ℂ} {g : AdelicGL n} (hc : Continuous fun y => φ (y, g.2))
    {M : ℕ} (hM : 0 < M) (hP : PerR M (fun y => φ (y, g.2))) :
    whit φ g = whitR M (fun y => φ (y, g.2)) g.1 := by
  have h : ∃ M, 0 < M ∧ PerR M (fun y => φ (y, g.2)) := ⟨M, hM, hP⟩
  rw [whit, dite_eq_left h]
  rw [whitR_indep (Classical.choose_spec h).1 hM (Classical.choose_spec h).2 hP hc]

theorem whit_rightFinite (φ : AdelicGL n → ℂ) (r : GL (Fin n) FiniteAdeles) (g : AdelicGL n) :
    whit (rightFinite r φ) g = whit φ (g.1, g.2 * r) := rfl

theorem whit_real {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (j : ℕ) (a : Fin n → ℝ)
    (g : AdelicGL n) : whit φ (colGL j a * g.1, g.2) = chi j (-a) * whit φ g := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  rw [whit_eq (g := (colGL j a * g.1, g.2)) (hφ.cont _) hM hP, whit_eq (hφ.cont _) hM hP]
  exact whitR_eqv hM hP (hφ.cont _) j a g.1

theorem whit_rat {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (j : ℕ) (q : Fin n → ℚ)
    (g : AdelicGL n) :
    whit φ (g.1, colGL j (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2) =
      chi j (fun r => (q r : ℝ)) * whit φ g := by
  set h' := colGL j (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  obtain ⟨M', hM', hP'⟩ := perR_of hφ h'
  have hfun : (fun y => φ (y, h')) = fun y => φ (colGL j (fun r => -(q r : ℝ)) * y, g.2) := by
    funext y
    exact rat_colGL hφ j q y g.2
  rw [whit_eq (g := (g.1, h')) (hφ.cont _) hM' hP', whit_eq (hφ.cont _) hM hP]
  rw [← whitR_mul hM' hM hP' (hφ.cont _)]
  simp only
  rw [hfun]
  have hP2 : PerR (M' * M) (fun y => φ (y, g.2)) := by
    rw [mul_comm]
    exact hP.mul M'
  rw [whitR_comm (by positivity) hP2 (hφ.cont _) j _ g.1, mul_comm M' M,
    whitR_mul hM hM' hP (hφ.cont _)]
  congr 2
  funext r
  simp

theorem whit_mem {φ : AdelicGL n → ℂ} {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hinv : ∀ h ∈ U, rightFinite h φ = φ) (g : AdelicGL n) {u : GL (Fin n) FiniteAdeles}
    (hu : u ∈ U) : whit φ (g.1, g.2 * u) = whit φ g := by
  rw [← whit_rightFinite, hinv u hu]

theorem whit_fin {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hinv : ∀ h ∈ U, rightFinite h φ = φ) (j : ℕ) (z : Fin n → FiniteAdeles) (q : Fin n → ℚ)
    (g : AdelicGL n)
    (hz : g.2⁻¹ * colGL j (z - fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2 ∈ U) :
    whit φ (g.1, colGL j z * g.2) = chi j (fun r => (q r : ℝ)) * whit φ g := by
  have e : colGL j z * g.2 = (colGL j (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2) *
      (g.2⁻¹ * colGL j (z - fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2) := by
    rw [mul_assoc, ← mul_assoc g.2, ← mul_assoc g.2, mul_inv_cancel, one_mul, ← mul_assoc,
      colGL_mul, add_sub_cancel]
  rw [e, whit_mem hinv (g.1, colGL j (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2) hz]
  exact whit_rat hφ j q g

end Selberg.Automorphic.RS
