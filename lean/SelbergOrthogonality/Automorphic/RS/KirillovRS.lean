module

public import SelbergOrthogonality.Automorphic.JPSS.KirillovBad
public import SelbergOrthogonality.Automorphic.RS.Box
public import SelbergOrthogonality.Automorphic.RS.WhitCut
public import SelbergOrthogonality.Automorphic.RS.GoodPlace
public import SelbergOrthogonality.Automorphic.Eisenstein.Residue

@[expose] public section

noncomputable section

open Matrix Filter Topology MeasureTheory IsDedekindDomain Rat.HeightOneSpectrum
open scoped ComplexConjugate SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

open Selberg.Automorphic Selberg.Automorphic.Local Selberg.Automorphic.Reduce
  Selberg.Automorphic.Cusp Selberg.Automorphic.Measure
open Selberg.Automorphic.Eisenstein (Euc FinSB finPart ratToAf ratToR IsIntVec)
open Selberg.Automorphic.JPSS (PosQ SPos dP)
open Selberg.Automorphic.Arch (iwInt rhoB)

variable {r : ℕ}

def condS (S : Finset Place) (L : Place → ℕ) (x : Fin (r + 1) → FiniteAdeles) : Prop :=
  IsIntVec x ∧ ∀ v ∈ S, ∀ j, ‖eL v (x j v) - Local.eLast (p := pr v) (r + 1) j‖ ≤
    (pr v : ℝ) ^ (-(L v : ℤ))

def NS (S : Finset Place) (L : Place → ℕ) : ℕ := ∏ v ∈ S, pr v ^ L v

theorem norm_NS_le (S : Finset Place) (L : Place → ℕ) {v : Place} (hv : v ∈ S) :
    ‖((NS S L : ℕ) : ℚ_[pr v])‖ ≤ (pr v : ℝ) ^ (-(L v : ℤ)) := by
  have hd : ((pr v ^ L v : ℕ) : ℤ) ∣ ((NS S L : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun w => pr w ^ L w) hv)
  have := (Padic.norm_int_le_pow_iff_dvd (p := pr v) ((NS S L : ℕ) : ℤ) (L v)).mpr
    (by exact_mod_cast hd)
  simpa using this

theorem ultra_shift {p : ℕ} [Fact p.Prime] {a b e : ℚ_[p]} {R : ℝ} (hb : ‖b‖ ≤ R) :
    ‖a + b - e‖ ≤ R ↔ ‖a - e‖ ≤ R := by
  constructor
  · intro h
    have e1 : a - e = (a + b - e) + (-b) := by ring
    rw [e1]
    exact (Padic.nonarchimedean _ _).trans (max_le h (by rwa [norm_neg]))
  · intro h
    have e1 : a + b - e = (a - e) + b := by ring
    rw [e1]
    exact (Padic.nonarchimedean _ _).trans (max_le h hb)

theorem condS_add {S : Finset Place} {L : Place → ℕ} (x : Fin (r + 1) → FiniteAdeles)
    {y : Fin (r + 1) → FiniteAdeles} (hy : IsIntVec y) :
    condS S L (x + (NS S L : FiniteAdeles) • y) ↔ condS S L x := by
  have hNy : ∀ j, (NS S L : FiniteAdeles) * y j ∈ intAdeles := fun j =>
    intAdeles.mul_mem (natCast_mem intAdeles _) (hy j)
  have hInt : IsIntVec (x + (NS S L : FiniteAdeles) • y) ↔ IsIntVec x := by
    refine forall_congr' fun j => ?_
    show x j + (NS S L : FiniteAdeles) * y j ∈ intAdeles ↔ x j ∈ intAdeles
    exact add_mem_cancel_right (hNy j)
  refine and_congr hInt (forall₂_congr fun v hv => forall_congr' fun j => ?_)
  have e : eL v ((x + (NS S L : FiniteAdeles) • y) j v) =
      eL v (x j v) + ((NS S L : ℕ) : ℚ_[pr v]) * eL v (y j v) := by
    show eL v (x j v + ((NS S L : ℕ) : Loc v) * y j v) = _
    rw [map_add, map_mul, map_natCast]
  rw [e]
  refine ultra_shift ?_
  rw [norm_mul]
  have h1 := (mem_integers_iff v _).mp (hy j v)
  calc ‖((NS S L : ℕ) : ℚ_[pr v])‖ * ‖eL v (y j v)‖ ≤ (pr v : ℝ) ^ (-(L v : ℤ)) * 1 :=
        mul_le_mul (norm_NS_le S L hv) h1 (norm_nonneg _) (bnd_pos _).le
    _ = _ := mul_one _

open Classical in
def finSBS (S : Finset Place) (L : Place → ℕ) : FinSB (r + 1) where
  Φ x := if condS S L x then 1 else 0
  N := NS S L
  M := 1
  N_pos := Finset.prod_pos fun v _ => pow_pos (Fact.out : (pr v).Prime).pos _
  M_pos := one_pos
  periodic x y hy := by
    simp only [condS_add x hy]
  support x hx := by
    rw [Nat.cast_one, one_smul]
    by_contra h
    exact hx (ite_eq_right_of_eq_false _ _ (eq_false fun hc => h hc.1))

theorem finSBS_nonneg (S : Finset Place) (L : Place → ℕ) (x : Fin (r + 1) → FiniteAdeles) :
    0 ≤ (finSBS S L).Φ x := by
  classical
  show 0 ≤ (if condS S L x then (1 : ℂ) else 0)
  split_ifs
  · exact zero_le_one
  · exact le_refl 0

theorem vecMul_eLast_ratToAf (M : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles) :
    vecMul (ratToAf (eLast (r + 1))) M = fun j => M (Fin.last r) j := by
  funext j
  simp only [Matrix.vecMul, dotProduct, ratToAf]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [eLast]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ r := fun h => hb (Fin.ext (by simp; omega))
    simp [eLast, hb']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem lastRow_last {p : ℕ} [Fact p.Prime] (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[p]) :
    Local.lastRow M = fun j => M (Fin.last r) j := by
  funext j
  simp only [Local.lastRow, Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [Local.eLast]
  · intro b _ hb
    have hb' : r ≠ (b : ℕ) := fun h => hb (Fin.ext (by simp; omega))
    simp [Local.eLast, hb']
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem toP_locG_apply (v : Place) (g : GL (Fin (r + 1)) FiniteAdeles) (i j : Fin (r + 1)) :
    ((toP v (locG v g) : GL (Fin (r + 1)) ℚ_[pr v]) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr v])
      i j = eL v ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles) i j v) := rfl

theorem condS_iff (S : Finset Place) (L : Place → ℕ) (g : GL (Fin (r + 1)) FiniteAdeles) :
    condS S L (vecMul (ratToAf (eLast (r + 1))) (g : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles)) ↔
      IsIntVec (fun j => (g : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles) (Fin.last r) j) ∧
        ∀ v ∈ S, InLoc (L v) ((toP v (locG v g) : GL (Fin (r + 1)) ℚ_[pr v]) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr v]) := by
  unfold condS InLoc
  rw [vecMul_eLast_ratToAf]
  refine and_congr Iff.rfl (forall₂_congr fun v _ => forall_congr' fun j => ?_)
  rw [lastRow_last]
  rfl

theorem intVec_last {S : Finset Place} {L : Place → ℕ} {g : GL (Fin (r + 1)) FiniteAdeles}
    (hIn : ∀ v ∈ S, InLoc (L v) ((toP v (locG v g) : GL (Fin (r + 1)) ℚ_[pr v]) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr v]))
    (hgood : ∀ w ∉ S, toP w (locG w g) ∈ Local.congr (p := pr w) (r + 1) 0) :
    IsIntVec (fun j => (g : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles) (Fin.last r) j) := by
  intro j w
  rw [mem_integers_iff, ← toP_locG_apply]
  by_cases hw : w ∈ S
  · have h1 := hIn w hw j
    rw [lastRow_last] at h1
    have h2 : ‖Local.eLast (p := pr w) (r + 1) j‖ ≤ 1 := by
      unfold Local.eLast
      split_ifs <;> simp
    have e : ((toP w (locG w g) : GL (Fin (r + 1)) ℚ_[pr w]) : Matrix (Fin (r + 1)) (Fin (r + 1))
        ℚ_[pr w]) (Fin.last r) j = (((toP w (locG w g) : GL (Fin (r + 1)) ℚ_[pr w]) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr w]) (Fin.last r) j -
            Local.eLast (r + 1) j) + Local.eLast (r + 1) j := by ring
    rw [e]
    exact (Padic.nonarchimedean _ _).trans (max_le (h1.trans (bnd_le_one _)) h2)
  · exact (hgood w hw).1.integral (Fin.last r) j

theorem rloc_S {Φ φ' : AdelicGL (r + 1) → ℂ} (L J : Place → ℕ) (y : GL (Fin (r + 1)) ℝ)
    (S : Finset Place) (hP : ∀ v ∈ S, RLoc v (L v) (J v) Φ φ') (g : GL (Fin (r + 1)) FiniteAdeles)
    (hIn : ∀ v ∈ S, InLoc (L v) ((toP v (locG v g) : GL (Fin (r + 1)) ℚ_[pr v]) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr v])) :
    ∃ x : GL (Fin (r + 1)) FiniteAdeles, (∀ v ∈ S, localComponent v x = 1) ∧
      (∀ w ∉ S, localComponent w x = localComponent w g) ∧
      whit Φ (y, g) * conj (whit φ' (y, g)) =
        (JPSS.badSet S J).indicator (fun _ => whit Φ (y, x) * conj (whit φ' (y, x))) g := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨g, fun v hv => absurd hv (Finset.notMem_empty v), fun _ _ => rfl, ?_⟩
    rw [Set.indicator_of_mem (show g ∈ JPSS.badSet (∅ : Finset Place) J from
      fun v hv => absurd hv (Finset.notMem_empty v))]
  | insert v S hvS ih =>
    obtain ⟨x₁, hx₁, hx₁v, hx₁w⟩ := peel v g
    set h := toP v (locG v g)
    have hg' : g = x₁ * liftGL v (ofP v h) := by rw [RS.ofP_toP]; exact hx₁
    have hloc : ∀ w ∈ S, locG w x₁ = locG w g := fun w hw =>
      Units.ext (by rw [val_locG, val_locG, hx₁w w (fun e => hvS (e ▸ hw))])
    obtain ⟨x, hxS, hxw, hF⟩ := ih (fun w hw => hP w (Finset.mem_insert_of_mem hw)) x₁
      (fun w hw => by rw [hloc w hw]; exact hIn w (Finset.mem_insert_of_mem hw))
    refine ⟨x, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · rw [hxw w hvS, hx₁v]
      · exact hxS w hwS
    · have hwv : w ≠ v := fun e => hw (e ▸ Finset.mem_insert_self v S)
      have hwS : w ∉ S := fun h' => hw (Finset.mem_insert_of_mem h')
      rw [hxw w hwS, hx₁w w hwv]
    · have e1 := hP v (Finset.mem_insert_self v S) (y, x₁) (y, x₁) hx₁v hx₁v h
        (hIn v (Finset.mem_insert_self v S))
      dsimp only at e1
      conv_lhs => rw [hg']
      rw [e1, hF]
      have key : g ∈ JPSS.badSet (insert v S) J ↔ h ∈ NK (r + 1) (J v) ∧ x₁ ∈ JPSS.badSet S J := by
        simp only [JPSS.badSet, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun w hw => by rw [hloc w hw]; exact h2 w hw⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun w hw => by rw [← hloc w hw]; exact h2 w hw⟩
      by_cases h1 : h ∈ NK (r + 1) (J v)
      · by_cases h2 : x₁ ∈ JPSS.badSet S J
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (key.mpr ⟨h1, h2⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem fun H => h2 (key.mp H).2]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun H => h1 (key.mp H).1]

def aT (Φs : 𝓢(Euc (r + 1), ℂ)) (y : GL (Fin (r + 1)) ℝ) : ℂ :=
  (‖Φs (WithLp.toLp 2 (vecMul ((1 : ℝ) • ratToR (eLast (r + 1)))
    (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)))‖ : ℂ)

open Classical in
theorem psiW_of_cond {Φ φ' : AdelicGL (r + 1) → ℂ} (Φs : 𝓢(Euc (r + 1), ℂ)) {S : Finset Place}
    {L : Place → ℕ} {x : AdelicGL (r + 1)}
    (h : condS S L (vecMul (ratToAf (eLast (r + 1))) (x.2 : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles))) :
    psiW Φ φ' Φs (finSBS S L) x = whit Φ x * conj (whit φ' x) * aT Φs x.1 := by
  have e : ‖finPart (finSBS S L) x.2 (eLast (r + 1))‖ = 1 := by
    show ‖(if condS S L _ then (1 : ℂ) else 0)‖ = 1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), norm_one]
  rw [psiW, term, norm_mul, e, mul_one]
  rfl

open Classical in
theorem psiW_of_not {Φ φ' : AdelicGL (r + 1) → ℂ} (Φs : 𝓢(Euc (r + 1), ℂ)) {S : Finset Place}
    {L : Place → ℕ} {x : AdelicGL (r + 1)}
    (h : ¬ condS S L (vecMul (ratToAf (eLast (r + 1))) (x.2 : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles))) :
    psiW Φ φ' Φs (finSBS S L) x = 0 := by
  have e : ‖finPart (finSBS S L) x.2 (eLast (r + 1))‖ = 0 := by
    show ‖(if condS S L _ then (1 : ℂ) else 0)‖ = 0
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), norm_zero]
  rw [psiW, term, norm_mul, e, mul_zero, Complex.ofReal_zero, mul_zero]

def inLocSet (S : Finset Place) (L : Place → ℕ) : Set (GL (Fin (r + 1)) FiniteAdeles) :=
  {g | ∀ v ∈ S, InLoc (L v) ((toP v (locG v g) : GL (Fin (r + 1)) ℚ_[pr v]) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr v])}

theorem isOpen_ball_le {p : ℕ} [Fact p.Prime] (c : ℚ_[p]) (k : ℕ) :
    IsOpen {x : ℚ_[p] | ‖x - c‖ ≤ (p : ℝ) ^ (-(k : ℤ))} := by
  have e : {x : ℚ_[p] | ‖x - c‖ ≤ (p : ℝ) ^ (-(k : ℤ))} = Metric.closedBall c ((p : ℝ) ^ (-(k : ℤ))) := by
    ext x
    simp [dist_eq_norm]
  rw [e]
  exact IsUltrametricDist.isOpen_closedBall c (bnd_pos _).ne'

theorem isOpen_inLocSet (S : Finset Place) (L : Place → ℕ) : IsOpen (inLocSet (r := r) S L) := by
  have e : inLocSet (r := r) S L = ⋂ v ∈ S, ⋂ j, (fun g : GL (Fin (r + 1)) FiniteAdeles =>
      ((toP v (locG v g) : GL (Fin (r + 1)) ℚ_[pr v]) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[pr v])
        (Fin.last r) j) ⁻¹' {x | ‖x - Local.eLast (p := pr v) (r + 1) j‖ ≤
          (pr v : ℝ) ^ (-(L v : ℤ))} := by
    ext g
    simp only [inLocSet, InLoc, lastRow_last, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [e]
  refine isOpen_biInter_finset fun v _ => isOpen_iInter_of_finite fun j => ?_
  exact (isOpen_ball_le _ _).preimage
    ((Units.continuous_val.comp (JPSS.continuous_toP_locG v)).matrix_elem _ _)

theorem one_mem_inLocSet (S : Finset Place) (L : Place → ℕ) :
    (1 : GL (Fin (r + 1)) FiniteAdeles) ∈ inLocSet S L := fun v _ => by
  rw [map_one, map_one, Units.val_one]
  exact inLoc_one _ _

theorem good_congr {N : ℕ} {S : Finset Place} (hSN : ∀ v, pr v < N → v ∈ S) (a : SPos (r + 1) N)
    {κ : GL (Fin (r + 1)) FiniteAdeles} (hκ : κ ∈ Kf (r + 1)) {w : Place} (hw : w ∉ S) :
    toP w (locG w (ratGL (r + 1) (dP a.1) * κ)) ∈ Local.congr (p := pr w) (r + 1) 0 := by
  have hN : N ≤ pr w := by
    by_contra h
    exact hw (hSN w (by omega))
  rw [map_mul, map_mul, JPSS.toP_locG_dP]
  have h0 : (fun i => padicValRat (pr w) (a.1.1 i)) = 0 :=
    funext fun i => a.2 i (pr w) Fact.out hN
  rw [h0, pD_zero, one_mul]
  exact (Local.congr _ 0).mul_mem (JPSS.wP_mem w a.1) (JPSS.mem_Kf_iff_local.mp hκ w)

theorem condS_one (S : Finset Place) (L : Place → ℕ) :
    condS S L (vecMul (ratToAf (eLast (r + 1)))
      ((1 : GL (Fin (r + 1)) FiniteAdeles) : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles)) := by
  rw [condS_iff]
  refine ⟨intVec_last (one_mem_inLocSet S L) fun w _ => ?_, one_mem_inLocSet S L⟩
  rw [map_one, map_one]
  exact (Local.congr _ 0).one_mem

open Classical in
theorem finPart_finSBS_one (S : Finset Place) (L : Place → ℕ) :
    finPart (finSBS S L) (1 : GL (Fin (r + 1)) FiniteAdeles) (eLast (r + 1)) = 1 := by
  show (if condS S L _ then (1 : ℂ) else 0) = 1
  exact ite_eq_left_of_eq_true _ _ (eq_true (condS_one S L))

open Classical in
theorem finSBS_good {S : Finset Place} (L : Place → ℕ) {v : Place} (hv : v ∉ S) :
    GoodPhi (finSBS (r := r) S L) v := by
  refine ⟨fun x y hxy hx hy => ?_, fun x ⟨i, hi⟩ => ?_⟩
  · have hiff : condS S L x ↔ condS S L y := by
      have hint : IsIntVec x ↔ IsIntVec y := by
        refine forall_congr' fun i => ?_
        show (∀ w, x i w ∈ w.adicCompletionIntegers ℚ) ↔ ∀ w, y i w ∈ w.adicCompletionIntegers ℚ
        refine forall_congr' fun w => ?_
        by_cases hw : w = v
        · subst hw
          exact ⟨fun _ => hy i, fun _ => hx i⟩
        · rw [hxy w hw i]
      refine and_congr hint (forall₂_congr fun w hw => forall_congr' fun j => ?_)
      rw [hxy w (fun e => hv (e ▸ hw)) j]
    show (if condS S L x then (1 : ℂ) else 0) = if condS S L y then 1 else 0
    rw [show condS S L x = condS S L y from propext hiff]
  · show (if condS S L x then (1 : ℂ) else 0) = 0
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hi (h.1 i v))

open Classical in
theorem rs_point {N : ℕ} {Φ φ' : AdelicGL (r + 1) → ℂ} (hΦ : WhitOK Φ) (hφ' : WhitOK φ')
    (S : Finset Place) (hSN : ∀ v, pr v < N → v ∈ S) (L J : Place → ℕ)
    (hP : ∀ v ∈ S, RLoc v (L v) (J v) Φ φ') (hKΦ : ∀ v ∉ S, KInv v Φ) (hKφ' : ∀ v ∉ S, KInv v φ')
    (Φs : 𝓢(Euc (r + 1), ℂ)) (a : SPos (r + 1) N) {κ : GL (Fin (r + 1)) FiniteAdeles}
    (hκ : κ ∈ Kf (r + 1)) (y : GL (Fin (r + 1)) ℝ) :
    psiW Φ φ' Φs (finSBS S L) (y, ratGL (r + 1) (dP a.1) * κ) =
      if ∀ i, a.1.1 i = 1 then
        (JPSS.badSet S J ∩ inLocSet S L).indicator
          (fun _ => psiW Φ φ' Φs (finSBS S L) (y, 1)) κ
      else 0 := by
  set g := ratGL (r + 1) (dP a.1) * κ with hgdef
  have hgood : ∀ w ∉ S, toP w (locG w g) ∈ Local.congr (p := pr w) (r + 1) 0 :=
    fun w hw => good_congr hSN a hκ hw
  have hcond : condS S L (vecMul (ratToAf (eLast (r + 1)))
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles)) ↔ g ∈ inLocSet S L := by
    rw [condS_iff]
    exact ⟨fun h => h.2, fun h => ⟨intVec_last h hgood, h⟩⟩
  have h1cond := condS_one (r := r) S L
  have hpsi1 : psiW Φ φ' Φs (finSBS S L) (y, 1) =
      whit Φ (y, 1) * conj (whit φ' (y, 1)) * aT Φs y := psiW_of_cond (x := (y, 1)) Φs h1cond
  have hr : (∀ i, a.1.1 i = 1) → g = κ := fun ha => by
    rw [hgdef, JPSS.ratGL_dP_one ha, one_mul]
  by_cases hIn : g ∈ inLocSet S L
  · rw [psiW_of_cond (x := (y, g)) Φs (hcond.mpr hIn)]
    obtain ⟨x, hxS, hxw, hF⟩ := rloc_S L J y S hP g hIn
    dsimp only
    rw [hF]
    by_cases hB : g ∈ JPSS.badSet S J
    · have ha : ∀ i, a.1.1 i = 1 := fun i => by
        apply JPSS.eq_one_of_padicValRat (a.1.2 i)
        intro p hp
        have hpv : pr (primesEquiv.symm ⟨p, hp⟩) = p := JPSS.pr_symm p hp
        by_cases hvS : primesEquiv.symm ⟨p, hp⟩ ∈ S
        · have h1 := hB _ hvS
          rw [hgdef, map_mul, map_mul] at h1
          rw [← hpv]
          exact JPSS.val_zero_of_NK (JPSS.mem_Kf_iff_local.mp hκ _) h1 i
        · have hN : N ≤ p := by
            by_contra hlt
            exact hvS (hSN _ (by rw [hpv]; omega))
          exact a.2 i p hp hN
      have hgk := hr ha
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha), Set.indicator_of_mem hB]
      rw [hgk] at hB hIn
      rw [Set.indicator_of_mem (show κ ∈ JPSS.badSet S J ∩ inLocSet S L from ⟨hB, hIn⟩), hpsi1]
      have hxeq : ∀ w ∉ S, localComponent w x = localComponent w κ := fun w hw => by
        rw [hxw w hw, hgk]
      have hxK : x ∈ Kf (r + 1) := JPSS.mem_Kf_iff_local.mpr fun w => by
        by_cases hw : w ∈ S
        · have e : locG w x = 1 := Units.ext (by rw [val_locG, hxS w hw, Units.val_one])
          rw [e, map_one]
          exact (Local.congr (p := pr w) (r + 1) 0).one_mem
        · have e : locG w x = locG w κ := Units.ext (by rw [val_locG, val_locG, hxeq w hw])
          rw [e]
          exact JPSS.mem_Kf_iff_local.mp hκ w
      have e1 : whit Φ (y, x) = whit Φ (y, 1) := by
        rw [← JPSS.whit_KS hΦ S hKΦ hxK hxS ((y, 1) : AdelicGL (r + 1))]
        show whit Φ (y, x) = whit Φ (y, 1 * x)
        rw [one_mul]
      have e2 : whit φ' (y, x) = whit φ' (y, 1) := by
        rw [← JPSS.whit_KS hφ' S hKφ' hxK hxS ((y, 1) : AdelicGL (r + 1))]
        show whit φ' (y, x) = whit φ' (y, 1 * x)
        rw [one_mul]
      rw [e1, e2]
    · rw [Set.indicator_of_notMem hB, zero_mul]
      split_ifs with ha
      · rw [hr ha] at hB
        rw [Set.indicator_of_notMem fun H => hB H.1]
      · rfl
  · rw [psiW_of_not (x := (y, g)) Φs (fun h => hIn (hcond.mp h))]
    split_ifs with ha
    · rw [hr ha] at hIn
      rw [Set.indicator_of_notMem fun H => hIn H.2]
    · rfl

theorem boxT_bad {N : ℕ} {Φ φ' : AdelicGL (r + 1) → ℂ} (hΦ : WhitOK Φ) (hφ' : WhitOK φ')
    (S : Finset Place) (hSN : ∀ v, pr v < N → v ∈ S) (L J : Place → ℕ)
    (hP : ∀ v ∈ S, RLoc v (L v) (J v) Φ φ') (hKΦ : ∀ v ∉ S, KInv v Φ) (hKφ' : ∀ v ∉ S, KInv v φ')
    (Φs : 𝓢(Euc (r + 1), ℂ)) (a : SPos (r + 1) N) (σ : ℝ) :
    boxT Φ φ' Φs (finSBS S L) σ a.1 =
      if ∀ i, a.1.1 i = 1 then
        ((iwC (haarB (r + 1)) : ℝ) : ℂ) * ((haarF (r + 1)).real
          ((Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)) ∩ (JPSS.badSet S J ∩ inLocSet S L)) : ℂ) *
          iwInt (r + 1) (fun y => psiW Φ φ' Φs (finSBS S L) (y, 1)) σ
      else 0 := by
  classical
  have hK : MeasurableSet (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)) := isOpen_Kf.measurableSet
  have hBm : MeasurableSet (JPSS.badSet S J ∩ inLocSet (r := r) S L) :=
    ((JPSS.isOpen_badSet S J).inter (isOpen_inLocSet S L)).measurableSet
  set I := iwInt (r + 1) (fun y => psiW Φ φ' Φs (finSBS S L) (y, 1)) σ
  have hfun : ∀ κ ∈ (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)),
      (fun y => psiW Φ φ' Φs (finSBS S L) (y, ratGL (r + 1) (dP a.1) * κ)) = fun y =>
        if ∀ i, a.1.1 i = 1 then (JPSS.badSet S J ∩ inLocSet S L).indicator
          (fun _ => psiW Φ φ' Φs (finSBS S L) (y, 1)) κ else 0 :=
    fun κ hκ => funext fun y => rs_point hΦ hφ' S hSN L J hP hKΦ hKφ' Φs a hκ y
  unfold boxT
  by_cases ha : ∀ i, a.1.1 i = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    have hl : logT a.1 = 0 := funext fun i => by simp [logT, ha i]
    have hpre : Complex.exp (-((σ : ℂ) * ((∑ i, logT a.1 i : ℝ) : ℂ)) + (rhoB (logT a.1) : ℂ)) = 1 := by
      simp [hl, rhoB]
    rw [hpre, one_mul]
    have hpt : ∀ κ ∈ (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)),
        ((iwC (haarB (r + 1)) : ℝ) : ℂ) *
          iwInt (r + 1) (fun y => psiW Φ φ' Φs (finSBS S L) (y, ratGL (r + 1) (dP a.1) * κ)) σ =
        (JPSS.badSet S J ∩ inLocSet S L).indicator (fun _ => ((iwC (haarB (r + 1)) : ℝ) : ℂ) * I) κ := by
      intro κ hκ
      rw [hfun κ hκ]
      simp only [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      by_cases hκB : κ ∈ JPSS.badSet S J ∩ inLocSet S L
      · simp only [Set.indicator_of_mem hκB, I]
      · simp only [Set.indicator_of_notMem hκB, JPSS.iwInt_zero, mul_zero]
    rw [setIntegral_congr_fun hK hpt, setIntegral_indicator hBm, setIntegral_const, Complex.real_smul]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
    have hpt : ∀ κ ∈ (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)),
        ((iwC (haarB (r + 1)) : ℝ) : ℂ) *
          iwInt (r + 1) (fun y => psiW Φ φ' Φs (finSBS S L) (y, ratGL (r + 1) (dP a.1) * κ)) σ = 0 := by
      intro κ hκ
      rw [hfun κ hκ]
      simp only [ite_eq_right_of_eq_false _ _ (eq_false ha), JPSS.iwInt_zero, mul_zero]
    rw [setIntegral_congr_fun hK hpt, integral_zero, mul_zero]

def CSof (S : Finset Place) (L J : Place → ℕ) : ℂ :=
  ((iwC (haarB (r + 1)) : ℝ) : ℂ) * ((haarF (r + 1)).real
    ((Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)) ∩ (JPSS.badSet S J ∩ inLocSet S L)) : ℂ)

theorem CSof_ne_zero (S : Finset Place) (L J : Place → ℕ) : CSof (r := r) S L J ≠ 0 := by
  set B := (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)) ∩ (JPSS.badSet S J ∩ inLocSet S L)
  have hBo : IsOpen B := isOpen_Kf.inter ((JPSS.isOpen_badSet S J).inter (isOpen_inLocSet S L))
  have hB1 : (1 : GL (Fin (r + 1)) FiniteAdeles) ∈ B :=
    ⟨(Kf (r + 1)).one_mem, JPSS.one_mem_badSet S J, one_mem_inLocSet S L⟩
  have hpos : 0 < haarF (r + 1) B := hBo.measure_pos (haarF (r + 1)) ⟨1, hB1⟩
  have hfin : haarF (r + 1) B < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (Cusp.isCompact_Kf.measure_lt_top)
  have hc : (haarF (r + 1)).real B ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  have hiw : ((iwC (haarB (r + 1)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast iwC_ne_zero (haarB (r + 1))
  exact mul_ne_zero hiw (Complex.ofReal_ne_zero.mpr hc)

theorem hS_of_rloc {N : ℕ} {Φ φ' : AdelicGL (r + 1) → ℂ} (hΦ : WhitOK Φ) (hφ' : WhitOK φ')
    (S : Finset Place) (hSN : ∀ v, pr v < N → v ∈ S) (L J : Place → ℕ)
    (hP : ∀ v ∈ S, RLoc v (L v) (J v) Φ φ') (hKΦ : ∀ v ∉ S, KInv v Φ) (hKφ' : ∀ v ∉ S, KInv v φ')
    (Φs : 𝓢(Euc (r + 1), ℂ)) (σ : ℝ) :
    ∑' a : SPos (r + 1) N, boxT Φ φ' Φs (finSBS S L) σ a.1 =
      CSof (r := r) S L J * iwInt (r + 1) (fun y => psiW Φ φ' Φs (finSBS S L) (y, 1)) σ := by
  let a₁ : SPos (r + 1) N := ⟨⟨fun _ => 1, fun _ => one_pos⟩, fun i p hp _ => by simp⟩
  rw [tsum_eq_single a₁ fun a ha => ?_]
  · rw [boxT_bad hΦ hφ' S hSN L J hP hKΦ hKφ' Φs a₁ σ,
      ite_eq_left_of_eq_true _ _ (eq_true fun i => rfl)]
    rfl
  · rw [boxT_bad hΦ hφ' S hSN L J hP hKΦ hKφ' Φs a σ]
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h1 => ha ?_)
    exact Subtype.ext (Subtype.ext (funext h1))

open Classical in
theorem finMass_finSBS_ne_zero (S : Finset Place) (L : Place → ℕ) :
    Eisenstein.finMass (finSBS (r := r) S L) 1 ≠ 0 := by
  set σ := Eisenstein.Setup.mk' (finSBS (r := r) S L) ((1, 1) : AdelicGL (r + 1))
  show σ.mass ≠ 0
  unfold Eisenstein.Setup.mass
  refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast σ.c₀_pos.ne'))) ?_
  have hco : ∀ ρ, σ.coeff ρ = if condS S L (vecMul (ratToAf fun i => ((ρ i : ℕ) : ℚ) / σ.D₁)
      ((1 : GL (Fin (r + 1)) FiniteAdeles) : Matrix (Fin (r + 1)) (Fin (r + 1)) FiniteAdeles))
      then 1 else 0 := fun ρ => rfl
  simp only [hco]
  rw [Finset.sum_boole]
  refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ?_)
  by_cases hc : σ.c₀ = 1
  · refine ⟨fun _ => ⟨0, σ.K_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hN : NS S L = 1 := Nat.eq_one_of_mul_eq_one_right hc
    have hz : (ratToAf fun i : Fin (r + 1) => (((⟨0, σ.K_pos⟩ : Fin σ.K) : ℕ) : ℚ) / σ.D₁) = 0 := by
      funext i
      simp [ratToAf]
    rw [hz, Matrix.zero_vecMul]
    refine ⟨fun i => zero_mem _, fun v hv j => ?_⟩
    have hL : L v = 0 := by
      have hd : pr v ^ L v ∣ NS S L := Finset.dvd_prod_of_mem (fun w => pr w ^ L w) hv
      rw [hN, Nat.dvd_one, Nat.pow_eq_one] at hd
      exact hd.resolve_left (Fact.out : (pr v).Prime).ne_one
    rw [hL, Pi.zero_apply]
    show ‖eL v 0 - _‖ ≤ _
    rw [map_zero, zero_sub, norm_neg]
    unfold Local.eLast
    split_ifs <;> simp
  · have hK : σ.D₁ < σ.K := by
      have h1 := σ.D₁_pos
      have h2 : 2 ≤ σ.c₀ := by have := σ.c₀_pos; omega
      show σ.D₁ < σ.c₀ * σ.D₁
      nlinarith
    let ρ : Fin (r + 1) → Fin σ.K := fun i => if i = Fin.last r then ⟨σ.D₁, hK⟩ else ⟨0, σ.K_pos⟩
    have hξ : (fun i => ((ρ i : ℕ) : ℚ) / σ.D₁) = eLast (r + 1) := funext fun i => by
      by_cases hi : i = Fin.last r
      · have hD : (σ.D₁ : ℚ) ≠ 0 := by exact_mod_cast σ.D₁_pos.ne'
        simp [ρ, hi, eLast, hD]
      · have hi' : (i : ℕ) ≠ r := fun h => hi (Fin.ext (by simp; omega))
        simp [ρ, hi, eLast, hi']
    refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hξ]
    exact condS_one S L

end Selberg.Automorphic.RS
