module

public import SelbergOrthogonality.Automorphic.RS.JpssGard
public import SelbergOrthogonality.Automorphic.Arch.KirMul

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ComplexConjugate ENNReal

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.JPSS
open Selberg.Automorphic.Arch Selberg.Automorphic.Arch.KirMul

variable {n : ℕ} {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ ψ : AdelicGL n → ℂ} {τ : ℝ}

theorem KirHyp.tr_auto (hK : KirHyp V W φ τ) (hψ : ψ ∈ TrSpan φ) :
    RSGlobal.IsSmoothAuto ψ := by
  induction hψ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, χ, hχ, rfl⟩ := hf
    have hm := archSpan_le hK.mem hK.rep.2.1.2.2 hK.rep.2.1.2.1 hχ
    exact (hK.rep.1 χ hm).toSmoothAuto.rightReal g
  | zero => exact RSGlobal.isSmoothAuto_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact hf.smul a

theorem KirHyp.cusp_words (hK : KirHyp V W φ τ) (hψ : ψ ∈ TrSpan φ) : BoundedCuspWords ψ := by
  have h (w : List (Matrix (Fin n) (Fin n) ℝ)) : lieWord w ψ ∈ TrSpan φ := by
    induction w with
    | nil => exact hψ
    | cons X w ih => exact hK.lieDeriv_mem ih X
  exact ⟨fun w => hK.tr_auto (h w), fun w => (hK.good (h w)).bdd, isCuspForm_trSpan hK hψ⟩

theorem KirHyp.op_mem (hK : KirHyp V W φ τ) (w : Op n) (hψ : ψ ∈ TrSpan φ) :
    w.evalL ψ ∈ TrSpan φ := evalL_mem (fun _ h => hK.lieDeriv_mem h) w hψ

theorem KirHyp.whit_op (hK : KirHyp V W φ τ) (w : Op n) (hψ : ψ ∈ TrSpan φ) :
    (fun y => whit (w.evalL ψ) (y, 1)) = w.evalR fun y => whit ψ (y, 1) := by
  induction w generalizing ψ with
  | lie X => exact whit_lieDeriv (hK.realSmooth hψ) (hK.whitOK hψ) 1 X
  | one => rfl
  | comp a b iha ihb =>
    simp only [Op.evalL, Op.evalR]
    rw [iha (hK.op_mem b hψ), ihb hψ]
  | add a b iha ihb =>
    simp only [Op.evalL, Op.evalR]
    funext y
    rw [whit_add (hK.whitOK (hK.op_mem a hψ)) (hK.whitOK (hK.op_mem b hψ)),
      Pi.add_apply, ← congrFun (iha hψ) y, ← congrFun (ihb hψ) y]
  | smul c a iha =>
    simp only [Op.evalL, Op.evalR]
    funext y
    rw [whit_smul (hK.whitOK (hK.op_mem a hψ)), Pi.smul_apply, ← congrFun (iha hψ) y,
      smul_eq_mul]

theorem j_gs_one (n : ℕ) : gs n (1 : Blk n) ≠ 0 := by
  apply gs_ne_zero
  intro i hi
  have he : (Matrix.of fun a b => (1 : Blk n) (rowsel n i a) (rowsel n i b)) =
      (1 : Matrix (Fin i) (Fin i) ℝ) := by
    ext a b
    simp [Matrix.one_apply, (rowsel_inj (m := n) (k := i) (by omega)).eq_iff]
  unfold Dm minor
  rw [he, Matrix.det_one]
  exact one_ne_zero

theorem j_isM_pow {ε : ℂ} {f : Blk n → ℝ} (hf : IsM ε f) (k : ℕ) :
    IsM ε (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (isM_one (m := n) (ε := ε))
  | succ k ih => simpa [pow_succ] using isM_mul ih hf

theorem j_mults {V W : Submodule ℂ (AdelicGL (n + 2) → ℂ)}
    {φ : AdelicGL (n + 2) → ℂ} (hK : KirHyp V W φ τ)
    (hne : ∃ g : GL (Fin (n + 2)) ℝ, whit φ (g, 1) ≠ 0) (K : ℕ) :
    ∃ ψ ∈ TrSpan φ, ∃ χ ∈ TrSpan φ, whit ψ (1, 1) ≠ 0 ∧
      ∀ h : GL (Fin (n + 1)) ℝ, whit χ (Arch.blkGL (n + 1) 1 h, 1) =
        ((h.val.det : ℂ) ^ K) * whit ψ (Arch.blkGL (n + 1) 1 h, 1) := by
  obtain ⟨g, hg⟩ := hne
  have hφ := mem_trSpan_of_archSpan (self_mem_archSpan φ)
  let f := rightReal g φ
  have hf : f ∈ TrSpan φ := rightReal_mem_trSpan hφ _
  have hf0 : whit f (1, 1) ≠ 0 := by
    have he := congrFun (whit_rightReal (hK.whitOK hφ) g 1) 1
    change whit (rightReal g φ) (1, 1) ≠ 0
    rw [he]
    simpa [rTr] using hg
  let ε : ℂ := -(2 * Real.pi * Complex.I)
  have he : ε ≠ 0 := by simp [ε, Real.pi_ne_zero]
  obtain ⟨hv, -, hw⟩ := isM_gs (m := n) he n le_rfl
  obtain ⟨v, hv'⟩ := j_isM_pow hv K
  have hw' : IsM ε (fun x : Blk n => gs n x * x.det) :=
    isM_congr (hw (rowsel n (n + 1))) (fun x => by rw [minor_full])
  obtain ⟨w, hw''⟩ := j_isM_pow hw' K
  have hs := smooth_whit (hK.realSmooth hf) (hK.whitOK hf) 1
  have hu := whit_Whit (hK.whitOK hf) 1
  refine ⟨v.evalL f, hK.op_mem v hf, w.evalL f, hK.op_mem w hf, ?_, fun h => ?_⟩
  · have e := (congrFun (hK.whit_op v hf) (KirMul.blk 1)).trans (hv' _ hs hu 1)
    simp only [KirMul.blk, map_one, Units.val_one] at e
    rw [e]
    exact mul_ne_zero (by simp [j_gs_one]) hf0
  · rw [congrFun (hK.whit_op w hf) _, congrFun (hK.whit_op v hf) _, hw'' _ hs hu h,
      hv' _ hs hu h]
    push_cast
    ring

variable {m r : ℕ}

theorem j_blk_succ (y : GL (Fin m) ℝ) (r : ℕ) :
    Arch.blkGL m (r + 1) y = Arch.blkGL (m + r) 1 (Arch.blkGL m r y) := by
  change JPSS.blk ℝ m (r + 1) y = JPSS.blk ℝ (m + r) 1 (JPSS.blk ℝ m r y)
  refine Units.ext ?_
  rw [JPSS.coe_blk, JPSS.coe_blk, JPSS.coe_blk]
  ext i j
  by_cases hij : (i : ℕ) < m ∧ (j : ℕ) < m
  · rw [blkM_lt _ hij.1 hij.2, blkM_lt (k := 1) _ (by omega) (by omega),
      blkM_lt (k := r) (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) _ hij.1 hij.2]
  · rw [blkM_ge _ hij]
    by_cases hij' : (i : ℕ) < m + r ∧ (j : ℕ) < m + r
    · erw [blkM_lt (k := 1) _ hij'.1 hij'.2,
        blkM_ge (k := r) (i := ⟨i, hij'.1⟩) (j := ⟨j, hij'.2⟩) _ hij]
      simp only [Matrix.one_apply, Fin.ext_iff]
    · erw [blkM_ge (k := 1) _ hij']

theorem j_blk_zero (y : GL (Fin m) ℝ) : Arch.blkGL m 0 y = y := by
  change JPSS.blk ℝ m 0 y = y
  refine Units.ext ?_
  rw [JPSS.coe_blk]
  ext i j
  exact blkM_lt _ i.2 j.2

theorem j_det (y : GL (Fin m) ℝ) (r : ℕ) : (Arch.blkGL m r y).val.det = y.val.det :=
  JPSS.det_blkM y.val

theorem j_whitM {ε : ℂ} (k : ℕ) {F : GL (Fin (m + k)) ℝ → ℂ}
    (hF : Mackey.WhitM ε F) :
    Mackey.WhitM ε (fun y => F (Arch.blkGL m k y)) := by
  induction k with
  | zero => simpa [j_blk_zero] using hF
  | succ k ih =>
    have h := Mackey.whitM_blk hF 1
    simp only [mul_one] at h
    have e : (fun y => F (Arch.blkGL m (k + 1) y)) = (fun y => F (Mackey.blk (Arch.blkGL m k y))) := funext fun y => congrArg F (j_blk_succ y k)
    rw [e]
    exact ih h

theorem j_char {ε : ℂ} (r : ℕ) (X : Fin (m + 1) → ℝ) :
    ∃ T : GL (Fin (m + 1 + (r + 1))) ℝ, ∀ F : GL (Fin (m + 1 + (r + 1))) ℝ → ℂ,
      Mackey.WhitM ε F → ∀ y : GL (Fin (m + 1)) ℝ,
        F (Arch.blkGL (m + 1) (r + 1) y * T) =
          Complex.exp (ε * ((∑ j, y.val (Fin.last m) j * X j : ℝ) : ℂ)) *
          F (Arch.blkGL (m + 1) (r + 1) y) := by
  induction r with
  | zero =>
    refine ⟨Mackey.uCol X, fun F hF y => ?_⟩
    change F (Mackey.blk y * Mackey.uCol X) = _
    rw [Mackey.blk_mul_uCol, Mackey.whitM_uCol hF, Mackey.lastC_succ]
    rfl
  | succ r ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨Arch.blkGL (m + 1 + (r + 1)) 1 T, fun F hF y => ?_⟩
    have h := Mackey.whitM_blk hF 1
    simp only [mul_one] at h
    erw [j_blk_succ y (r + 1), ← map_mul]
    exact hT _ h y

def jlocal (m k : ℕ) (ψ : AdelicGL (m + k) → ℂ) (y : GL (Fin m) ℝ) : ℂ :=
  whit ψ (Arch.blkGL m k y, 1)

theorem j_mults_pos (hn : 0 < n) {V W : Submodule ℂ (AdelicGL (n + 1) → ℂ)}
    {φ : AdelicGL (n + 1) → ℂ} (hK : KirHyp V W φ τ)
    (hne : ∃ g : GL (Fin (n + 1)) ℝ, whit φ (g, 1) ≠ 0) (K : ℕ) :
    ∃ ψ ∈ TrSpan φ, ∃ χ ∈ TrSpan φ, whit ψ (1, 1) ≠ 0 ∧
      ∀ h : GL (Fin n) ℝ, whit χ (Arch.blkGL n 1 h, 1) =
        ((h.val.det : ℂ) ^ K) * whit ψ (Arch.blkGL n 1 h, 1) := by
  cases n with
  | zero => omega
  | succ a => exact j_mults hK hne K

theorem jlocal_mul {V W : Submodule ℂ (AdelicGL (m + 1 + (r + 1)) → ℂ)}
    {φ : AdelicGL (m + 1 + (r + 1)) → ℂ} (hK : KirHyp V W φ τ)
    (hne : ∃ g : GL (Fin (m + 1 + (r + 1))) ℝ, whit φ (g, 1) ≠ 0) (K : ℕ) :
    ∃ ψ ∈ TrSpan φ, jlocal (m + 1) (r + 1) ψ 1 ≠ 0 ∧
    ∀ (g : GL (Fin (m + 1)) ℝ) (X : Fin (m + 1) → ℝ), ∃ χ ∈ TrSpan φ, ∃ ξ ∈ TrSpan φ,
      (∀ y : GL (Fin (m + 1)) ℝ, jlocal (m + 1) (r + 1) χ y =
        (y.val.det : ℂ) ^ K * (g.val.det : ℂ) ^ K * jlocal (m + 1) (r + 1) ξ y) ∧
      (∀ y : GL (Fin (m + 1)) ℝ, jlocal (m + 1) (r + 1) ξ y =
        Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ j, y.val (Fin.last m) j * X j : ℝ) : ℂ)) *
        jlocal (m + 1) (r + 1) ψ (y * g)) := by
  obtain ⟨ψ, hψ, χ, hχ, h0, he⟩ :=
    j_mults_pos (n := m + 1 + r) (by omega) hK hne K
  refine ⟨ψ, hψ, by simpa [jlocal] using h0, fun g X => ?_⟩
  let G := Arch.blkGL (m + 1) (r + 1) g
  obtain ⟨T, hT⟩ := j_char (ε := -(2 * Real.pi * Complex.I)) r X
  let tr := fun f => rightReal T (rightReal G f)
  have hm : ∀ f ∈ TrSpan φ, tr f ∈ TrSpan φ := fun f hf =>
    rightReal_mem_trSpan (rightReal_mem_trSpan hf _) _
  have ht : ∀ f ∈ TrSpan φ, ∀ y : GL (Fin (m + 1)) ℝ, jlocal (m + 1) (r + 1) (tr f) y =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ j, y.val (Fin.last m) j * X j : ℝ) : ℂ)) *
        jlocal (m + 1) (r + 1) f (y * g) := by
    intro f hf y
    have hf' := rightReal_mem_trSpan hf G
    unfold jlocal tr
    rw [congrFun (whit_rightReal (hK.whitOK hf') T 1) _]
    change whit (rightReal G f) (Arch.blkGL _ _ y * T, 1) = _
    rw [hT _ (Mackey.whitM_of_whit (whit_Whit (hK.whitOK hf') 1)) y]
    rw [congrFun (whit_rightReal (hK.whitOK hf) G 1) _, map_mul]
    rfl
  refine ⟨tr χ, hm χ hχ, tr ψ, hm ψ hψ, fun y => ?_, ht ψ hψ⟩
  rw [ht χ hχ, ht ψ hψ]
  unfold jlocal
  rw [j_blk_succ (y * g) r, he, j_det, Units.val_mul, Matrix.det_mul, Complex.ofReal_mul, mul_pow]
  ring

end Selberg.Automorphic.RS
