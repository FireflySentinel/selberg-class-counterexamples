module

public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.Arch.JPSSDefs
public import SelbergOrthogonality.Automorphic.Arch.CasK
public import SelbergOrthogonality.Automorphic.Arch.ArchUnfold

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Arch.KirMul

open Selberg.Automorphic.Arch

section Conj

variable {r : ℕ}

def sdiag (N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : ℝ := ∑ l : Fin r, N l.castSucc l.succ

theorem R_conj {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (hW : Whit ε V)
    (g : GL (Fin (r + 1)) ℝ) {X N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hN : StrictUpper N)
    (hNX : N * (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * X) :
    R X V g = (ε * (sdiag N : ℂ)) * V g := by
  have hd : DifferentiableAt ℝ (ext V) (toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) :=
    (hV.contDiffAt (isOpen_unitSet.mem_nhds (toMat_mem _))).differentiableAt (by simp)
  rw [R_eq hV, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  set S : ℂ := (sdiag N : ℂ) with hS
  have hline : ∀ s : ℝ, ext V (toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) +
      s • toMat ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * X)) =
      Complex.exp (ε * ((s : ℂ) * S)) * V g := by
    intro s
    have hsN : StrictUpper (s • N) := fun a b h => by simp [hN a b h]
    have hu := isUnit_one_add hsN
    have heq : toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) +
        s • toMat ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * X) =
        toMat ((hu.unit * g : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
      have hm : (1 + s • N) * (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
          (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) +
            s • ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * X) := by
        rw [add_mul, one_mul, smul_mul_assoc, hNX]
      funext a b
      have := congrFun (congrFun hm a) b
      simp only [Matrix.add_apply, Matrix.smul_apply] at this
      simp only [toMat, Pi.add_apply, Pi.smul_apply, Units.val_mul, IsUnit.unit_spec]
      exact this.symm
    have hun : IsUnipR ((hu.unit : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
      rw [IsUnit.unit_spec]
      exact isUnipR_one_add hsN
    rw [heq, ext_toMat, hW _ _ hun, IsUnit.unit_spec, psiR_one_add]
    congr 3
    rw [hS, sdiag, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  simp only [hline]
  have h1 : HasDerivAt (fun s : ℝ => ε * ((s : ℂ) * S)) (ε * S) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const S).const_mul ε
    simpa using this
  have h2 := (h1.cexp).mul_const (V g)
  simpa using h2.deriv

end Conj

inductive Op (n : ℕ) : Type where
  | lie : Matrix (Fin n) (Fin n) ℝ → Op n
  | one : Op n
  | comp : Op n → Op n → Op n
  | add : Op n → Op n → Op n
  | smul : ℂ → Op n → Op n

namespace Op

variable {n : ℕ}

def evalR : Op n → (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ
  | lie X, V => R X V
  | one, V => V
  | comp a b, V => evalR a (evalR b V)
  | add a b, V => evalR a V + evalR b V
  | smul c a, V => c • evalR a V

def evalL : Op n → (AdelicGL n → ℂ) → AdelicGL n → ℂ
  | lie X, φ => lieDeriv X φ
  | one, φ => φ
  | comp a b, φ => evalL a (evalL b φ)
  | add a b, φ => evalL a φ + evalL b φ
  | smul c a, φ => c • evalL a φ

end Op

section Closure

variable {n : ℕ}

theorem ext_add' (a b : GL (Fin n) ℝ → ℂ) : ext (a + b) = ext a + ext b := by
  funext M
  simp only [ext, Pi.add_apply]
  split_ifs <;> simp

theorem ext_smul' (c : ℂ) (a : GL (Fin n) ℝ → ℂ) : ext (c • a) = c • ext a := by
  funext M
  simp only [ext, Pi.smul_apply]
  split_ifs <;> simp

theorem smooth_add' {a b : GL (Fin n) ℝ → ℂ} (ha : Smooth a) (hb : Smooth b) : Smooth (a + b) := by
  unfold Smooth
  rw [ext_add']
  exact ha.add hb

theorem smooth_smul' (c : ℂ) {a : GL (Fin n) ℝ → ℂ} (ha : Smooth a) : Smooth (c • a) := by
  unfold Smooth
  rw [ext_smul']
  exact ha.const_smul c

theorem smooth_evalR (w : Op n) {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) : Smooth (w.evalR V) := by
  induction w generalizing V with
  | lie X => exact smooth_R hV X
  | one => exact hV
  | comp a b iha ihb => exact iha (ihb hV)
  | add a b iha ihb => exact smooth_add' (iha hV) (ihb hV)
  | smul c a iha => exact smooth_smul' c (iha hV)

end Closure

section WhitClosure

variable {r : ℕ}

theorem whit_add' {ε : ℂ} {a b : GL (Fin (r + 1)) ℝ → ℂ} (ha : Whit ε a) (hb : Whit ε b) :
    Whit ε (a + b) := fun u g hu => by
  simp only [Pi.add_apply, ha u g hu, hb u g hu]
  ring

theorem whit_smul' {ε : ℂ} (c : ℂ) {a : GL (Fin (r + 1)) ℝ → ℂ} (ha : Whit ε a) :
    Whit ε (c • a) := fun u g hu => by
  simp only [Pi.smul_apply, smul_eq_mul, ha u g hu]
  ring

theorem whit_evalR (w : Op (r + 1)) {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Whit ε V) :
    Whit ε (w.evalR V) := by
  induction w generalizing V with
  | lie X => exact whit_R hV X
  | one => exact hV
  | comp a b iha ihb => exact iha (ihb hV)
  | add a b iha ihb => exact whit_add' (iha hV) (ihb hV)
  | smul c a iha => exact whit_smul' c (iha hV)

end WhitClosure

section Global

variable {n : ℕ} {V : Submodule ℂ (AdelicGL n → ℂ)}

theorem evalL_mem (hL : ∀ ψ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X ψ ∈ V)
    (w : Op n) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ V) : w.evalL ψ ∈ V := by
  induction w generalizing ψ with
  | lie X => exact hL ψ hψ X
  | one => exact hψ
  | comp a b iha ihb => exact iha (ihb hψ)
  | add a b iha ihb => exact V.add_mem (iha hψ) (ihb hψ)
  | smul c a iha => exact V.smul_mem c (iha hψ)

end Global

section Mult

variable {m : ℕ}

abbrev Blk (m : ℕ) := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ

abbrev blk (h : GL (Fin (m + 1)) ℝ) : GL (Fin (m + 1 + 1)) ℝ := blkGL (m + 1) 1 h

theorem blk_cs_cs (h : GL (Fin (m + 1)) ℝ) (a b : Fin (m + 1)) :
    (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) a.castSucc b.castSucc =
      (h : Blk m) a b :=
  blk_cc (k := 1) (h : Blk m) a b

theorem blk_cs_last (h : GL (Fin (m + 1)) ℝ) (a : Fin (m + 1)) :
    (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) a.castSucc (Fin.last (m + 1)) = 0 :=
  blk_cn (k := 1) (h : Blk m) a 0

theorem blk_last_cs (h : GL (Fin (m + 1)) ℝ) (b : Fin (m + 1)) :
    (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) (Fin.last (m + 1)) b.castSucc = 0 :=
  blk_nc (k := 1) (h : Blk m) 0 b

theorem blk_last_last (h : GL (Fin (m + 1)) ℝ) :
    (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 :=
  (blk_nn (k := 1) (h : Blk m) 0 0).trans (by simp)

def Mult (ε : ℂ) (f : Blk m → ℝ) (w : Op (m + 1 + 1)) : Prop :=
  ∀ V : GL (Fin (m + 1 + 1)) ℝ → ℂ, Smooth V → Whit ε V → ∀ h : GL (Fin (m + 1)) ℝ,
    w.evalR V (blk h) = (f h : ℂ) * V (blk h)

def IsM (ε : ℂ) (f : Blk m → ℝ) : Prop := ∃ w, Mult ε f w

def Act (ε : ℂ) (F : (GL (Fin (m + 1 + 1)) ℝ → ℂ) → GL (Fin (m + 1)) ℝ → ℂ) : Prop :=
  ∃ w : Op (m + 1 + 1), ∀ V : GL (Fin (m + 1 + 1)) ℝ → ℂ, Smooth V → Whit ε V →
    ∀ h : GL (Fin (m + 1)) ℝ, w.evalR V (blk h) = F V h

variable {ε : ℂ}

theorem isM_one : IsM ε (fun _ : Blk m => 1) :=
  ⟨Op.one, fun V _ _ h => by simp [Op.evalR]⟩

theorem isM_mul {f g : Blk m → ℝ} (hf : IsM ε f) (hg : IsM ε g) : IsM ε (fun x => f x * g x) := by
  obtain ⟨wf, hwf⟩ := hf
  obtain ⟨wg, hwg⟩ := hg
  refine ⟨Op.comp wf wg, fun V hV hW h => ?_⟩
  simp only [Op.evalR]
  rw [hwf _ (smooth_evalR wg hV) (whit_evalR wg hW) h, hwg V hV hW h]
  push_cast
  ring

theorem isM_add {f g : Blk m → ℝ} (hf : IsM ε f) (hg : IsM ε g) : IsM ε (fun x => f x + g x) := by
  obtain ⟨wf, hwf⟩ := hf
  obtain ⟨wg, hwg⟩ := hg
  refine ⟨Op.add wf wg, fun V hV hW h => ?_⟩
  simp only [Op.evalR, Pi.add_apply]
  rw [hwf V hV hW h, hwg V hV hW h]
  push_cast
  ring

theorem isM_smul (c : ℝ) {f : Blk m → ℝ} (hf : IsM ε f) : IsM ε (fun x => c * f x) := by
  obtain ⟨wf, hwf⟩ := hf
  refine ⟨Op.smul (c : ℂ) wf, fun V hV hW h => ?_⟩
  simp only [Op.evalR, Pi.smul_apply, smul_eq_mul]
  rw [hwf V hV hW h]
  push_cast
  ring

theorem isM_const (c : ℝ) : IsM ε (fun _ : Blk m => c) := by
  have := isM_smul (ε := ε) c (isM_one (m := m))
  simpa using this

theorem isM_sum {ι : Type*} (s : Finset ι) {f : ι → Blk m → ℝ} (hf : ∀ i ∈ s, IsM ε (f i)) :
    IsM ε (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isM_const (m := m) (ε := ε) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isM_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isM_congr {f g : Blk m → ℝ} (hf : IsM ε f) (hfg : ∀ x, f x = g x) : IsM ε g := by
  have : f = g := funext hfg
  rwa [← this]

theorem act_lie {f : Blk m → ℝ} (hf : IsM ε f) (X : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) :
    Act ε (fun V h => (f h : ℂ) * R X V (blk h)) := by
  obtain ⟨wf, hwf⟩ := hf
  exact ⟨Op.comp wf (Op.lie X), fun V hV hW h => hwf _ (smooth_R hV X) (whit_R hW X) h⟩

theorem act_add {F G : (GL (Fin (m + 1 + 1)) ℝ → ℂ) → GL (Fin (m + 1)) ℝ → ℂ}
    (hF : Act ε F) (hG : Act ε G) : Act ε (fun V h => F V h + G V h) := by
  obtain ⟨wf, hwf⟩ := hF
  obtain ⟨wg, hwg⟩ := hG
  exact ⟨Op.add wf wg, fun V hV hW h => by
    simp only [Op.evalR, Pi.add_apply]
    rw [hwf V hV hW h, hwg V hV hW h]⟩

theorem act_sum {ι : Type*} (s : Finset ι)
    {F : ι → (GL (Fin (m + 1 + 1)) ℝ → ℂ) → GL (Fin (m + 1)) ℝ → ℂ}
    (hF : ∀ i ∈ s, Act ε (F i)) : Act ε (fun V h => ∑ i ∈ s, F i V h) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Op.smul 0 Op.one, fun V _ _ h => by simp [Op.evalR]⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact act_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem R_sum_single {n : ℕ} {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V)
    (c : Fin n → Fin n → ℝ) (g : GL (Fin n) ℝ) :
    R (Matrix.of c) V g = ∑ a, ∑ b, (c a b : ℂ) * R (Matrix.single a b 1) V g := by
  have hX : (Matrix.of c : Matrix (Fin n) (Fin n) ℝ) =
      ∑ a, ∑ b, c a b • Matrix.single a b (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of c)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.of_apply]
  have hlin : ∀ (s : Finset (Fin n)) (Y : Fin n → Matrix (Fin n) (Fin n) ℝ),
      R (∑ a ∈ s, Y a) V = ∑ a ∈ s, R (Y a) V := by
    intro s Y
    classical
    induction s using Finset.induction_on with
    | empty => simpa using R_zero_mat hV
    | insert a s ha ih => rw [Finset.sum_insert ha, R_add hV, ih, Finset.sum_insert ha]
  rw [hX, hlin, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hlin, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [R_smul hV, Pi.smul_apply, Complex.real_smul]

theorem isM_conj (hε : ε ≠ 0) (coef : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Blk m → ℝ)
    (hcoef : ∀ a b, IsM ε (coef a b))
    (N : Blk m → Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)
    (hN : ∀ h : GL (Fin (m + 1)) ℝ, StrictUpper (N h))
    (hNX : ∀ h : GL (Fin (m + 1)) ℝ,
      N h * (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
        (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) * Matrix.of fun a b => coef a b h) :
    IsM ε (fun x => sdiag (N x)) := by
  have hA : Act ε (fun V h => ∑ a, ∑ b, (coef a b h : ℂ) * R (Matrix.single a b 1) V (blk h)) :=
    act_sum _ fun a _ => act_sum _ fun b _ => act_lie (hcoef a b) _
  obtain ⟨w, hw⟩ := hA
  refine ⟨Op.smul ε⁻¹ w, fun V hV hW h => ?_⟩
  simp only [Op.evalR, Pi.smul_apply, smul_eq_mul]
  rw [hw V hV hW h]
  dsimp only
  rw [← R_sum_single hV (fun a b => coef a b h), R_conj hV hW (blk h) (hN h) (hNX h)]
  field_simp

theorem isM_last (hε : ε ≠ 0) (b : Fin (m + 1)) :
    IsM ε (fun x : Blk m => x (Fin.last m) b) := by
  set E : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
    Matrix.single b.castSucc (Fin.last (m + 1)) 1 with hE
  refine ⟨Op.smul ε⁻¹ (Op.lie E), fun V hV hW h => ?_⟩
  set g : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
    ((blk h : GL (Fin (m + 1 + 1)) ℝ) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) with hg
  have hEg : E * g = E := by
    ext i j
    simp only [hE, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single (Fin.last (m + 1))]
    · by_cases hi : b.castSucc = i
      · subst hi
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [hg, blk_last_last]
        · simp [hg, blk_last_cs, (Fin.castSucc_lt_last j').ne']
      · simp [hi]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have hN : StrictUpper (g * E) := by
    intro a c hca
    simp only [hE, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b.castSucc]
    · by_cases hc : Fin.last (m + 1) = c
      · subst hc
        have ha : a = Fin.last (m + 1) := le_antisymm (Fin.le_last a) hca
        subst ha
        simp [hg, blk_last_cs]
      · simp [hc]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have hNX : (g * E) * g = g * E := by rw [Matrix.mul_assoc, hEg]
  simp only [Op.evalR, Pi.smul_apply, smul_eq_mul]
  rw [R_conj hV hW (blk h) hN hNX]
  have hsd : sdiag (g * E) = (h : Blk m) (Fin.last m) b := by
    unfold sdiag
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp only [hE, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single b.castSucc]
      · simp only [Fin.succ_last, and_self, ite_true, mul_one, hg]
        exact blk_cs_cs h (Fin.last m) b
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · intro l _ hl
      simp only [hE, Matrix.mul_apply, Matrix.single_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : l.succ ≠ Fin.last (m + 1) := by
        intro h'
        exact hl (Fin.succ_inj.mp (h'.trans (Fin.succ_last m).symm))
      simp [Ne.symm this]
    · simp
  rw [hsd]
  field_simp

end Mult

section Ext0

variable {m : ℕ}

def ext0 (M : Blk m) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ := fun A B =>
  if hA : (A : ℕ) < m + 1 then if hB : (B : ℕ) < m + 1 then M ⟨A, hA⟩ ⟨B, hB⟩ else 0 else 0

theorem ext0_cs_cs (M : Blk m) (a b : Fin (m + 1)) : ext0 M a.castSucc b.castSucc = M a b := by
  simp [ext0, Fin.is_le]

theorem ext0_last_left (M : Blk m) (B : Fin (m + 1 + 1)) : ext0 M (Fin.last (m + 1)) B = 0 := by
  simp [ext0]

theorem ext0_last_right (M : Blk m) (A : Fin (m + 1 + 1)) : ext0 M A (Fin.last (m + 1)) = 0 := by
  simp [ext0]

theorem ext0_mul_blk (M : Blk m) (h : GL (Fin (m + 1)) ℝ) :
    ext0 M * (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) = ext0 (M * (h : Blk m)) := by
  ext A B
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, ext0_last_right, zero_mul, add_zero]
  refine Fin.lastCases ?_ (fun a => ?_) A
  · simp [ext0_last_left]
  · refine Fin.lastCases ?_ (fun b => ?_) B
    · simp [blk_cs_last, ext0_last_right]
    · simp only [ext0_cs_cs, blk_cs_cs, Matrix.mul_apply]

theorem blk_mul_ext0 (M : Blk m) (h : GL (Fin (m + 1)) ℝ) :
    (blk h : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) * ext0 M = ext0 ((h : Blk m) * M) := by
  ext A B
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, ext0_last_left, mul_zero, add_zero]
  refine Fin.lastCases ?_ (fun a => ?_) B
  · simp [ext0_last_right]
  · refine Fin.lastCases ?_ (fun b => ?_) A
    · simp [blk_last_cs, ext0_last_left]
    · simp only [ext0_cs_cs, blk_cs_cs, Matrix.mul_apply]

theorem strictUpper_ext0 {M : Blk m} (hM : ∀ a b : Fin (m + 1), b ≤ a → M a b = 0) :
    StrictUpper (ext0 M) := by
  intro A B
  induction A using Fin.lastCases with
  | last => exact fun _ => ext0_last_left M B
  | cast a =>
    induction B using Fin.lastCases with
    | last => exact fun _ => ext0_last_right M _
    | cast b =>
      intro hBA
      rw [ext0_cs_cs]
      exact hM a b (Fin.castSucc_le_castSucc_iff.mp hBA)

theorem sdiag_ext0 (M : Blk m) : sdiag (ext0 M) = sdiag M := by
  unfold sdiag
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, ext0_last_right, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.succ_castSucc, ext0_cs_cs]

theorem isM_ext0 {ε : ℂ} {X : Blk m → Blk m} (hX : ∀ a b, IsM ε (fun x => X x a b)) (A B : Fin (m + 1 + 1)) :
    IsM ε (fun x => ext0 (X x) A B) := by
  refine Fin.lastCases ?_ (fun a => ?_) A
  · exact isM_congr (isM_const 0) fun x => (ext0_last_left _ _).symm
  · refine Fin.lastCases ?_ (fun b => ?_) B
    · exact isM_congr (isM_const 0) fun x => (ext0_last_right _ _).symm
    · exact isM_congr (hX a b) fun x => (ext0_cs_cs _ _ _).symm

theorem isM_conj0 {ε : ℂ} (hε : ε ≠ 0) (X N : Blk m → Blk m) (hX : ∀ a b, IsM ε (fun x => X x a b))
    (hN : ∀ x a b, b ≤ a → N x a b = 0) (hNX : ∀ x, N x * x = x * X x) :
    IsM ε (fun x => sdiag (N x)) := by
  have := isM_conj hε (fun A B x => ext0 (X x) A B) (fun A B => isM_ext0 hX A B)
    (fun x => ext0 (N x)) (fun h => strictUpper_ext0 (hN h))
    (fun h => by
      rw [ext0_mul_blk, show (Matrix.of fun A B => ext0 (X (h : Blk m)) A B) = ext0 (X (h : Blk m)) from
        rfl, blk_mul_ext0, hNX])
  exact isM_congr this fun x => sdiag_ext0 _

end Ext0

section Minor

variable {m : ℕ}

def rowsel (m k : ℕ) (i : Fin k) : Fin (m + 1) := ⟨min (m + 1 - k + i) m, by omega⟩

theorem rowsel_val {k : ℕ} (hk : k ≤ m + 1) (i : Fin k) :
    (rowsel m k i : ℕ) = m + 1 - k + i := by
  simp only [rowsel]
  omega

theorem rowsel_succ {k : ℕ} (hk : k + 1 ≤ m + 1) (i : Fin k) :
    rowsel m (k + 1) i.succ = rowsel m k i := by
  apply Fin.ext
  rw [rowsel_val hk, rowsel_val (by omega)]
  simp only [Fin.val_succ]
  omega

theorem rowsel_zero_val {k : ℕ} (hk : k + 1 ≤ m + 1) : (rowsel m (k + 1) 0 : ℕ) = m - k := by
  rw [rowsel_val hk]
  simp only [Fin.val_zero]
  omega

theorem rowsel_inj {k : ℕ} (hk : k ≤ m + 1) : Function.Injective (rowsel m k) := fun i j h => by
  have := congrArg Fin.val h
  rw [rowsel_val hk, rowsel_val hk] at this
  exact Fin.ext (by omega)

theorem exists_rowsel {k : ℕ} (hk : k ≤ m + 1) (ρ : Fin (m + 1)) (hρ : m + 1 - k ≤ ρ) :
    ∃ i, rowsel m k i = ρ :=
  ⟨⟨ρ - (m + 1 - k), by omega⟩, Fin.ext (by rw [rowsel_val hk]; simp only; omega)⟩

theorem le_rowsel {k : ℕ} (hk : k ≤ m + 1) (i : Fin k) : m + 1 - k ≤ (rowsel m k i : ℕ) := by
  rw [rowsel_val hk]
  omega

def minor (k : ℕ) (c : Fin k → Fin (m + 1)) (x : Blk m) : ℝ :=
  (Matrix.of fun i j => x (rowsel m k i) (c j)).det

def topDet {k : ℕ} (a : Fin (m + 1)) (c : Fin (k + 1) → Fin (m + 1)) (x : Blk m) : ℝ :=
  (Matrix.of fun i j => x ((Fin.cons a (rowsel m k) : Fin (k + 1) → Fin (m + 1)) i) (c j)).det

theorem topDet_eq {k : ℕ} (a : Fin (m + 1)) (c : Fin (k + 1) → Fin (m + 1)) (x : Blk m) :
    topDet a c x = ∑ t : Fin (k + 1), (-1) ^ (t : ℕ) * x a (c t) * minor k (c ∘ t.succAbove) x := by
  unfold topDet minor
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2

theorem topDet_rowsel {k : ℕ} (c : Fin (k + 1) → Fin (m + 1)) (x : Blk m)
    (i : Fin k) : topDet (rowsel m k i) c x = 0 := by
  unfold topDet
  refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
  funext j
  simp

theorem topDet_top {k : ℕ} (hk : k + 1 ≤ m + 1) (c : Fin (k + 1) → Fin (m + 1)) (x : Blk m) :
    topDet (rowsel m (k + 1) 0) c x = minor (k + 1) c x := by
  unfold topDet minor
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp [rowsel_succ hk]

def colMinor {k : ℕ} (s : Fin k → Fin (m + 1)) (x : Blk m) (i : Fin (k + 1)) : ℝ :=
  (Matrix.of fun a b => x (rowsel m (k + 1) (i.succAbove a)) (s b)).det

theorem minor_cons {k : ℕ} (b : Fin (m + 1)) (s : Fin k → Fin (m + 1)) (x : Blk m) :
    minor (k + 1) (Fin.cons b s) x =
      ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (rowsel m (k + 1) i) b * colMinor s x i := by
  unfold minor colMinor
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2

theorem colMinor_zero {k : ℕ} (hk : k + 1 ≤ m + 1) (s : Fin k → Fin (m + 1)) (x : Blk m) :
    colMinor s x 0 = minor k s x := by
  unfold colMinor minor
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  simp [rowsel_succ hk]

end Minor

section Layer

variable {m : ℕ}

def zv {k : ℕ} (c : Fin (k + 2) → Fin (m + 1)) (x : Blk m) (a : Fin (m + 1)) : ℝ :=
  ∑ t : Fin (k + 2), if c t = a then (-1) ^ (t : ℕ) * minor (k + 1) (c ∘ t.succAbove) x else 0

def yv {k : ℕ} (s : Fin k → Fin (m + 1)) (x : Blk m) (ρ : Fin (m + 1)) : ℝ :=
  ∑ i : Fin (k + 1), if rowsel m (k + 1) i = ρ then (-1) ^ (i : ℕ) * colMinor s x i else 0

theorem mulVec_zv {k : ℕ} (c : Fin (k + 2) → Fin (m + 1)) (x : Blk m) (a : Fin (m + 1)) :
    (x *ᵥ zv c x) a = topDet (k := k + 1) a c x := by
  rw [topDet_eq]
  simp only [Matrix.mulVec, dotProduct, zv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (c t)]
  · rw [ite_eq_left rfl]
    ring
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), mul_zero]
  · simp

theorem vecMul_yv {k : ℕ} (s : Fin k → Fin (m + 1)) (x : Blk m) (b : Fin (m + 1)) :
    (yv s x ᵥ* x) b = minor (k + 1) (Fin.cons b s) x := by
  rw [minor_cons]
  simp only [Matrix.vecMul, dotProduct, yv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (rowsel m (k + 1) i)]
  · rw [ite_eq_left rfl]
    ring
  · intro ρ _ hρ
    rw [ite_eq_right (Ne.symm hρ), zero_mul]
  · simp

theorem yv_eq_zero {k : ℕ} (s : Fin k → Fin (m + 1)) (x : Blk m) (ρ : Fin (m + 1))
    (hρ : ∀ i, rowsel m (k + 1) i ≠ ρ) : yv s x ρ = 0 := by
  unfold yv
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (hρ i)

theorem yv_top {k : ℕ} (hk : k + 1 ≤ m + 1) (s : Fin k → Fin (m + 1)) (x : Blk m) :
    yv s x (rowsel m (k + 1) 0) = minor k s x := by
  unfold yv
  rw [Finset.sum_eq_single 0]
  · simp [colMinor_zero hk]
  · intro i _ hi
    rw [ite_eq_right fun h => hi (rowsel_inj hk h)]
  · simp

theorem isM_layer {ε : ℂ} (hε : ε ≠ 0) {k : ℕ} (hk : k + 1 ≤ m) (g : Blk m → ℝ)
    (hg : ∀ d : Fin (k + 1) → Fin (m + 1), IsM ε (fun x => g x * minor (k + 1) d x))
    (s : Fin k → Fin (m + 1)) (c : Fin (k + 2) → Fin (m + 1)) :
    IsM ε (fun x => g x ^ 2 * minor k s x * minor (k + 2) c x) := by
  set X : Blk m → Blk m := fun x => (g x) ^ 2 • vecMulVec (zv c x) (fun b => minor (k + 1) (Fin.cons b s) x)
    with hXdef
  set N : Blk m → Blk m := fun x => (g x) ^ 2 • vecMulVec (x *ᵥ zv c x) (yv s x) with hNdef
  have hgz : ∀ a, IsM ε (fun x => g x * zv c x a) := by
    intro a
    have : IsM ε (fun x => ∑ t : Fin (k + 2),
        if c t = a then (-1) ^ (t : ℕ) * (g x * minor (k + 1) (c ∘ t.succAbove) x) else 0) := by
      refine isM_sum _ fun t _ => ?_
      by_cases ht : c t = a
      · simp only [ht, ite_true]
        exact isM_smul _ (hg _)
      · simp only [ht, ite_false]
        exact isM_const 0
    refine isM_congr this fun x => ?_
    simp only [zv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hX : ∀ a b, IsM ε (fun x => X x a b) := by
    intro a b
    refine isM_congr (isM_mul (hgz a) (hg (Fin.cons b s))) fun x => ?_
    simp only [hXdef, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  have hNX : ∀ x, N x * x = x * X x := by
    intro x
    simp only [hNdef, hXdef, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec]
    congr 2
    funext b
    exact vecMul_yv s x b
  have hN : ∀ x a b, b ≤ a → N x a b = 0 := by
    intro x a b hba
    simp only [hNdef, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    by_cases hy : ∃ i, rowsel m (k + 1) i = b
    · obtain ⟨i, hi⟩ := hy
      have hb := le_rowsel (by omega : k + 1 ≤ m + 1) i
      rw [hi] at hb
      obtain ⟨i', hi'⟩ := exists_rowsel (by omega : k + 1 ≤ m + 1) a (by
        have : (b : ℕ) ≤ a := hba
        omega)
      rw [mulVec_zv, ← hi', topDet_rowsel]
      ring
    · push Not at hy
      rw [yv_eq_zero s x b hy]
      ring
  have hmain := isM_conj0 hε X N hX hN hNX
  refine isM_congr hmain fun x => ?_
  have hk1 : k + 1 ≤ m + 1 := by omega
  have hk2 : k + 1 + 1 ≤ m + 1 := by omega
  set l₀ : Fin m := ⟨m - k - 1, by omega⟩ with hl₀
  have hcs : l₀.castSucc = rowsel m (k + 1 + 1) 0 := Fin.ext (by
    rw [rowsel_zero_val hk2]
    simp [hl₀]
    omega)
  have hsc : l₀.succ = rowsel m (k + 1) 0 := Fin.ext (by
    rw [rowsel_zero_val hk1]
    simp [hl₀]
    omega)
  unfold sdiag
  rw [Finset.sum_eq_single l₀]
  · simp only [hNdef, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [mulVec_zv, hcs, topDet_top hk2, hsc, yv_top hk1]
    ring
  · intro l _ hl
    simp only [hNdef, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne (fun h : (l : ℕ) = m - k - 1 => hl (Fin.ext h)) with hlt | hgt
    · rw [yv_eq_zero s x l.succ fun i hi => by
        have := le_rowsel hk1 i
        rw [hi, Fin.val_succ] at this
        omega]
      ring
    · obtain ⟨i', hi'⟩ := exists_rowsel hk1 l.castSucc (by simp; omega)
      rw [mulVec_zv, ← hi', topDet_rowsel]
      ring
  · simp

end Layer

section Final

variable {m : ℕ}

def Dm (j : ℕ) (x : Blk m) : ℝ := minor j (rowsel m j) x

def gs : ℕ → Blk m → ℝ
  | 0 => fun _ => 1
  | j + 1 => fun x => gs j x ^ 2 * Dm j x

theorem rowsel_one_zero : rowsel m 1 0 = Fin.last m := Fin.ext (by
  rw [rowsel_val (by omega)]
  simp)

theorem rowsel_full (i : Fin (m + 1)) : rowsel m (m + 1) i = i := Fin.ext (by
  rw [rowsel_val le_rfl]
  omega)

theorem minor_one (c : Fin 1 → Fin (m + 1)) (x : Blk m) : minor 1 c x = x (Fin.last m) (c 0) := by
  unfold minor
  rw [Matrix.det_fin_one, Matrix.of_apply, rowsel_one_zero]

theorem Dm_zero (x : Blk m) : Dm 0 x = 1 := by
  unfold Dm minor
  exact Matrix.det_isEmpty

theorem minor_full (x : Blk m) : minor (m + 1) (rowsel m (m + 1)) x = x.det := by
  unfold minor
  congr 1
  ext i j
  simp [rowsel_full]

theorem isM_gs {ε : ℂ} (hε : ε ≠ 0) : ∀ j, j ≤ m →
    IsM ε (gs (m := m) j) ∧ IsM ε (fun x : Blk m => gs j x * Dm j x) ∧
      ∀ c : Fin (j + 1) → Fin (m + 1), IsM ε (fun x => gs j x * minor (j + 1) c x)
  | 0, _ => by
    refine ⟨isM_one, isM_congr isM_one fun x => by simp [gs, Dm_zero], fun c => ?_⟩
    exact isM_congr (isM_last hε (c 0)) fun x => by simp [gs, minor_one]
  | j + 1, hj => by
    obtain ⟨h1, h2, h3⟩ := isM_gs hε j (by omega)
    refine ⟨isM_congr (isM_mul h1 h2) fun x => by simp [gs]; ring, ?_, fun c => ?_⟩
    · exact isM_congr (isM_mul h2 (h3 (rowsel m (j + 1)))) fun x => by simp [gs, Dm]; ring
    · exact isM_congr (isM_layer hε (by omega) (gs j) h3 (rowsel m j) c) fun x => by
        simp [gs, Dm]

theorem gs_ne_zero (x : Blk m) : ∀ j, (∀ i < j, Dm i x ≠ 0) → gs j x ≠ 0
  | 0, _ => by simp [gs]
  | j + 1, h => by
    simp only [gs]
    exact mul_ne_zero (pow_ne_zero 2 (gs_ne_zero x j fun i hi => h i (by omega))) (h j (by omega))

theorem Dm_add_smul {j : ℕ} (hj : j ≤ m + 1) (x : Blk m) (t : ℝ) :
    Dm j (x + t • (1 : Blk m)) =
      (Matrix.charpoly (-(Matrix.of fun a b => x (rowsel m j a) (rowsel m j b)))).eval t := by
  rw [Matrix.eval_charpoly]
  unfold Dm minor
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    (rowsel_inj hj).eq_iff, Matrix.sub_apply, Matrix.neg_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

theorem finite_gs_zero (j : ℕ) (hj : j ≤ m + 1) (x : Blk m) :
    {t : ℝ | gs j (x + t • (1 : Blk m)) = 0}.Finite := by
  set P : Polynomial ℝ := ∏ i ∈ Finset.range j,
    Matrix.charpoly (-(Matrix.of fun a b => x (rowsel m i a) (rowsel m i b))) with hP
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Matrix.charpoly_monic _
  refine (Polynomial.finite_setOfPred_isRoot hPm.ne_zero).subset fun t ht => ?_
  by_contra hroot
  refine gs_ne_zero _ j (fun i hi => ?_) ht
  rw [Dm_add_smul (by omega)]
  intro h0
  apply hroot
  show P.IsRoot t
  rw [Polynomial.IsRoot, hP, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0

theorem exists_mult {ε : ℂ} (hε : ε ≠ 0) : ∃ (mp : Blk m → ℝ) (w w' : Op (m + 1 + 1)),
    Mult ε (fun x => x.det * mp x) w ∧ Mult ε mp w' ∧
      ∀ x : Blk m, {t : ℝ | mp (x + t • (1 : Blk m)) = 0}.Finite := by
  obtain ⟨h1, -, h3⟩ := isM_gs (m := m) hε m le_rfl
  obtain ⟨w, hw⟩ := isM_congr (h3 (rowsel m (m + 1))) fun x => by rw [minor_full, mul_comm]
  obtain ⟨w', hw'⟩ := h1
  exact ⟨gs m, w, w', hw, hw', finite_gs_zero m (by omega)⟩

end Final

section Ad

variable {n : ℕ}

def ad (u : GL (Fin n) ℝ) : Op n → Op n
  | Op.lie X => Op.lie ((u : Matrix (Fin n) (Fin n) ℝ) * X * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
  | Op.one => Op.one
  | Op.comp a b => Op.comp (ad u a) (ad u b)
  | Op.add a b => Op.add (ad u a) (ad u b)
  | Op.smul c a => Op.smul c (ad u a)

theorem ad_one (w : Op n) : ad 1 w = w := by
  induction w with
  | lie X => simp [ad]
  | one => rfl
  | comp a b iha ihb => simp only [ad, iha, ihb]
  | add a b iha ihb => simp only [ad, iha, ihb]
  | smul c a iha => simp only [ad, iha]

theorem ad_ad_inv (u : GL (Fin n) ℝ) (w : Op n) : ad u (ad u⁻¹ w) = w := by
  induction w with
  | lie X =>
    simp only [ad, inv_inv]
    congr 1
    have h1 : (u : Matrix (Fin n) (Fin n) ℝ) * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (u : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (u : Matrix (Fin n) (Fin n) ℝ) * (((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
          (u : Matrix (Fin n) (Fin n) ℝ)) * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = ((u : Matrix (Fin n) (Fin n) ℝ) * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * X *
          ((u : Matrix (Fin n) (Fin n) ℝ) * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  | one => rfl
  | comp a b iha ihb => simp only [ad, iha, ihb]
  | add a b iha ihb => simp only [ad, iha, ihb]
  | smul c a iha => simp only [ad, iha]

theorem R_rt (X : Matrix (Fin n) (Fin n) ℝ) (V : GL (Fin n) ℝ → ℂ) (u g : GL (Fin n) ℝ) :
    R X V (g * u) = R ((u : Matrix (Fin n) (Fin n) ℝ) * X *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (fun g => V (g * u)) g := by
  unfold R
  congr 1
  funext t
  congr 1
  apply Units.ext
  have hu : IsUnit (u : Matrix (Fin n) (Fin n) ℝ) := u.isUnit
  have hinv : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = (u : Matrix (Fin n) (Fin n) ℝ)⁻¹ :=
    (Matrix.coe_units_inv u)
  have he : NormedSpace.exp (t • ((u : Matrix (Fin n) (Fin n) ℝ) * X *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) =
      (u : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X) * (u : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
    rw [hinv, ← Matrix.exp_conj _ _ hu]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [Units.val_mul, expGL, IsUnit.unit_spec, he]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one, ← Matrix.mul_assoc]

theorem rt_evalR (w : Op n) (V : GL (Fin n) ℝ → ℂ) (u : GL (Fin n) ℝ) :
    (fun g => w.evalR V (g * u)) = (ad u w).evalR (fun g => V (g * u)) := by
  induction w generalizing V with
  | lie X =>
    funext g
    exact R_rt X V u g
  | one => rfl
  | comp a b iha ihb =>
    simp only [Op.evalR, ad]
    rw [iha (b.evalR V), ihb V]
  | add a b iha ihb =>
    funext g
    simp only [Op.evalR, ad, Pi.add_apply]
    rw [← congrFun (iha V) g, ← congrFun (ihb V) g]
  | smul c a iha =>
    funext g
    simp only [Op.evalR, ad, Pi.smul_apply]
    rw [← congrFun (iha V) g]

theorem R_add_fun' {F G : GL (Fin n) ℝ → ℂ} (hF : Smooth F) (hG : Smooth G)
    (X : Matrix (Fin n) (Fin n) ℝ) : R X (F + G) = R X F + R X G := by
  funext g
  simp only [R, Pi.add_apply]
  exact deriv_add (hasDerivAt_R hF X g).differentiableAt (hasDerivAt_R hG X g).differentiableAt

theorem R_smul_fun' (c : ℂ) (F : GL (Fin n) ℝ → ℂ) (X : Matrix (Fin n) (Fin n) ℝ) :
    R X (c • F) = c • R X F := by
  funext g
  simp only [R, Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field']

theorem evalR_add (w : Op n) {F G : GL (Fin n) ℝ → ℂ} (hF : Smooth F) (hG : Smooth G) :
    w.evalR (F + G) = w.evalR F + w.evalR G := by
  induction w generalizing F G with
  | lie X => exact R_add_fun' hF hG X
  | one => rfl
  | comp a b iha ihb =>
    simp only [Op.evalR]
    rw [ihb hF hG, iha (smooth_evalR b hF) (smooth_evalR b hG)]
  | add a b iha ihb =>
    simp only [Op.evalR]
    rw [iha hF hG, ihb hF hG]
    abel
  | smul c a iha =>
    simp only [Op.evalR]
    rw [iha hF hG, smul_add]

theorem evalR_smul (w : Op n) (c : ℂ) (F : GL (Fin n) ℝ → ℂ) : w.evalR (c • F) = c • w.evalR F := by
  induction w generalizing F with
  | lie X => exact R_smul_fun' c F X
  | one => rfl
  | comp a b iha ihb =>
    simp only [Op.evalR]
    rw [ihb, iha]
  | add a b iha ihb =>
    simp only [Op.evalR]
    rw [iha, ihb, smul_add]
  | smul d a iha =>
    simp only [Op.evalR]
    rw [iha, smul_comm]

theorem evalR_sum (w : Op n) {κ : Type*} (s : Finset κ) (c : κ → ℂ) {F : κ → GL (Fin n) ℝ → ℂ}
    (hF : ∀ k, Smooth (F k)) : w.evalR (∑ k ∈ s, c k • F k) = ∑ k ∈ s, c k • w.evalR (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := evalR_smul w 0 0
    simpa using this
  | insert a s ha ih =>
    have hs : Smooth (∑ k ∈ s, c k • F k) := by
      clear ih
      induction s using Finset.induction_on with
      | empty =>
        have : Smooth ((0 : ℂ) • F a) := smooth_smul' 0 (hF a)
        simpa using this
      | insert b t hb ih' =>
        rw [Finset.sum_insert hb]
        exact smooth_add' (smooth_smul' _ (hF b)) (ih' (fun h => ha (Finset.mem_insert_of_mem h)))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalR_add w (smooth_smul' _ (hF a)) hs,
      evalR_smul, ih]

def Expands (w : Op n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Op n) (c : GL (Fin n) ℝ → ι → ℂ),
    (∀ i, Continuous fun u => c u i) ∧
      ∀ u (V : GL (Fin n) ℝ → ℂ), Smooth V → (ad u w).evalR V = ∑ i, c u i • (Y i).evalR V

theorem continuous_conjEntry (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    Continuous fun u : GL (Fin n) ℝ => (((u : Matrix (Fin n) (Fin n) ℝ) * X *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) a b : ℂ) := by
  have h1 : Continuous fun u : GL (Fin n) ℝ => (u : Matrix (Fin n) (Fin n) ℝ) := Units.continuous_val
  have h2 : Continuous fun u : GL (Fin n) ℝ => ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
    Units.continuous_coe_inv
  exact Complex.continuous_ofReal.comp
    (((h1.matrix_mul continuous_const).matrix_mul h2).matrix_elem a b)

theorem expands (w : Op n) : Expands w := by
  induction w with
  | lie X =>
    refine ⟨Fin n × Fin n, inferInstance, fun p => Op.lie (Matrix.single p.1 p.2 1),
      fun u p => (((u : Matrix (Fin n) (Fin n) ℝ) * X *
        ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) p.1 p.2 : ℂ),
      fun p => continuous_conjEntry X p.1 p.2, fun u V hV => ?_⟩
    funext g
    simp only [ad, Op.evalR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have := R_sum_single hV (fun a b => ((u : Matrix (Fin n) (Fin n) ℝ) * X *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) a b) g
    rw [← this]
    rfl
  | one =>
    exact ⟨Unit, inferInstance, fun _ => Op.one, fun _ _ => 1, fun _ => continuous_const,
      fun u V _ => by simp [ad, Op.evalR]⟩
  | comp a b iha ihb =>
    obtain ⟨ι₁, _, Y₁, c₁, hc₁, h₁⟩ := iha
    obtain ⟨ι₂, _, Y₂, c₂, hc₂, h₂⟩ := ihb
    refine ⟨ι₁ × ι₂, inferInstance, fun p => Op.comp (Y₁ p.1) (Y₂ p.2),
      fun u p => c₁ u p.1 * c₂ u p.2, fun p => (hc₁ p.1).mul (hc₂ p.2), fun u V hV => ?_⟩
    simp only [ad, Op.evalR]
    rw [h₁ u _ (smooth_evalR _ hV), h₂ u V hV, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalR_sum _ _ _ fun j => smooth_evalR _ hV, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  | add a b iha ihb =>
    obtain ⟨ι₁, _, Y₁, c₁, hc₁, h₁⟩ := iha
    obtain ⟨ι₂, _, Y₂, c₂, hc₂, h₂⟩ := ihb
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim Y₁ Y₂, fun u => Sum.elim (c₁ u) (c₂ u),
      fun p => ?_, fun u V hV => ?_⟩
    · cases p with
      | inl i => exact hc₁ i
      | inr j => exact hc₂ j
    · simp only [ad, Op.evalR]
      rw [h₁ u V hV, h₂ u V hV, Fintype.sum_sum_type]
      rfl
  | smul d a iha =>
    obtain ⟨ι₁, _, Y₁, c₁, hc₁, h₁⟩ := iha
    refine ⟨ι₁, inferInstance, Y₁, fun u i => d * c₁ u i, fun i => continuous_const.mul (hc₁ i),
      fun u V hV => ?_⟩
    simp only [ad, Op.evalR]
    rw [h₁ u V hV, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]

end Ad

end Selberg.Automorphic.Arch.KirMul
