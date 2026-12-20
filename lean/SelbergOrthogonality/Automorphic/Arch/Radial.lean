module

public import SelbergOrthogonality.Automorphic.Arch.Torus

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ContDiff

namespace Selberg.Automorphic.Arch

section Words

variable {n : ℕ}

def Rw (w : List (Matrix (Fin n) (Fin n) ℝ)) (V : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ :=
  w.foldr R V

theorem Rw_cons (X : Matrix (Fin n) (Fin n) ℝ) (w : List (Matrix (Fin n) (Fin n) ℝ))
    (V : GL (Fin n) ℝ → ℂ) : Rw (X :: w) V = R X (Rw w V) := rfl

theorem smooth_Rw {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    Smooth (Rw w V) := by
  induction w with
  | nil => exact hV
  | cons X w ih => exact smooth_R ih X

theorem ext_add (a b : GL (Fin n) ℝ → ℂ) : ext (a + b) = ext a + ext b := by
  funext M
  simp only [ext, Pi.add_apply]
  split_ifs <;> simp

theorem ext_smul (c : ℂ) (a : GL (Fin n) ℝ → ℂ) : ext (c • a) = c • ext a := by
  funext M
  simp only [ext, Pi.smul_apply]
  split_ifs <;> simp

theorem smooth_add {a b : GL (Fin n) ℝ → ℂ} (ha : Smooth a) (hb : Smooth b) : Smooth (a + b) := by
  unfold Smooth at *
  rw [ext_add]
  exact ha.add hb

theorem smooth_smul (c : ℂ) {a : GL (Fin n) ℝ → ℂ} (ha : Smooth a) : Smooth (c • a) := by
  unfold Smooth at *
  rw [ext_smul]
  exact ha.const_smul c

theorem smooth_zero : Smooth (0 : GL (Fin n) ℝ → ℂ) := by
  unfold Smooth
  have : ext (0 : GL (Fin n) ℝ → ℂ) = 0 := by
    funext M
    simp [ext]
  rw [this]
  exact contDiffOn_const

theorem R_add_fun {a b : GL (Fin n) ℝ → ℂ} (ha : Smooth a) (hb : Smooth b)
    (X : Matrix (Fin n) (Fin n) ℝ) : R X (a + b) = R X a + R X b := by
  funext g
  rw [Pi.add_apply, R_eq ha, R_eq hb]
  exact ((hasDerivAt_R ha X g).add (hasDerivAt_R hb X g)).deriv

theorem R_smul_fun (c : ℂ) (a : GL (Fin n) ℝ → ℂ) (X : Matrix (Fin n) (Fin n) ℝ) :
    R X (c • a) = c • R X a := by
  funext g
  simp only [R, Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field']

theorem R_zero_fun (X : Matrix (Fin n) (Fin n) ℝ) : R X (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  funext g
  simp [R]

end Words

section Top

variable {r m : ℕ}

theorem tmono_single (l : Fin r) (y : Fin (r + 1) → ℝ) :
    tmono (Pi.single l 1) y = ((Real.exp (y l.castSucc - y l.succ) : ℝ) : ℂ) := by
  simp [tmono, rootForm, Pi.single_apply, Complex.ofReal_exp]

theorem contDiff_res {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) : ContDiff ℝ ∞ (res V) :=
  smooth_diag hV

end Top

section Casimir

variable {n r : ℕ}

def casWord (k : ℕ) (i : Fin k → Fin n) : List (Matrix (Fin n) (Fin n) ℝ) :=
  List.ofFn fun q : Fin k => Matrix.single (i q) (i (finRotate k q)) (1 : ℝ)

def casR (k : ℕ) (V : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ :=
  ∑ i : Fin k → Fin n, Rw (casWord k i) V

end Casimir

end Selberg.Automorphic.Arch
