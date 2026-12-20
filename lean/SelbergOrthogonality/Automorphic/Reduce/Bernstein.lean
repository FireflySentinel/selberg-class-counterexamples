module

public import SelbergOrthogonality.Automorphic.Reduce.Words
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology ContDiff InnerProductSpace

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

def J2 (φ : ℝ → ℝ) (a b c : ℝ) : Prop :=
  φ 0 = a ∧ ∃ φ' : ℝ → ℝ, (∀ t, HasDerivAt φ (φ' t) t) ∧ φ' 0 = b ∧ HasDerivAt φ' c 0

theorem J2.add {φ ψ : ℝ → ℝ} {a b c a' b' c' : ℝ} (h₁ : J2 φ a b c) (h₂ : J2 ψ a' b' c') :
    J2 (fun t => φ t + ψ t) (a + a') (b + b') (c + c') := by
  obtain ⟨h0, φ', hd, hb, hc⟩ := h₁
  obtain ⟨h0', ψ', hd', hb', hc'⟩ := h₂
  exact ⟨by simp [h0, h0'], fun t => φ' t + ψ' t, fun t => (hd t).add (hd' t),
    by simp [hb, hb'], hc.add hc'⟩

theorem J2.mul {φ ψ : ℝ → ℝ} {a b c a' b' c' : ℝ} (h₁ : J2 φ a b c) (h₂ : J2 ψ a' b' c') :
    J2 (fun t => φ t * ψ t) (a * a') (b * a' + a * b') (c * a' + 2 * (b * b') + a * c') := by
  obtain ⟨h0, φ', hd, hb, hc⟩ := h₁
  obtain ⟨h0', ψ', hd', hb', hc'⟩ := h₂
  refine ⟨by simp [h0, h0'], fun t => φ' t * ψ t + φ t * ψ' t, fun t => (hd t).mul (hd' t),
    by simp [hb, hb', h0, h0'], ?_⟩
  have := (hc.mul (hd' 0)).add ((hd 0).mul hc')
  convert this using 1
  rw [h0, h0', hb, hb']
  ring

theorem J2.const_mul {φ : ℝ → ℝ} {a b c : ℝ} (k : ℝ) (h : J2 φ a b c) :
    J2 (fun t => k * φ t) (k * a) (k * b) (k * c) := by
  obtain ⟨h0, φ', hd, hb, hc⟩ := h
  exact ⟨by simp [h0], fun t => k * φ' t, fun t => (hd t).const_mul k, by simp [hb],
    hc.const_mul k⟩

theorem J2.sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → ℝ} {a b c : ι → ℝ}
    (h : ∀ i ∈ s, J2 (φ i) (a i) (b i) (c i)) :
    J2 (fun t => ∑ i ∈ s, φ i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, fun _ => 0, fun t => by simpa using hasDerivAt_const t (0 : ℝ), by simp,
      by simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem J2.nonpos {φ : ℝ → ℝ} {a b c : ℝ} (h : J2 φ a b c) (hmax : IsLocalMax φ 0) : c ≤ 0 := by
  obtain ⟨-, φ', hd, -, hc⟩ := h
  have e : deriv φ = φ' := funext fun t => (hd t).deriv
  have := deriv_deriv_nonpos_of_isLocalMax hmax (hd 0).differentiableAt
  rwa [e, hc.deriv] at this

theorem mul_expGL_zero (y : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    y * expGL ((0 : ℝ) • X) = y := by
  rw [zero_smul, expGL_zero, mul_one]

theorem J2_normSq {f : Fn n} (hf : RealSmooth f) (X : Matrix (Fin n) (Fin n) ℝ) (y : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) :
    J2 (fun t => ‖f (y * expGL (t • X), h)‖ ^ 2) (‖f (y, h)‖ ^ 2)
      (2 * ⟪f (y, h), lieDeriv X f (y, h)⟫_ℝ)
      (2 * ‖lieDeriv X f (y, h)‖ ^ 2 + 2 * ⟪f (y, h), lieDeriv X (lieDeriv X f) (y, h)⟫_ℝ) := by
  have hF := fun t => hf.hasDerivAt_lie X y h t
  have hG := fun t => (hf.lieDerivSmooth X).hasDerivAt_lie X y h t
  refine ⟨by simp only [mul_expGL_zero], fun t => 2 * ⟪f (y * expGL (t • X), h),
    lieDeriv X f (y * expGL (t • X), h)⟫_ℝ, fun t => (hF t).norm_sq, by simp only [mul_expGL_zero], ?_⟩
  have := ((hF 0).inner ℝ (hG 0)).const_mul 2
  convert this using 1
  simp only [mul_expGL_zero]
  rw [real_inner_self_eq_norm_sq]
  ring

section Ineq

variable {ι : Type*} [Fintype ι]

def Tv (k : ℕ) (u : List (Idx n) → ι → ℂ) : ℝ := ∑ b ∈ wl k, ∑ i, ‖u b i‖ ^ 2

theorem Tv_nonneg (k : ℕ) (u : List (Idx n) → ι → ℂ) : 0 ≤ Tv k u := by
  unfold Tv; positivity

theorem sum_le_Tv {k : ℕ} (u : List (Idx n) → ι → ℂ) {b : List (Idx n)} (hb : b.length = k) :
    ∑ i, ‖u b i‖ ^ 2 ≤ Tv k u :=
  single_le_sum (f := fun b => ∑ i, ‖u b i‖ ^ 2) (fun _ _ => by positivity) ((mem_wl k b).mpr hb)

theorem sq_le_Tv {k : ℕ} (u : List (Idx n) → ι → ℂ) {b : List (Idx n)} (hb : b.length = k)
    (i : ι) : ‖u b i‖ ^ 2 ≤ Tv k u :=
  (single_le_sum (f := fun i => ‖u b i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)).trans
    (sum_le_Tv u hb)

theorem amgm (p q ε : ℝ) (hε : 0 < ε) : p * q ≤ p ^ 2 / (4 * ε) + ε * q ^ 2 := by
  have h : 0 ≤ (p / (2 * ε) - q) ^ 2 * ε := by positivity
  have e : (p / (2 * ε) - q) ^ 2 * ε = p ^ 2 / (4 * ε) + ε * q ^ 2 - p * q := by
    field_simp
    ring
  linarith

theorem bound_M (k : ℕ) (u : List (Idx n) → ι → ℂ) (M : ι → ι → ℂ) :
    ∑ b ∈ wl k, ∑ i, ‖u b i‖ * ∑ j, ‖M i j‖ * ‖u b j‖ ≤
      (∑ i, ∑ j, ‖M i j‖) * Tv k u := by
  unfold Tv
  rw [Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hS : ∀ l, ‖u b l‖ ^ 2 ≤ ∑ l', ‖u b l'‖ ^ 2 := fun l =>
    single_le_sum (f := fun l => ‖u b l‖ ^ 2) (fun _ _ => by positivity) (mem_univ l)
  calc ∑ i, ‖u b i‖ * ∑ j, ‖M i j‖ * ‖u b j‖
      = ∑ i, ∑ j, ‖M i j‖ * (‖u b i‖ * ‖u b j‖) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ∑ l, ‖u b l‖ ^ 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [hS i, hS j, sq_nonneg (‖u b i‖ - ‖u b j‖)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ∑ i, ‖u b i‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

theorem bound_P (k : ℕ) (u : List (Idx n) → ι → ℂ) (P : List (Idx n) → List (Idx n) →₀ ℂ)
    (hP : ∀ b ∈ wl k, ∀ b' ∈ (P b).support, b'.length = k + 1) {ε : ℝ} (hε : 0 < ε) :
    ∑ b ∈ wl k, ∑ i, ‖u b i‖ * ∑ b' ∈ (P b).support, ‖P b b'‖ * ‖u b' i‖ ≤
      (∑ b ∈ wl k, ∑ b' ∈ (P b).support, ‖P b b'‖) *
        (Tv k u / (4 * ε) + ε * Tv (k + 1) u) := by
  rw [Finset.sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [Finset.sum_mul]
  have hbl := (mem_wl k b).mp hb
  calc ∑ i, ‖u b i‖ * ∑ b' ∈ (P b).support, ‖P b b'‖ * ‖u b' i‖
      = ∑ i, ∑ b' ∈ (P b).support, ‖P b b'‖ * (‖u b i‖ * ‖u b' i‖) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun b' _ => by ring
    _ = ∑ b' ∈ (P b).support, ‖P b b'‖ * ∑ i, ‖u b i‖ * ‖u b' i‖ := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun b' _ => by rw [Finset.mul_sum]
    _ ≤ ∑ b' ∈ (P b).support, ‖P b b'‖ * (Tv k u / (4 * ε) + ε * Tv (k + 1) u) := by
        refine sum_le_sum fun b' hb' => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ∑ i, ‖u b i‖ * ‖u b' i‖ ≤ ∑ i, (‖u b i‖ ^ 2 / (4 * ε) + ε * ‖u b' i‖ ^ 2) :=
              sum_le_sum fun i _ => amgm _ _ ε hε
          _ = (∑ i, ‖u b i‖ ^ 2) / (4 * ε) + ε * ∑ i, ‖u b' i‖ ^ 2 := by
              rw [sum_add_distrib, Finset.sum_div, Finset.mul_sum]
          _ ≤ Tv k u / (4 * ε) + ε * Tv (k + 1) u := by
              gcongr
              · exact sum_le_Tv u hbl
              · exact sum_le_Tv u (hP b hb b' hb')

theorem bound_inner (k : ℕ) (u w : List (Idx n) → ι → ℂ) (M : ι → ι → ℂ)
    (P : List (Idx n) → List (Idx n) →₀ ℂ)
    (hP : ∀ b ∈ wl k, ∀ b' ∈ (P b).support, b'.length = k + 1)
    (hw : ∀ b ∈ wl k, ∀ i, w b i = ∑ j, M i j * u b j + ∑ b' ∈ (P b).support, P b b' * u b' i) :
    -((2 * ∑ i, ∑ j, ‖M i j‖ + 2 * (∑ b ∈ wl k, ∑ b' ∈ (P b).support, ‖P b b'‖) *
        ((∑ b ∈ wl k, ∑ b' ∈ (P b).support, ‖P b b'‖) + 1)) * Tv k u) - Tv (k + 1) u / 2 ≤
      ∑ b ∈ wl k, ∑ i, 2 * ⟪u b i, w b i⟫_ℝ := by
  set π := ∑ b ∈ wl k, ∑ b' ∈ (P b).support, ‖P b b'‖
  have hπ : 0 ≤ π := by positivity
  have hε : 0 < 1 / (4 * (π + 1)) := by positivity
  have h1 := bound_M k u M
  have h2 := bound_P k u P hP hε
  have hw' : ∀ b ∈ wl k, ∀ i, ‖w b i‖ ≤ ∑ j, ‖M i j‖ * ‖u b j‖ +
      ∑ b' ∈ (P b).support, ‖P b b'‖ * ‖u b' i‖ := by
    intro b hb i
    rw [hw b hb i]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => norm_mul _ _))
    · exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => norm_mul _ _))
  have hsum : ∑ b ∈ wl k, ∑ i, ‖u b i‖ * ‖w b i‖ ≤
      (∑ i, ∑ j, ‖M i j‖) * Tv k u + π * (Tv k u / (4 * (1 / (4 * (π + 1)))) +
        1 / (4 * (π + 1)) * Tv (k + 1) u) := by
    calc ∑ b ∈ wl k, ∑ i, ‖u b i‖ * ‖w b i‖
        ≤ ∑ b ∈ wl k, ∑ i, (‖u b i‖ * ∑ j, ‖M i j‖ * ‖u b j‖ +
            ‖u b i‖ * ∑ b' ∈ (P b).support, ‖P b b'‖ * ‖u b' i‖) := by
          refine sum_le_sum fun b hb => sum_le_sum fun i _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hw' b hb i) (norm_nonneg _)
      _ = _ := by simp only [sum_add_distrib]
      _ ≤ _ := add_le_add h1 h2
  have e1 : Tv k u / (4 * (1 / (4 * (π + 1)))) = (π + 1) * Tv k u := by
    field_simp
  have e2 : π * (1 / (4 * (π + 1)) * Tv (k + 1) u) ≤ Tv (k + 1) u / 4 := by
    have hT := Tv_nonneg (k + 1) u
    rw [show π * (1 / (4 * (π + 1)) * Tv (k + 1) u) = (π / (π + 1)) * (Tv (k + 1) u / 4) by
      field_simp]
    have : π / (π + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hin : ∀ b ∈ wl k, ∀ i, -(‖u b i‖ * ‖w b i‖) ≤ ⟪u b i, w b i⟫_ℝ := by
    intro b _ i
    have := abs_real_inner_le_norm (u b i) (w b i)
    rw [abs_le] at this
    linarith [this.1]
  have hlow : -(∑ b ∈ wl k, ∑ i, ‖u b i‖ * ‖w b i‖) ≤ ∑ b ∈ wl k, ∑ i, ⟪u b i, w b i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine sum_le_sum fun b hb => ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_le_sum fun i _ => hin b hb i
  have e3 : ∑ b ∈ wl k, ∑ i, 2 * ⟪u b i, w b i⟫_ℝ = 2 * ∑ b ∈ wl k, ∑ i, ⟪u b i, w b i⟫_ℝ := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  rw [e3]
  rw [mul_add, e1] at hsum
  nlinarith [Tv_nonneg k u, Tv_nonneg (k + 1) u]

end Ineq

section Group

variable {ι : Type*} [Fintype ι]

def PP (b : List (Idx n)) : List (Idx n) →₀ ℂ := Classical.choose (exists_comm_word b)

theorem PP_len (b : List (Idx n)) : ∀ b' ∈ (PP b).support, b'.length = b.length + 1 :=
  (Classical.choose_spec (exists_comm_word b)).1

theorem PP_spec (b : List (Idx n)) {f : Fn n} (hf : RealSmooth f) :
    lapl (bword b f) = bword b (lapl f) + wact (PP b) f :=
  (Classical.choose_spec (exists_comm_word b)).2 f hf

def piK (n k : ℕ) : ℝ := ∑ b ∈ (wl k : Finset (List (Idx n))), ∑ b' ∈ (PP b).support, ‖PP b b'‖

def Ak (M : ι → ι → ℂ) (k : ℕ) : ℝ :=
  2 * ∑ i, ∑ j, ‖M i j‖ + 2 * piK n k * (piK n k + 1)

theorem Ak_nonneg (M : ι → ι → ℂ) (k : ℕ) : 0 ≤ Ak (n := n) M k := by
  unfold Ak piK; positivity

def Tg (k : ℕ) (U : ι → Fn n) (x : AdelicGL n) : ℝ := Tv k fun b i => bword b (U i) x

theorem Tg_nonneg (k : ℕ) (U : ι → Fn n) (x : AdelicGL n) : 0 ≤ Tg k U x := Tv_nonneg _ _

def cT (k : ℕ) (U : ι → Fn n) (x : AdelicGL n) (e : Idx n) : ℝ :=
  ∑ b ∈ wl k, ∑ i, (2 * ‖bword (e :: b) (U i) x‖ ^ 2 +
    2 * ⟪bword b (U i) x, bword (e :: e :: b) (U i) x⟫_ℝ)

def bT (k : ℕ) (U : ι → Fn n) (x : AdelicGL n) (e : Idx n) : ℝ :=
  ∑ b ∈ wl k, ∑ i, 2 * ⟪bword b (U i) x, bword (e :: b) (U i) x⟫_ℝ

theorem J2_Tg (k : ℕ) {U : ι → Fn n} (hU : ∀ i, RealSmooth (U i)) (e : Idx n) (y : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) :
    J2 (fun t => Tg k U (y * expGL (t • Eb e), h)) (Tg k U (y, h)) (bT k U (y, h) e)
      (cT k U (y, h) e) :=
  J2.sum _ fun b _ => J2.sum _ fun i _ => J2_normSq (realSmooth_bword (hU i) b) (Eb e) y h

theorem sum_cT_ge (k : ℕ) {U : ι → Fn n} (hU : ∀ i, RealSmooth (U i)) (M : ι → ι → ℂ)
    (hlap : ∀ i, lapl (U i) = ∑ j, M i j • U j) (x : AdelicGL n) :
    3 / 2 * Tg (k + 1) U x - Ak (n := n) M k * Tg k U x ≤ ∑ e, cT k U x e := by
  set u : List (Idx n) → ι → ℂ := fun b i => bword b (U i) x
  set w : List (Idx n) → ι → ℂ := fun b i => ∑ e, bword (e :: e :: b) (U i) x
  have hw : ∀ b ∈ wl k, ∀ i, w b i = ∑ j, M i j * u b j +
      ∑ b' ∈ (PP b).support, PP b b' * u b' i := by
    intro b _ i
    have h1 : w b i = lapl (bword b (U i)) x := by
      simp only [w, lapl, Finset.sum_apply]
      rfl
    rw [h1, PP_spec b (hU i), hlap i, bword_sum _ _ fun j _ => (hU j).smul _]
    simp only [Pi.add_apply, Finset.sum_apply, act_eq, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [bword_smul]
    rfl
  have hb := bound_inner k u w M PP (fun b hb b' hb' => by
    rw [PP_len b b' hb', (mem_wl k b).mp hb]) hw
  have hsplit : ∑ e, cT k U x e = 2 * Tg (k + 1) U x + ∑ b ∈ wl k, ∑ i, 2 * ⟪u b i, w b i⟫_ℝ := by
    simp only [cT, sum_add_distrib]
    congr 1
    · simp only [Tg, Tv]
      rw [sum_wl_succ, Finset.mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [w, inner_sum, Finset.mul_sum]
      rfl
  rw [hsplit]
  have e1 : Tg k U x = Tv k u := rfl
  have e2 : Tg (k + 1) U x = Tv (k + 1) u := rfl
  rw [e1, e2]
  unfold Ak piK
  linarith [hb]

end Group

section Step

variable {ι : Type*} [Fintype ι]

def IndepH (f : Fn n) : Prop := ∀ (y : GL (Fin n) ℝ) (h h' : GL (Fin n) FiniteAdeles), f (y, h) = f (y, h')

theorem IndepH.lieDeriv {f : Fn n} (hf : IndepH f) (X : Matrix (Fin n) (Fin n) ℝ) :
    IndepH (lieDeriv X f) := by
  intro y h h'
  simp only [Selberg.lieDeriv]
  congr 1
  funext t
  exact hf _ h h'

theorem IndepH.bword {f : Fn n} (hf : IndepH f) : ∀ b : List (Idx n), IndepH (bword b f)
  | [] => hf
  | a :: b => by rw [bword_cons]; exact (IndepH.bword hf b).lieDeriv _

def c1 (n : ℕ) : Fin n → Fin n → ℝ := toPi (1 : Matrix (Fin n) (Fin n) ℝ)

def cutF (β : (Fin n → Fin n → ℝ) → ℝ) : Fn n :=
  fun x => ((β (toPi (x.1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ) : ℂ)

theorem realFun_eq_of_mem {f : Fn n} (h : GL (Fin n) FiniteAdeles) {M : Fin n → Fin n → ℝ}
    (hM : IsUnit (Matrix.of M)) : realFun f h M = f (hM.unit, h) := by
  unfold realFun
  rw [dite_eq_left hM]

theorem realSmooth_cutF {β : (Fin n → Fin n → ℝ) → ℝ} (hβ : ContDiff ℝ ∞ β) :
    RealSmooth (cutF β) := by
  rw [realSmooth_iff]
  intro h
  refine ((Complex.ofRealCLM.contDiff.comp hβ).contDiffOn).congr ?_
  intro M hM
  rw [realFun_eq_of_mem h hM]
  rfl

theorem indepH_cutF (β : (Fin n → Fin n → ℝ) → ℝ) : IndepH (cutF β) := fun _ _ _ => rfl

theorem continuousOn_realFun {f : Fn n} (hf : RealSmooth f) (h : GL (Fin n) FiniteAdeles) :
    ContinuousOn (realFun f h) (unitSet n) :=
  ((realSmooth_iff.mp hf) h).continuousOn

theorem exists_cut_bounds {β : (Fin n → Fin n → ℝ) → ℝ} (hβ : ContDiff ℝ ∞ β) {R : ℝ}
    (hR : Metric.closedBall (c1 n) R ⊆ unitSet n) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles),
      toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R →
        ∑ e : Idx n, ‖bword [e] (cutF β) (y, h)‖ ^ 2 ≤ D₁ ∧
        ∑ e : Idx n, |2 * ‖bword [e] (cutF β) (y, h)‖ ^ 2 +
          2 * ⟪cutF β (y, h), bword [e, e] (cutF β) (y, h)⟫_ℝ| ≤ D₂ := by
  have hs := realSmooth_cutF hβ
  have hI := indepH_cutF β
  set g₁ : (Fin n → Fin n → ℝ) → ℝ := fun M => ∑ e : Idx n, ‖realFun (bword [e] (cutF β)) 1 M‖ ^ 2
  set g₂ : (Fin n → Fin n → ℝ) → ℝ := fun M => ∑ e : Idx n,
    |2 * ‖realFun (bword [e] (cutF β)) 1 M‖ ^ 2 +
      2 * ⟪realFun (cutF β) 1 M, realFun (bword [e, e] (cutF β)) 1 M⟫_ℝ|
  have c₁ : ContinuousOn g₁ (Metric.closedBall (c1 n) R) :=
    (continuousOn_finsetSum _ fun e _ =>
      ((continuousOn_realFun (realSmooth_bword hs _) 1).norm.pow 2)).mono hR
  have c₂ : ContinuousOn g₂ (Metric.closedBall (c1 n) R) :=
    (continuousOn_finsetSum _ fun e _ =>
      ((((continuousOn_realFun (realSmooth_bword hs _) 1).norm.pow 2).const_smul (2 : ℝ)).add
        (((continuousOn_realFun hs 1).inner (continuousOn_realFun (realSmooth_bword hs _) 1)).const_smul
          (2 : ℝ))).abs).mono hR
  obtain ⟨D₁, hD₁⟩ := (isCompact_closedBall (c1 n) R).exists_bound_of_continuousOn c₁
  obtain ⟨D₂, hD₂⟩ := (isCompact_closedBall (c1 n) R).exists_bound_of_continuousOn c₂
  refine ⟨max D₁ 0, max D₂ 0, le_max_right _ _, le_max_right _ _, fun y h hy => ?_⟩
  have hmem := toPi_mem y
  have key : ∀ f : Fn n, IndepH f → realFun f 1 (toPi (y : Matrix (Fin n) (Fin n) ℝ)) = f (y, h) := by
    intro f hf
    rw [realFun_toPi]
    exact hf y 1 h
  constructor
  · refine le_trans ?_ (le_max_of_le_left ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hD₁ _ hy)))
    simp only [g₁, key _ (hI.bword _)]
    exact le_rfl
  · refine le_trans ?_ (le_max_of_le_left ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hD₂ _ hy)))
    simp only [g₂, key _ (hI.bword _), key _ hI]
    exact le_rfl

end Step

section Cross

variable {ι : Type*} [Fintype ι]

theorem abs_bT_le (k : ℕ) (U : ι → Fn n) (x : AdelicGL n) (e : Idx n) :
    |bT k U x e| ≤ ∑ b ∈ wl k, ∑ i, 2 * (‖bword b (U i) x‖ * ‖bword (e :: b) (U i) x‖) := by
  unfold bT
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two

theorem cross_le (k : ℕ) (U : ι → Fn n) (x : AdelicGL n) (χ : ℂ) (χe : Idx n → ℂ) :
    ∑ e, |2 * ((2 * ⟪χ, χe e⟫_ℝ) * bT k U x e)| ≤
      ‖χ‖ ^ 2 * Tg (k + 1) U x + 16 * (∑ e, ‖χe e‖ ^ 2) * Tg k U x := by
  have h1 : ∀ e, |2 * ((2 * ⟪χ, χe e⟫_ℝ) * bT k U x e)| ≤
      ∑ b ∈ wl k, ∑ i, (‖χ‖ ^ 2 * ‖bword (e :: b) (U i) x‖ ^ 2 +
        16 * ‖χe e‖ ^ 2 * ‖bword b (U i) x‖ ^ 2) := by
    intro e
    have hi : |⟪χ, χe e⟫_ℝ| ≤ ‖χ‖ * ‖χe e‖ := abs_real_inner_le_norm _ _
    have hb := abs_bT_le k U x e
    calc |2 * ((2 * ⟪χ, χe e⟫_ℝ) * bT k U x e)|
        = 4 * |⟪χ, χe e⟫_ℝ| * |bT k U x e| := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
      _ ≤ 4 * (‖χ‖ * ‖χe e‖) * ∑ b ∈ wl k, ∑ i, 2 * (‖bword b (U i) x‖ * ‖bword (e :: b) (U i) x‖) := by
          gcongr
      _ = ∑ b ∈ wl k, ∑ i, 2 * ((4 * (‖χ‖ * ‖bword (e :: b) (U i) x‖)) *
            (‖χe e‖ * ‖bword b (U i) x‖)) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
          refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg (‖χ‖ * ‖bword (e :: b) (U i) x‖ - 4 * (‖χe e‖ * ‖bword b (U i) x‖))]
  refine (sum_le_sum fun e _ => h1 e).trans (le_of_eq ?_)
  simp only [sum_add_distrib, Tg, Tv]
  congr 1
  · rw [sum_wl_succ, Finset.mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  · rw [Finset.mul_sum (s := wl k)]
    refine Finset.sum_comm.trans (sum_congr rfl fun b _ => ?_)
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem sum_cW_ge (m : ℕ) {U : ι → Fn n} (hU : ∀ i, RealSmooth (U i)) (M : ι → ι → ℂ)
    (hlap : ∀ i, lapl (U i) = ∑ j, M i j • U j) (x : AdelicGL n) (χ : ℂ) (χe χee : Idx n → ℂ)
    {D₁ D₂ : ℝ} (hχ : ‖χ‖ ≤ 1) (hD₁ : ∑ e, ‖χe e‖ ^ 2 ≤ D₁)
    (hD₂ : ∑ e, |2 * ‖χe e‖ ^ 2 + 2 * ⟪χ, χee e⟫_ℝ| ≤ D₂) :
    Tg (m + 1) U x - (Ak (n := n) M (m + 1) + 16 * D₁ + D₂ + 1) * Ak (n := n) M m * Tg m U x ≤
      ∑ e, ((2 * ‖χe e‖ ^ 2 + 2 * ⟪χ, χee e⟫_ℝ) * Tg (m + 1) U x +
        2 * ((2 * ⟪χ, χe e⟫_ℝ) * bT (m + 1) U x e) + ‖χ‖ ^ 2 * cT (m + 1) U x e +
        (Ak (n := n) M (m + 1) + 16 * D₁ + D₂ + 1) * cT m U x e) := by
  set lam := Ak (n := n) M (m + 1) + 16 * D₁ + D₂ + 1
  have hA1 := Ak_nonneg (n := n) M (m + 1)
  have hA0 := Ak_nonneg (n := n) M m
  have hT0 := Tg_nonneg m U x
  have hT1 := Tg_nonneg (m + 1) U x
  have hT2 := Tg_nonneg (m + 2) U x
  have hD₁0 : 0 ≤ D₁ := (sum_nonneg fun e _ => by positivity).trans hD₁
  have hD₂0 : 0 ≤ D₂ := (sum_nonneg fun e _ => abs_nonneg _).trans hD₂
  have hlam : 0 ≤ lam := by positivity
  have hc1 := sum_cT_ge (m + 1) hU M hlap x
  have hc0 := sum_cT_ge m hU M hlap x
  have hcr := cross_le (m + 1) U x χ χe
  rw [show m + 1 + 1 = m + 2 from rfl] at hc1 hcr
  have hcr' : -(‖χ‖ ^ 2 * Tg (m + 2) U x + 16 * (∑ e, ‖χe e‖ ^ 2) * Tg (m + 1) U x) ≤
      ∑ e, 2 * ((2 * ⟪χ, χe e⟫_ℝ) * bT (m + 1) U x e) := by
    rw [← neg_le_neg_iff, neg_neg, ← Finset.sum_neg_distrib]
    exact (sum_le_sum fun e _ => neg_le_abs _).trans hcr
  have hsum2 : -D₂ ≤ ∑ e, (2 * ‖χe e‖ ^ 2 + 2 * ⟪χ, χee e⟫_ℝ) := by
    have := (Finset.abs_sum_le_sum_abs (fun e => 2 * ‖χe e‖ ^ 2 + 2 * ⟪χ, χee e⟫_ℝ) univ).trans hD₂
    linarith [neg_abs_le (∑ e, (2 * ‖χe e‖ ^ 2 + 2 * ⟪χ, χee e⟫_ℝ))]
  have hd2 : -(D₂ * Tg (m + 1) U x) ≤ ∑ e, (2 * ‖χe e‖ ^ 2 + 2 * ⟪χ, χee e⟫_ℝ) * Tg (m + 1) U x := by
    rw [← Finset.sum_mul]
    nlinarith [hsum2, hT1]
  have hχ2 : ‖χ‖ ^ 2 ≤ 1 := by
    have := norm_nonneg χ
    nlinarith
  have hχ0 : 0 ≤ ‖χ‖ ^ 2 := by positivity
  have hS1 : 16 * (∑ e, ‖χe e‖ ^ 2) * Tg (m + 1) U x ≤ 16 * D₁ * Tg (m + 1) U x := by gcongr
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have h3 : ‖χ‖ ^ 2 * (3 / 2 * Tg (m + 2) U x - Ak (n := n) M (m + 1) * Tg (m + 1) U x) ≤
      ‖χ‖ ^ 2 * ∑ e, cT (m + 1) U x e := mul_le_mul_of_nonneg_left hc1 hχ0
  have h4 : lam * (3 / 2 * Tg (m + 1) U x - Ak (n := n) M m * Tg m U x) ≤ lam * ∑ e, cT m U x e :=
    mul_le_mul_of_nonneg_left hc0 hlam
  have h5 : ‖χ‖ ^ 2 * (Ak (n := n) M (m + 1) * Tg (m + 1) U x) ≤
      Ak (n := n) M (m + 1) * Tg (m + 1) U x := by
    have : 0 ≤ Ak (n := n) M (m + 1) * Tg (m + 1) U x := mul_nonneg hA1 hT1
    nlinarith
  rw [Finset.mul_sum] at h3 h4
  nlinarith [mul_nonneg hχ0 hT2, mul_nonneg hlam hT1]

end Cross

section StepThm

variable {ι : Type*} [Fintype ι]

theorem continuousOn_Tv (k : ℕ) {U : ι → Fn n} (hU : ∀ i, RealSmooth (U i))
    (h : GL (Fin n) FiniteAdeles) :
    ContinuousOn (fun N => Tv k fun b i => realFun (bword b (U i)) h N) (unitSet n) :=
  continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun i _ =>
    (continuousOn_realFun (realSmooth_bword (hU i) b) h).norm.pow 2

theorem continuous_curve (y : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t : ℝ => toPi ((y * expGL (t • X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_curve (y : Matrix (Fin n) (Fin n) ℝ) X t).continuousAt

theorem bern_step (m : ℕ) (M : ι → ι → ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : Metric.closedBall (c1 n) R ⊆ unitSet n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ι → Fn n, (∀ i, RealSmooth (U i)) →
      (∀ i, lapl (U i) = ∑ j, M i j • U j) → ∀ (h : GL (Fin n) FiniteAdeles) (S : ℝ),
        (∀ y : GL (Fin n) ℝ, toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R →
          Tg m U (y, h) ≤ S) →
        ∀ y : GL (Fin n) ℝ, toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) r →
          Tg (m + 1) U (y, h) ≤ C * S := by
  let β : ContDiffBump (c1 n) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨D₁, D₂, hD₁0, hD₂0, hD⟩ := exists_cut_bounds hβ hR
  set lam := Ak (n := n) M (m + 1) + 16 * D₁ + D₂ + 1 with hlam_def
  have hA0 := Ak_nonneg (n := n) M m
  have hlam : 0 ≤ lam := by have := Ak_nonneg (n := n) M (m + 1); positivity
  refine ⟨lam * (Ak (n := n) M m + 1), by positivity, ?_⟩
  intro U hU hlap h S hS y hy
  set χf : Fn n := cutF β
  have hχs : RealSmooth χf := realSmooth_cutF hβ
  set Wg : GL (Fin n) ℝ → ℝ := fun z =>
    ‖χf (z, h)‖ ^ 2 * Tg (m + 1) U (z, h) + lam * Tg m U (z, h)
  set Wm : (Fin n → Fin n → ℝ) → ℝ := fun N =>
    ‖realFun χf h N‖ ^ 2 * (Tv (m + 1) fun b i => realFun (bword b (U i)) h N) +
      lam * (Tv m fun b i => realFun (bword b (U i)) h N)
  have hWm : ∀ z : GL (Fin n) ℝ, Wm (toPi (z : Matrix (Fin n) (Fin n) ℝ)) = Wg z := by
    intro z
    simp only [Wm, Wg, realFun_toPi, Tg]
  have hcont : ContinuousOn Wm (unitSet n) :=
    (((continuousOn_realFun hχs h).norm.pow 2).mul (continuousOn_Tv (m + 1) hU h)).add
      ((continuousOn_Tv m hU h).const_smul lam)
  obtain ⟨N₀, hN₀, hmax⟩ := (isCompact_closedBall (c1 n) R).exists_isMaxOn
    ⟨c1 n, Metric.mem_closedBall_self (by linarith)⟩ (hcont.mono hR)
  have hU₀ : IsUnit (Matrix.of N₀) := hR hN₀
  set y₀ : GL (Fin n) ℝ := hU₀.unit
  have hy₀ : toPi (y₀ : Matrix (Fin n) (Fin n) ℝ) = N₀ := rfl
  have hy₀R : toPi (y₀ : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R := hN₀
  have hTm : Tg m U (y₀, h) ≤ S := hS y₀ hy₀R
  have hS0 : 0 ≤ S := (Tg_nonneg m U (y₀, h)).trans hTm
  have hχ₀ : χf (y₀, h) = ((β N₀ : ℝ) : ℂ) := rfl
  have hbound : Wg y₀ ≤ lam * (Ak (n := n) M m + 1) * S := by
    by_cases hz : β N₀ = 0
    · have : Wg y₀ = lam * Tg m U (y₀, h) := by
        simp only [Wg, hχ₀, hz, Complex.ofReal_zero, norm_zero]
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hTm hlam
      nlinarith [mul_nonneg hlam hA0]
    · have hball : N₀ ∈ Metric.ball (c1 n) R := by
        have h1 : N₀ ∈ Function.support β := hz
        rw [β.support_eq] at h1
        exact Metric.ball_subset_ball (show (r + R) / 2 ≤ R by linarith) h1
      have hJ : ∀ e : Idx n, J2 (fun t : ℝ => Wg (y₀ * expGL (t • Eb e))) (Wg y₀)
          ((2 * ⟪χf (y₀, h), bword [e] χf (y₀, h)⟫_ℝ) * Tg (m + 1) U (y₀, h) +
              ‖χf (y₀, h)‖ ^ 2 * bT (m + 1) U (y₀, h) e + lam * bT m U (y₀, h) e)
          ((2 * ‖bword [e] χf (y₀, h)‖ ^ 2 + 2 * ⟪χf (y₀, h), bword [e, e] χf (y₀, h)⟫_ℝ) *
              Tg (m + 1) U (y₀, h) +
            2 * ((2 * ⟪χf (y₀, h), bword [e] χf (y₀, h)⟫_ℝ) * bT (m + 1) U (y₀, h) e) +
            ‖χf (y₀, h)‖ ^ 2 * cT (m + 1) U (y₀, h) e + lam * cT m U (y₀, h) e) := by
        intro e
        exact ((J2_normSq hχs (Eb e) y₀ h).mul (J2_Tg (m + 1) hU e y₀ h)).add
          ((J2_Tg m hU e y₀ h).const_mul lam)
      have hloc : ∀ e : Idx n, IsLocalMax (fun t : ℝ => Wg (y₀ * expGL (t • Eb e))) 0 := by
        intro e
        have hc := (continuous_curve y₀ (Eb e)).continuousAt (x := 0)
        have h0 : toPi ((y₀ * expGL ((0 : ℝ) • Eb e) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = N₀ := by
          rw [mul_expGL_zero]
          exact hy₀
        rw [ContinuousAt, h0] at hc
        filter_upwards [Filter.mem_map.mp (hc (Metric.isOpen_ball.mem_nhds hball))] with t ht
        simp only [mul_expGL_zero]
        rw [← hWm, ← hWm]
        exact hmax (Metric.ball_subset_closedBall ht)
      have hneg : ∀ e : Idx n, _ ≤ (0 : ℝ) := fun e => (hJ e).nonpos (hloc e)
      have hχ1 : ‖χf (y₀, h)‖ ≤ 1 := by
        rw [hχ₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
        exact β.le_one
      obtain ⟨hd1, hd2⟩ := hD y₀ h hy₀R
      have hlow := sum_cW_ge m hU M hlap (y₀, h) (χf (y₀, h)) (fun e => bword [e] χf (y₀, h))
        (fun e => bword [e, e] χf (y₀, h)) hχ1 hd1 hd2
      have hsum : ∑ e : Idx n, ((2 * ‖bword [e] χf (y₀, h)‖ ^ 2 +
            2 * ⟪χf (y₀, h), bword [e, e] χf (y₀, h)⟫_ℝ) * Tg (m + 1) U (y₀, h) +
          2 * ((2 * ⟪χf (y₀, h), bword [e] χf (y₀, h)⟫_ℝ) * bT (m + 1) U (y₀, h) e) +
          ‖χf (y₀, h)‖ ^ 2 * cT (m + 1) U (y₀, h) e + lam * cT m U (y₀, h) e) ≤ 0 :=
        sum_nonpos fun e _ => hneg e
      have hT1 : Tg (m + 1) U (y₀, h) ≤ lam * Ak (n := n) M m * Tg m U (y₀, h) := by
        linarith
      have hχ2 : ‖χf (y₀, h)‖ ^ 2 ≤ 1 := by
        have := norm_nonneg (χf (y₀, h))
        nlinarith
      have hT1' := Tg_nonneg (m + 1) U (y₀, h)
      have : Wg y₀ ≤ Tg (m + 1) U (y₀, h) + lam * Tg m U (y₀, h) := by
        simp only [Wg]
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hTm (mul_nonneg hlam hA0)
      have h3 := mul_le_mul_of_nonneg_left hTm hlam
      nlinarith
  have hyR : toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R :=
    Metric.closedBall_subset_closedBall hrR.le hy
  have hβy : β (toPi (y : Matrix (Fin n) (Fin n) ℝ)) = 1 := β.one_of_mem_closedBall hy
  have hχy : ‖χf (y, h)‖ ^ 2 = 1 := by
    show ‖((β (toPi (y : Matrix (Fin n) (Fin n) ℝ)) : ℝ) : ℂ)‖ ^ 2 = 1
    rw [hβy]
    simp
  calc Tg (m + 1) U (y, h) ≤ Wg y := by
        simp only [Wg, hχy, one_mul]
        have := Tg_nonneg m U (y, h)
        nlinarith
    _ = Wm (toPi (y : Matrix (Fin n) (Fin n) ℝ)) := (hWm y).symm
    _ ≤ Wm N₀ := hmax hyR
    _ = Wg y₀ := hWm y₀
    _ ≤ lam * (Ak (n := n) M m + 1) * S := hbound

end StepThm

section Global

variable {ι : Type*} [Fintype ι]

theorem exists_ball_unitSet : ∃ R₀ : ℝ, 0 < R₀ ∧ Metric.closedBall (c1 n) R₀ ⊆ unitSet n := by
  have hc : c1 n ∈ unitSet n := toPi_mem (1 : GL (Fin n) ℝ)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_unitSet (c1 n) hc
  exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩

theorem bern_iter (M : ι → ι → ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hR : Metric.closedBall (c1 n) R₀ ⊆ unitSet n) : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ U : ι → Fn n, (∀ i, RealSmooth (U i)) → (∀ i, lapl (U i) = ∑ j, M i j • U j) →
        ∀ (h : GL (Fin n) FiniteAdeles) (S : ℝ),
          (∀ y : GL (Fin n) ℝ, toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
            Tg 0 U (y, h) ≤ S) →
          ∀ y : GL (Fin n) ℝ,
            toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) (R₀ / (m + 1)) →
              Tg m U (y, h) ≤ C * S
  | 0 => ⟨1, zero_le_one, fun U _ _ h S hS y hy => by
      rw [one_mul]
      exact hS y (by simpa using hy)⟩
  | m + 1 => by
    obtain ⟨C, hC0, hC⟩ := bern_iter M hR₀ hR m
    have hlt : R₀ / ((m + 1 : ℕ) + 1 : ℝ) < R₀ / (m + 1 : ℝ) := by
      apply div_lt_div_of_pos_left hR₀ (by positivity)
      push_cast
      linarith
    have hsub : Metric.closedBall (c1 n) (R₀ / (m + 1 : ℝ)) ⊆ unitSet n :=
      (Metric.closedBall_subset_closedBall (div_le_self hR₀.le (by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith))).trans hR
    obtain ⟨C', hC'0, hC'⟩ := bern_step (ι := ι) m M (by positivity) hlt hsub
    refine ⟨C' * C, mul_nonneg hC'0 hC0, fun U hU hlap h S hS y hy => ?_⟩
    rw [mul_assoc]
    exact hC' U hU hlap h (C * S) (fun z hz => hC U hU hlap h S hS z hz) y hy

theorem bword_ltr (g : GL (Fin n) ℝ) (f : Fn n) : ∀ b : List (Idx n),
    bword b (ltr g f) = ltr g (bword b f)
  | [] => rfl
  | a :: b => by rw [bword_cons, bword_cons, bword_ltr g f b, lieDeriv_ltr]

theorem ltr_sum (g : GL (Fin n) ℝ) {κ : Type*} (s : Finset κ) (F : κ → Fn n) :
    ltr g (∑ k ∈ s, F k) = ∑ k ∈ s, ltr g (F k) := by
  funext x
  simp only [ltr, Finset.sum_apply]

theorem lapl_ltr (g : GL (Fin n) ℝ) (f : Fn n) : lapl (ltr g f) = ltr g (lapl f) := by
  simp only [lapl, ltr_sum, bword_ltr]

theorem bern_global (M : ι → ι → ℂ) : ∃ R₀ : ℝ, 0 < R₀ ∧
    Metric.closedBall (c1 n) R₀ ⊆ unitSet n ∧ ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ U : ι → Fn n, (∀ i, RealSmooth (U i)) → (∀ i, lapl (U i) = ∑ j, M i j • U j) →
        ∀ (g : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (S : ℝ),
          (∀ y : GL (Fin n) ℝ, toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
            Tg 0 U (g * y, h) ≤ S) → Tg m U (g, h) ≤ C * S := by
  obtain ⟨R₀, hR₀, hR⟩ := exists_ball_unitSet (n := n)
  refine ⟨R₀, hR₀, hR, fun m => ?_⟩
  obtain ⟨C, hC0, hC⟩ := bern_iter M hR₀ hR m
  refine ⟨C, hC0, fun U hU hlap g h S hS => ?_⟩
  have hU' : ∀ i, RealSmooth (ltr g (U i)) := fun i => realSmooth_ltr (hU i) g
  have hlap' : ∀ i, lapl (ltr g (U i)) = ∑ j, M i j • ltr g (U j) := by
    intro i
    rw [lapl_ltr, hlap i, ltr_sum]
    rfl
  have key : ∀ k (z : GL (Fin n) ℝ), Tg k (fun i => ltr g (U i)) (z, h) = Tg k U (g * z, h) := by
    intro k z
    simp only [Tg, Tv, bword_ltr]
    rfl
  have h1 := hC (fun i => ltr g (U i)) hU' hlap' h S (fun y hy => by rw [key]; exact hS y hy) 1
    (by
      have : toPi ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = c1 n := rfl
      rw [this]
      exact Metric.mem_closedBall_self (by positivity))
  rw [key, mul_one] at h1
  exact h1

def hfun (M : Fin n → Fin n → ℝ) : ℝ :=
  1 + ∑ i, ∑ j, (|M i j| + |(Matrix.of M)⁻¹ i j|)

theorem realHeight_eq_hfun (y : GL (Fin n) ℝ) :
    realHeight y = hfun (toPi (y : Matrix (Fin n) (Fin n) ℝ)) := by
  simp only [realHeight, hfun, Matrix.coe_units_inv]
  rfl

theorem continuousOn_hfun : ContinuousOn (hfun (n := n)) (unitSet n) := by
  intro M hM
  have hdet : (Matrix.of M).det ≠ 0 := by
    have hM' : IsUnit (Matrix.of M) := hM
    exact (Matrix.isUnit_iff_isUnit_det _).mp hM' |>.ne_zero
  have hinv : ContinuousAt (fun N : Fin n → Fin n → ℝ => (Matrix.of N)⁻¹) M := by
    have := continuousAt_matrix_inv (Matrix.of M) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)
    exact this
  have hent : ∀ i j, ContinuousAt (fun N : Fin n → Fin n → ℝ => |N i j| + |(Matrix.of N)⁻¹ i j|) M :=
    fun i j => by
      have h1 : Continuous fun N : Fin n → Fin n → ℝ => N i j :=
        (continuous_apply j).comp (continuous_apply i)
      have h2 : ContinuousAt (fun N : Fin n → Fin n → ℝ => (Matrix.of N)⁻¹ i j) M :=
        (continuous_id.matrix_elem i j).continuousAt.comp hinv
      exact h1.continuousAt.abs.add h2.abs
  exact (continuousAt_const.add (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => hent i j)).continuousWithinAt

theorem exists_height_bound {R₀ : ℝ} (hR : Metric.closedBall (c1 n) R₀ ⊆ unitSet n) :
    ∃ Hm : ℝ, ∀ y : GL (Fin n) ℝ, toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
      realHeight y ≤ Hm := by
  obtain ⟨Hm, hHm⟩ := (isCompact_closedBall (c1 n) R₀).exists_bound_of_continuousOn
    (continuousOn_hfun.mono hR)
  exact ⟨Hm, fun y hy => by
    rw [realHeight_eq_hfun]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hHm _ hy)⟩

end Global

end Selberg.Automorphic.Reduce
