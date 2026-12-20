module

public import SelbergOrthogonality.Automorphic.RS.WhitBound
public import SelbergOrthogonality.Automorphic.JPSS.Coset
public import SelbergOrthogonality.Automorphic.RSGlobal.SmoothAuto

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Reduce (one_le_realHeight realHeight_mul_le realHeight_eq absSum Kf
  Kf_classes diagGL diagGL_inv ratGL wl bword)
open Selberg.Automorphic.Measure (aGL aGL_val Ksub)
open Selberg.Automorphic.Arch (expDiag)
open Selberg.Automorphic.RS

namespace Selberg.Automorphic.JPSS

open Selberg

variable {n : ℕ}

theorem diag_conj_colGL {R : Type*} [CommRing R] (d : Fin n → Rˣ) (j : Fin n) (x : Fin n → R) :
    (diagGL d)⁻¹ * colGL (j : ℕ) x * diagGL d =
      colGL (j : ℕ) (fun a => (((d a)⁻¹ : Rˣ) : R) * x a * d j) := by
  rw [diagGL_inv]
  refine Units.ext ?_
  ext r c
  simp only [Units.val_mul, coe_colGL, colM, colN, diagGL, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply, of_apply, Pi.inv_apply]
  by_cases hrc : r = c
  · subst hrc
    have h : ¬((r : ℕ) = j ∧ r < j) := fun h => by
      have h2 := h.2
      rw [Fin.lt_def] at h2
      omega
    simp [h]
  · by_cases h : (c : ℕ) = j ∧ r < j
    · obtain rfl : c = j := Fin.ext h.1
      simp [hrc, h]
    · simp [hrc, h]

def dPR (t : PosQ n) : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (dP t)

def dR (t : PosQ n) : Fin n → ℝˣ :=
  fun i => Units.map (algebraMap ℚ ℝ).toMonoidHom (Units.mk0 (t.1 i) (t.2 i).ne')

def dF (t : PosQ n) : Fin n → FiniteAdelesˣ :=
  fun i => Units.map (algebraMap ℚ FiniteAdeles).toMonoidHom (Units.mk0 (t.1 i) (t.2 i).ne')

theorem dR_val (t : PosQ n) (i : Fin n) : ((dR t i : ℝˣ) : ℝ) = (t.1 i : ℝ) := by
  simp [dR]

theorem dR_inv_val (t : PosQ n) (i : Fin n) : (((dR t i)⁻¹ : ℝˣ) : ℝ) = ((t.1 i : ℝ))⁻¹ := by
  rw [Units.val_inv_eq_inv_val, dR_val]

theorem dF_val (t : PosQ n) (i : Fin n) :
    ((dF t i : FiniteAdelesˣ) : FiniteAdeles) = algebraMap ℚ FiniteAdeles (t.1 i) := rfl

theorem dPR_eq (t : PosQ n) : dPR t = diagGL (dR t) := map_diagGL _ _

theorem ratGL_dP (t : PosQ n) : ratGL n (dP t) = diagGL (dF t) := map_diagGL _ _

theorem coe_dPR (t : PosQ n) :
    ((dPR t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = diagonal fun i => (t.1 i : ℝ) := by
  rw [dPR_eq]
  rfl

theorem coe_dPR_inv (t : PosQ n) :
    (((dPR t)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = diagonal fun i => ((t.1 i : ℝ))⁻¹ := by
  rw [dPR_eq, diagGL_inv]
  ext r c
  simp only [diagGL, Pi.inv_apply, diagonal_apply, dR_inv_val]

theorem phi_dP {φ : Fn n}
    (hrat : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n), φ (rationalPoint γ * g) = φ g)
    (t : PosQ n) (y : GL (Fin n) ℝ) (r : GL (Fin n) FiniteAdeles) :
    φ (y, ratGL n (dP t) * r) = φ ((dPR t)⁻¹ * y, r) := by
  rw [← hrat (dP t)⁻¹ (y, ratGL n (dP t) * r)]
  congr 1
  refine Prod.ext ?_ ?_
  · change Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (dP t)⁻¹ * y = _
    rw [map_inv]
    rfl
  · change ratGL n (dP t)⁻¹ * (ratGL n (dP t) * r) = r
    rw [map_inv, inv_mul_cancel_left]

def htQ (t : PosQ n) : ℕ := (∏ i, (t.1 i).num.natAbs) * ∏ i, (t.1 i).den

theorem natAbs_num_cast (t : PosQ n) (i : Fin n) :
    (((t.1 i).num.natAbs : ℕ) : ℚ) = ((t.1 i).num : ℚ) := by
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos]
  exact_mod_cast Rat.num_pos.mpr (t.2 i)

theorem htQ_pos (t : PosQ n) : 0 < htQ t := by
  refine Nat.mul_pos (prod_pos fun i _ => ?_) (prod_pos fun i _ => (t.1 i).den_pos)
  exact Int.natAbs_pos.mpr (Rat.num_pos.mpr (t.2 i)).ne'

theorem htQ_int (t : PosQ n) (a j : Fin n) :
    ∃ z : ℤ, (htQ t : ℚ) * (t.1 j / t.1 a) = z := by
  obtain ⟨E, hE⟩ : (t.1 a).num.natAbs * (t.1 j).den ∣ htQ t :=
    Nat.mul_dvd_mul (dvd_prod_of_mem _ (mem_univ a)) (dvd_prod_of_mem _ (mem_univ j))
  refine ⟨E * (t.1 j).num * (t.1 a).den, ?_⟩
  rw [hE]
  have ha : ((t.1 a).num : ℚ) ≠ 0 := by exact_mod_cast (Rat.num_pos.mpr (t.2 a)).ne'
  have hja : t.1 j / t.1 a = ((t.1 j).num / (t.1 j).den) / ((t.1 a).num / (t.1 a).den) := by
    rw [Rat.num_div_den, Rat.num_div_den]
  rw [hja]
  push_cast
  rw [natAbs_num_cast]
  have hdj : ((t.1 j).den : ℚ) ≠ 0 := by exact_mod_cast (t.1 j).den_ne_zero
  have hda : ((t.1 a).den : ℚ) ≠ 0 := by exact_mod_cast (t.1 a).den_ne_zero
  field_simp

theorem le_htQ (t : PosQ n) (i : Fin n) : (t.1 i : ℝ) ≤ htQ t ∧ ((t.1 i : ℝ))⁻¹ ≤ htQ t := by
  have hn0 : ∀ k, 0 < (t.1 k).num.natAbs := fun k =>
    Int.natAbs_pos.mpr (Rat.num_pos.mpr (t.2 k)).ne'
  have hN : (t.1 i).num.natAbs ≤ htQ t :=
    Nat.le_of_dvd (htQ_pos t) ((dvd_prod_of_mem (fun k => (t.1 k).num.natAbs) (mem_univ i)).trans
      (Dvd.intro _ rfl))
  have hD : (t.1 i).den ≤ htQ t :=
    Nat.le_of_dvd (htQ_pos t) ((dvd_prod_of_mem (fun k => (t.1 k).den) (mem_univ i)).trans
      (Dvd.intro_left _ rfl))
  have hn : (1 : ℝ) ≤ (t.1 i).num.natAbs := by exact_mod_cast hn0 i
  have hd : (1 : ℝ) ≤ (t.1 i).den := by exact_mod_cast (t.1 i).den_pos
  have hq : (t.1 i : ℝ) = ((t.1 i).num.natAbs : ℝ) / (t.1 i).den := by
    have e := natAbs_num_cast t i
    have e2 : ((t.1 i : ℚ) : ℝ) = (((t.1 i).num.natAbs : ℚ) / (t.1 i).den : ℚ) := by
      rw [e, Rat.num_div_den]
    rw [e2]
    push_cast
    rfl
  rw [hq, inv_div]
  constructor
  · calc ((t.1 i).num.natAbs : ℝ) / (t.1 i).den ≤ (t.1 i).num.natAbs := div_le_self (by positivity) hd
      _ ≤ _ := by exact_mod_cast hN
  · calc ((t.1 i).den : ℝ) / (t.1 i).num.natAbs ≤ (t.1 i).den := div_le_self (by positivity) hn
      _ ≤ _ := by exact_mod_cast hD

theorem absSum_diagonal (v : Fin n → ℝ) : absSum (diagonal v) = ∑ i, |v i| := by
  unfold absSum
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by simp [diagonal_apply_ne _ (Ne.symm hj)]) (by simp)]
  simp

theorem realHeight_dPR_inv_le (t : PosQ n) : realHeight (dPR t)⁻¹ ≤ 1 + 2 * n * htQ t := by
  rw [realHeight_eq, inv_inv, coe_dPR_inv, coe_dPR, absSum_diagonal, absSum_diagonal]
  have h1 : ∑ i, |((t.1 i : ℝ))⁻¹| ≤ n * htQ t := by
    calc ∑ i, |((t.1 i : ℝ))⁻¹| ≤ ∑ _i : Fin n, (htQ t : ℝ) := sum_le_sum fun i _ => by
          rw [abs_of_pos (inv_pos.mpr (by exact_mod_cast t.2 i))]
          exact (le_htQ t i).2
      _ = n * htQ t := by simp
  have h2 : ∑ i, |(t.1 i : ℝ)| ≤ n * htQ t := by
    calc ∑ i, |(t.1 i : ℝ)| ≤ ∑ _i : Fin n, (htQ t : ℝ) := sum_le_sum fun i _ => by
          rw [abs_of_pos (by exact_mod_cast t.2 i)]
          exact (le_htQ t i).1
      _ = n * htQ t := by simp
  linarith

theorem perR_dP {φ : Fn n}
    (hrat : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n), φ (rationalPoint γ * g) = φ g)
    {M : ℕ} {r : GL (Fin n) FiniteAdeles} (hP : PerR M fun y => φ (y, r)) (t : PosQ n) :
    PerR (M * htQ t) fun y => φ (y, ratGL n (dP t) * r) := by
  intro j k y
  simp only [phi_dP hrat]
  rcases lt_or_ge j n with hj | hj
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin n, (j' : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
    have e : (dPR t)⁻¹ * (colGL (j' : ℕ) (((M * htQ t : ℕ) : ℝ) • intV k) * y) =
        ((diagGL (dR t))⁻¹ * colGL (j' : ℕ) (((M * htQ t : ℕ) : ℝ) • intV k) * diagGL (dR t)) *
          ((dPR t)⁻¹ * y) := by
      rw [dPR_eq]
      group
    rw [e, diag_conj_colGL]
    choose z hz using fun a => htQ_int t a j'
    have e2 : (fun a => (((dR t a)⁻¹ : ℝˣ) : ℝ) * ((((M * htQ t : ℕ) : ℝ) • intV k) a) * dR t j') =
        (M : ℝ) • intV fun a => z a * k a := by
      funext a
      have hza := congrArg (fun q : ℚ => (q : ℝ)) (hz a)
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] at hza
      have ha : (t.1 a : ℝ) ≠ 0 := by exact_mod_cast (t.2 a).ne'
      simp only [dR_val, dR_inv_val, Pi.smul_apply, smul_eq_mul, intV, Int.cast_mul]
      rw [← hza]
      push_cast
      field_simp
    rw [e2]
    exact hP j' _ _
  · rw [colGL_of_le hj, one_mul]

theorem expDiag_eq_aGL (y : Fin n → ℝ) : expDiag y = aGL fun i => Real.exp (y i) := by
  refine Units.ext ?_
  rw [aGL_val fun i => (Real.exp_pos _).ne']
  rfl

theorem Ecol_mul_le (M D : ℕ) (hD : 1 ≤ D) : Ecol n (M * D) ≤ Ecol n M * D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have e : Ecol n M * D - Ecol n (M * D) = ((D : ℝ) - 1) * (1 + 2 * (n : ℝ) ^ 2) := by
    unfold Ecol
    push_cast
    ring
  nlinarith [sq_nonneg (n : ℝ)]

structure WordOK (φ : Fn n) : Prop where
  auto : RSGlobal.IsSmoothAuto φ
  bw : ∀ b : List (Cusp.Idx n), RSGlobal.IsSmoothAuto (bword b φ)
  lw : ∀ (k : GL (Fin n) ℝ) (L : List (Fin n × Fin n)), RSGlobal.IsSmoothAuto (lieW k L φ)
  bound : ∀ t : Finset (GL (Fin n) FiniteAdeles), ∃ N : ℕ, ∀ r ∈ t, ∀ m : ℕ,
    (2 ≤ n ∨ m = 0) → ∀ b ∈ wl m, ∃ C : ℝ, ∀ g, ‖bword b φ (g, r)‖ ≤ C * realHeight g ^ N

theorem WordOK.of_rep {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) {φ : Fn n}
    (hφ : φ ∈ V) : WordOK φ :=
  ⟨(hVW.1 φ hφ).toSmoothAuto, fun b => (hVW.1 _ (bword_mem hVW.2.1.2.2 hφ b)).toSmoothAuto,
    fun k L => (hVW.1 _ (lieW_mem hVW.2.1.2.2 hφ k L)).toSmoothAuto, exists_wordBound hVW hφ⟩

theorem WordOK.whitOK {φ : Fn n} (hφ : WordOK φ) : WhitOK φ :=
  ⟨hφ.auto.rational, hφ.auto.locallyConstant, hφ.auto.realSmooth.continuous⟩

theorem whit_decay_dP_of {φ : Fn n} (hφ : WordOK φ) : ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, ∀ (t : PosQ n) (y : Fin n → ℝ), ∀ k ∈ Ksub n,
      ∀ κ ∈ Kf n, ‖whit φ (expDiag y * k, ratGL n (dP t) * κ)‖ *
        ∏ i : Fin n, ∏ j : Fin n,
          (if (j : ℕ) = i + 1 then (1 + Real.exp (y i - y j)) ^ M else 1) ≤
          C * (htQ t : ℝ) ^ N * realHeight (expDiag y) ^ N := by
  have hφA := hφ.auto
  have hφw := hφ.whitOK
  obtain ⟨U, hU, hinv⟩ := hφA.locallyConstant
  obtain ⟨tt, -, ht⟩ := Kf_classes hU
  obtain ⟨N, hNb⟩ := hφ.bound tt
  choose Mr hMr hPr using fun r => perR_of hφw r
  refine ⟨N * n + N, fun M => ?_⟩
  have hB : ∀ r ∈ tt, ∀ b : List (Cusp.Idx n), (∃ S ∈ (Pset n).powerset, b ∈ wl (M * S.card)) →
      ∃ C : ℝ, ∀ g, ‖bword b φ (g, r)‖ ≤ C * realHeight g ^ N := by
    rintro r hr b ⟨S, hS, hb⟩
    exact hNb r hr _ (cond_Pset M S hS) b hb
  choose! B hB using hB
  have hv : 0 ≤ vT n := measureReal_nonneg
  set c : GL (Fin n) FiniteAdeles → ℝ := fun r => Ccore n M (B r) *
      (vT n * Ecol n (Mr r) ^ N) ^ n * (1 + 2 * (n : ℝ)) ^ N * (1 + 2 * (n : ℝ) ^ 2) ^ N with hc
  have hc0 : ∀ r, 0 ≤ c r := fun r => by
    have h1 := Ccore_nonneg n M (B r)
    have h2 := Ecol_nonneg n (Mr r)
    simp only [hc]
    positivity
  refine ⟨∑ r ∈ tt, c r, ?_⟩
  intro t y k hk κ hκ
  have hk' : IsOrthogonal k := hk
  obtain ⟨r, hr, hu⟩ := ht κ hκ
  obtain ⟨a, ha_def⟩ : ∃ a : Fin n → ℝ, a = fun i => Real.exp (y i) := ⟨_, rfl⟩
  have ha : ∀ i, 0 < a i := fun i => by rw [ha_def]; exact Real.exp_pos _
  have hexp : expDiag y = aGL a := by rw [expDiag_eq_aGL, ha_def]
  have hD1 : (1 : ℝ) ≤ htQ t := by exact_mod_cast htQ_pos t
  have hP := perR_dP hφA.rational (hPr r) t
  have hP0 : 0 < Mr r * htQ t := Nat.mul_pos (hMr r) (htQ_pos t)
  have hW : whit φ (expDiag y * k, ratGL n (dP t) * κ) =
      whitR (Mr r * htQ t) (fun z => φ (z, ratGL n (dP t) * r)) (aGL a * k) := by
    have e : ratGL n (dP t) * κ = (ratGL n (dP t) * r) * (r⁻¹ * κ) := by group
    rw [e, whit_mem hinv (expDiag y * k, ratGL n (dP t) * r) hu, hexp]
    exact whit_eq (hφA.realSmooth.continuous _) hP0 hP
  set Q : ℝ := realHeight (dPR t)⁻¹ ^ N with hQ
  have hQ0 : 0 ≤ Q := pow_nonneg (realHeight_pos _).le N
  have hbw : ∀ S ∈ (Pset n).powerset, ∀ b ∈ wl (M * S.card), ∀ g,
      ‖bword b φ (g, ratGL n (dP t) * r)‖ ≤ B r b * Q * realHeight g ^ N := by
    intro S hS b hb g
    rw [phi_dP (hφ.bw b).rational]
    have hb1 := hB r hr b ⟨S, hS, hb⟩
    have hB0 : 0 ≤ B r b := (mul_nonneg_iff_of_pos_right (pow_pos (realHeight_pos 1) N)).mp
      ((norm_nonneg _).trans (hb1 1))
    refine (hb1 _).trans ?_
    rw [mul_assoc, hQ, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (realHeight_pos _).le (realHeight_mul_le _ _) N) hB0
  have core := whit_core hφA.realSmooth hP0 hP
    (fun k L => (hφ.lw k L).moderate _) hQ0 hbw ha hk'
  have hprod : (∏ i : Fin n, ∏ j : Fin n,
      (if (j : ℕ) = i + 1 then (1 + Real.exp (y i - y j)) ^ M else 1)) =
        ∏ p ∈ Pset n, (1 + a p.1 / a p.2) ^ M := by
    rw [← prod_Pset, ha_def]
    simp only [Real.exp_sub]
  have hC0 := Ccore_nonneg n M (B r)
  have hX : (vT n * Ecol n (Mr r * htQ t) ^ N) ^ n ≤
      (vT n * Ecol n (Mr r) ^ N) ^ n * (htQ t : ℝ) ^ (N * n) := by
    have h1 : Ecol n (Mr r * htQ t) ≤ Ecol n (Mr r) * htQ t := Ecol_mul_le _ _ (htQ_pos t)
    calc (vT n * Ecol n (Mr r * htQ t) ^ N) ^ n ≤ (vT n * (Ecol n (Mr r) * htQ t) ^ N) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hv (pow_nonneg (Ecol_nonneg _ _) _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Ecol_nonneg _ _) h1 N) hv) n
      _ = _ := by ring
  have hX0 : 0 ≤ (vT n * Ecol n (Mr r) ^ N) ^ n * (htQ t : ℝ) ^ (N * n) := by
    have := Ecol_nonneg n (Mr r)
    positivity
  have hQle : Q ≤ (1 + 2 * (n : ℝ)) ^ N * (htQ t : ℝ) ^ N := by
    rw [hQ, ← mul_pow]
    refine pow_le_pow_left₀ (realHeight_pos _).le ((realHeight_dPR_inv_le t).trans ?_) N
    nlinarith
  have hR := realHeight_aGL_mul_le (a := a) hk' N
  rw [hW, hprod, hexp]
  calc _ ≤ _ := core
    _ ≤ Ccore n M (B r) * ((vT n * Ecol n (Mr r) ^ N) ^ n * (htQ t : ℝ) ^ (N * n)) *
          ((1 + 2 * (n : ℝ)) ^ N * (htQ t : ℝ) ^ N) *
          (realHeight (aGL a) ^ N * (1 + 2 * (n : ℝ) ^ 2) ^ N) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hX hC0) hQle hQ0
          (mul_nonneg hC0 hX0)) hR (pow_nonneg (realHeight_pos _).le N)
          (mul_nonneg (mul_nonneg hC0 hX0) (by positivity))
    _ = c r * (htQ t : ℝ) ^ (N * n + N) * realHeight (aGL a) ^ N := by
        simp only [hc]
        ring
    _ ≤ c r * (htQ t : ℝ) ^ (N * n + N) * realHeight (aGL a) ^ (N * n + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_realHeight _) (by omega))
          (mul_nonneg (hc0 r) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (single_le_sum (fun r _ => hc0 r) hr) (by positivity))
          (pow_nonneg (realHeight_pos _).le _)

theorem whit_decay_dP {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) {φ : Fn n}
    (hφ : φ ∈ V) : ∃ N : ℕ, ∀ M : ℕ, ∃ C : ℝ, ∀ (t : PosQ n) (y : Fin n → ℝ), ∀ k ∈ Ksub n,
      ∀ κ ∈ Kf n, ‖whit φ (expDiag y * k, ratGL n (dP t) * κ)‖ *
        ∏ i : Fin n, ∏ j : Fin n,
          (if (j : ℕ) = i + 1 then (1 + Real.exp (y i - y j)) ^ M else 1) ≤
          C * (htQ t : ℝ) ^ N * realHeight (expDiag y) ^ N :=
  whit_decay_dP_of (WordOK.of_rep hVW hφ)

theorem dF_inv_val (t : PosQ n) (i : Fin n) :
    (((dF t i)⁻¹ : FiniteAdelesˣ) : FiniteAdeles) = algebraMap ℚ FiniteAdeles (t.1 i)⁻¹ := by
  rw [dF, ← map_inv, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
  rfl

theorem whit_dP_support {φ : Fn n} (hφ : WhitOK φ) : ∃ L : ℕ, 0 < L ∧
    ∀ (t : PosQ n) (g : GL (Fin n) ℝ), ∀ κ ∈ Kf n, whit φ (g, ratGL n (dP t) * κ) ≠ 0 →
      ∀ i j : Fin n, (j : ℕ) = i + 1 → ∃ z : ℕ, 0 < z ∧ (L : ℚ) * (t.1 i / t.1 j) = z := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  obtain ⟨tt, -, ht⟩ := Kf_classes hU
  choose Mr hMr hMk using fun r => exists_colPeriod U hU r
  refine ⟨∏ r ∈ tt, Mr r, prod_pos fun r _ => hMr r, ?_⟩
  intro t g κ hκ hW i j hij
  obtain ⟨r, hr, hu⟩ := ht κ hκ
  obtain ⟨E, hE⟩ : Mr r ∣ ∏ r ∈ tt, Mr r := dvd_prod_of_mem _ hr
  set L := ∏ r ∈ tt, Mr r with hLdef
  set x : ℚ := (L : ℚ) * (t.1 i / t.1 j) with hx
  have hti := t.2 i
  have htj := t.2 j
  have hL0 : (0 : ℚ) < L := by exact_mod_cast prod_pos fun r _ => hMr r
  have hx0 : 0 < x := mul_pos hL0 (div_pos hti htj)
  set q : Fin n → ℚ := Pi.single i x with hq
  set X := colGL (j : ℕ) (fun a => algebraMap ℚ FiniteAdeles (q a)) with hXdef
  have e1 : (ratGL n (dP t))⁻¹ * X * ratGL n (dP t) =
      colGL (j : ℕ) (intAf (fun a => (E : ℤ) * (Pi.single i 1 : Fin n → ℤ) a) (Mr r)) := by
    rw [hXdef, ratGL_dP, diag_conj_colGL]
    congr 1
    funext a
    rw [dF_inv_val, dF_val, ← map_mul, ← map_mul, intAf, ← map_intCast (algebraMap ℚ FiniteAdeles)]
    congr 1
    by_cases hai : a = i
    · subst hai
      simp only [hq, Pi.single_eq_same, hx, mul_one]
      push_cast
      rw [← Nat.cast_mul, ← hE]
      field_simp
    · simp [hq, Pi.single_eq_of_ne hai]
  have hw : (ratGL n (dP t) * κ)⁻¹ * X * (ratGL n (dP t) * κ) ∈ U := by
    have e2 : (ratGL n (dP t) * κ)⁻¹ * X * (ratGL n (dP t) * κ) =
        (r⁻¹ * κ)⁻¹ * (r⁻¹ * ((ratGL n (dP t))⁻¹ * X * ratGL n (dP t)) * r) * (r⁻¹ * κ) := by
      group
    rw [e2, e1]
    exact U.mul_mem (U.mul_mem (U.inv_mem hu) (hMk r _ _)) hu
  have key := whit_rat hφ (j : ℕ) q (g, ratGL n (dP t) * κ)
  have e3 : X * (ratGL n (dP t) * κ) =
      (ratGL n (dP t) * κ) * ((ratGL n (dP t) * κ)⁻¹ * X * (ratGL n (dP t) * κ)) := by group
  change whit φ (g, X * (ratGL n (dP t) * κ)) = _ at key
  rw [e3, whit_mem hinv (g, ratGL n (dP t) * κ) hw] at key
  have hq' : (fun a => ((q a : ℚ) : ℝ)) = Pi.single i (x : ℝ) := by
    funext a
    by_cases hai : a = i
    · subst hai
      simp [hq]
    · simp [hq, Pi.single_eq_of_ne hai]
  rw [hq', chi, lin_single hij] at key
  have hchi : Complex.exp (2 * Real.pi * Complex.I * (((x : ℝ) : ℝ) : ℂ)) = 1 := by
    have h1 : (Complex.exp (2 * Real.pi * Complex.I * (((x : ℝ) : ℝ) : ℂ)) - 1) *
        whit φ (g, ratGL n (dP t) * κ) = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hW)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hchi
  have hxm : (x : ℝ) = m := by
    have h2 : (2 * Real.pi * Complex.I) * (((x : ℝ) : ℝ) : ℂ) = (2 * Real.pi * Complex.I) * (m : ℂ) := by
      rw [hm]
      ring
    have h3 := mul_left_cancel₀ Complex.two_pi_I_ne_zero h2
    exact_mod_cast h3
  have hxm' : x = m := by exact_mod_cast hxm
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := hxm' ▸ hx0
    exact_mod_cast this
  refine ⟨m.toNat, by omega, ?_⟩
  rw [hxm']
  exact_mod_cast (Int.toNat_of_nonneg hm0.le).symm

end Selberg.Automorphic.JPSS
