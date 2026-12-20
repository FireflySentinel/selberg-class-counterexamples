module

public import SelbergOrthogonality.Automorphic.JPSS.WhitRat
public import SelbergOrthogonality.Automorphic.JPSS.Integral
public import SelbergOrthogonality.Automorphic.RS.Parseval

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Selberg.Automorphic.Cusp Selberg.Automorphic.RS
open Selberg.Automorphic.Measure
open scoped ComplexConjugate Pointwise

namespace Selberg.Automorphic.JPSS

variable {m : ℕ}

theorem Hj_zero_eq_unipSub : Hj (n := m) 0 = unipSub ℚ m := by
  ext γ
  rw [mem_Hj, mem_unipSub]
  constructor
  · intro h
    exact ⟨fun i j hij => h.zero_of_lt (Nat.zero_le _) hij, fun i => h.diag (Nat.zero_le _)⟩
  · rintro ⟨h1, h2⟩ r c _ hc
    rcases eq_or_lt_of_le hc with e | e
    · subst e
      rw [h2, ite_eq_left rfl]
    · rw [h1 e, ite_eq_right (ne_of_gt e)]

theorem real_univ_torus {k : ℕ} : (volume : Measure (UnitAddTorus (Fin k))).real Set.univ = 1 := by
  rw [volume_torus_eq]
  simp [Measure.real]

theorem norm_mean_le {k : ℕ} {H : (Fin k → ℝ) → ℂ} {b : ℝ} (hb : 0 ≤ b) (hH : ∀ z, ‖H z‖ ≤ b) :
    ‖mean H‖ ≤ b := by
  unfold mean
  split_ifs with h
  · have := torusAvg_norm_le (G := fun x => H (((Classical.choose h : ℕ) : ℝ) • x)) (B := b)
      fun a _ => hH _
    rwa [real_univ_torus, mul_one] at this
  · simpa using hb

theorem mean_mul_conj {k N : ℕ} {H : (Fin k → ℝ) → ℂ} (hc : Continuous H) (hN : 0 < N)
    (hp : PerN N H) (c : ℂ) : mean (fun z => c * conj (H z)) = c * conj (mean H) := by
  have hc' : Continuous fun z => c * conj (H z) :=
    continuous_const.mul (Complex.continuous_conj.comp hc)
  have hp' : PerN N fun z => c * conj (H z) := fun l x => by
    have h := hp l x
    simp only at h ⊢
    rw [h]
  rw [mean_eq hc' hN hp', mean_eq hc hN hp]
  unfold torusAvg
  rw [integral_const_mul, integral_conj]

theorem conj_chi {n : ℕ} (j : ℕ) (z : Fin n → ℝ) : conj (chi j z) = chi j (-z) := by
  rw [chi, chi, ← Complex.exp_conj, lin_neg]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem sA_succ (φ : AdelicGL m → ℂ) (d : ℕ) (x : AdelicGL m) :
    sA φ (d + 1) x = mean fun z => sA φ d (colGL (m - 1 - d) z * x.1, x.2) * chi (m - 1 - d) z :=
  rfl

theorem sA_colGL_real {φ : AdelicGL m → ℂ} (hφ : WhitOK φ) {d : ℕ} (hd : d ≤ m) {c : ℕ}
    (hc : m - d ≤ c) (a : Fin m → ℝ) (x : AdelicGL m) :
    sA φ d (colGL c a * x.1, x.2) = chi c (-a) * sA φ d x := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ x.2
  have I := inv_stage hM hP (hφ.cont x.2) d hd
  simp only [sA]
  rw [mstage_eq hM hP (hφ.cont x.2) d hd, I.eqv c hc a]

theorem norm_sA_le {φ : AdelicGL m → ℂ} {β : AdelicGL m → ℝ}
    (hβ : ∀ c a x, β (colGL c a * x.1, x.2) = β x) (hφβ : ∀ x, ‖φ x‖ ≤ β x) :
    ∀ d x, ‖sA φ d x‖ ≤ β x
  | 0, x => hφβ x
  | d + 1, x => by
    rw [sA_succ]
    refine norm_mean_le ((norm_nonneg _).trans (hφβ x)) fun z => ?_
    rw [norm_mul, norm_chi, mul_one]
    have := norm_sA_le hβ hφβ d (colGL (m - 1 - d) z * x.1, x.2)
    rwa [hβ] at this

section algebra

open Selberg.Automorphic.Arch

variable {G : AdelicGL m → ℂ}

theorem colGL_mem_Hj0 (c : ℕ) (q : Fin m → ℚ) : colGL c q ∈ Hj (n := m) 0 := by
  rw [mem_Hj]
  intro r c' _ hc'
  have hle := Fin.le_def.mp hc'
  have h0 : colN c q r c' = 0 := by
    simp only [colN, Matrix.of_apply]
    split_ifs with h
    · omega
    · rfl
  rw [coe_colGL, colM, Matrix.add_apply, h0, add_zero, Matrix.one_apply]

theorem rat_colGL_G (hΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, G (γ • x) = G x) (c : ℕ) (q : Fin m → ℚ)
    (y : GL (Fin m) ℝ) (h : GL (Fin m) FiniteAdeles) :
    G (y, colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * h) =
      G (colGL c (fun r => -(q r : ℝ)) * y, h) := by
  have e : ((y, colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * h) : AdelicGL m) =
      colGL c q • (colGL c (fun r => -(q r : ℝ)) * y, h) := by
    rw [smul_def, rationalPoint_colGL, Prod.mk_mul_mk, ← mul_assoc, colGL_mul]
    congr 1
    have : ((fun r => (q r : ℝ)) + fun r => -(q r : ℝ)) = 0 := by
      funext r
      simp
    rw [this, colGL_zero, one_mul]
  rw [e, hΓ _ (colGL_mem_Hj0 c q)]

theorem exists_per (hΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, G (γ • x) = G x)
    (U : Subgroup (GL (Fin m) FiniteAdeles)) (hU : IsOpen (U : Set (GL (Fin m) FiniteAdeles)))
    (hUG : ∀ x, ∀ u ∈ U, G (x.1, x.2 * u) = G x) (h : GL (Fin m) FiniteAdeles) :
    ∃ M : ℕ, 0 < M ∧ ∀ (c : ℕ) (k : Fin m → ℤ) (y : GL (Fin m) ℝ),
      G (colGL c ((M : ℝ) • intV k) * y, h) = G (y, h) := by
  obtain ⟨M, hM, hper⟩ := exists_colPeriod U hU h
  refine ⟨M, hM, fun c k y => ?_⟩
  have e1 := rat_colGL_G hΓ c (fun r => ((M * (-k r) : ℤ) : ℚ)) y h
  have e2 : (fun r => -(((M * (-k r) : ℤ) : ℚ) : ℝ)) = (M : ℝ) • intV k := by
    funext r
    simp [intV]
  have e3 : (fun r => algebraMap ℚ FiniteAdeles (((M * (-k r) : ℤ) : ℚ))) = intAf (-k) M := by
    funext r
    simp [intAf]
  rw [e2, e3] at e1
  rw [← e1]
  have e4 : colGL c (intAf (-k) M) * h = h * (h⁻¹ * colGL c (intAf (-k) M) * h) := by group
  rw [e4]
  exact hUG (y, h) _ (hper c (-k))

theorem exists_per_Kf (hΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, G (γ • x) = G x)
    (U : Subgroup (GL (Fin m) FiniteAdeles)) (hU : IsOpen (U : Set (GL (Fin m) FiniteAdeles)))
    (hUG : ∀ x, ∀ u ∈ U, G (x.1, x.2 * u) = G x) :
    ∃ M : ℕ, 0 < M ∧ ∀ κ ∈ Reduce.Kf m, ∀ (c : ℕ) (k : Fin m → ℤ) (y : GL (Fin m) ℝ),
      G (colGL c ((M : ℝ) • intV k) * y, κ) = G (y, κ) := by
  classical
  obtain ⟨t, -, ht⟩ := Reduce.Kf_classes (n := m) hU
  choose M hM hMp using fun h : GL (Fin m) FiniteAdeles => exists_per hΓ U hU hUG h
  refine ⟨∏ i ∈ t, M i, Finset.prod_pos fun i _ => hM i, fun κ hκ c k y => ?_⟩
  obtain ⟨i, hi, hiu⟩ := ht κ hκ
  have eκ : κ = i * (i⁻¹ * κ) := by group
  have e : ((∏ i ∈ t, M i : ℕ) : ℝ) • intV k =
      (M i : ℝ) • intV (fun r => ((∏ i' ∈ t.erase i, M i' : ℕ) : ℤ) * k r) := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, intV]
    rw [← Finset.mul_prod_erase t M hi]
    push_cast
    ring
  rw [eκ, hUG (colGL c (((∏ i ∈ t, M i : ℕ) : ℝ) • intV k) * y, i) _ hiu, hUG (y, i) _ hiu, e,
    hMp i c _ y]

def pc (c : ℕ) (u : OffIdx m → ℝ) : Fin m → ℝ := fun r =>
  if h : (r : ℕ) < c ∧ c < m then
    u ⟨TIdx.mk r ⟨c, h.2⟩ (show r < (⟨c, h.2⟩ : Fin m) from h.1).le,
      (show r < (⟨c, h.2⟩ : Fin m) from h.1).ne⟩
  else 0

def hiC (c : ℕ) (u : OffIdx m → ℝ) : OffIdx m → ℝ := fun q => if c ≤ (q.1.col : ℕ) then u q else 0

def loC (c : ℕ) (u : OffIdx m → ℝ) : OffIdx m → ℝ := fun q => if (q.1.col : ℕ) < c then u q else 0

theorem pc_apply {c r : Fin m} (h : r < c) (u : OffIdx m → ℝ) :
    pc c u r = u ⟨TIdx.mk r c h.le, h.ne⟩ := by
  unfold pc
  rw [dite_eq_left (show (r : ℕ) < c ∧ (c : ℕ) < m from ⟨h, c.2⟩)]

theorem nMatU_eq_sum (u : OffIdx m → ℝ) :
    nMatU u = 1 + ∑ c : Fin m, colN (c : ℕ) (pc c u) := by
  ext r s
  rw [Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_single s]
  · have hL : nMatU u r s =
        if h : r < s then u ⟨TIdx.mk r s h.le, h.ne⟩ else if r = s then 1 else 0 := rfl
    rw [hL, Matrix.one_apply]
    simp only [colN, Matrix.of_apply, true_and]
    by_cases h : r < s
    · rw [dite_eq_left h, ite_eq_right h.ne, zero_add,
        ite_eq_left (show (r : ℕ) < s from h), pc_apply h]
    · rw [dite_eq_right h, ite_eq_right (show ¬ (r : ℕ) < s from h), add_zero]
  · intro c _ hc
    simp only [colN, Matrix.of_apply]
    rw [ite_eq_right (fun h => hc (Fin.ext h.1.symm))]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem pc_hiC (c c' : ℕ) (u : OffIdx m → ℝ) :
    pc c' (hiC c u) = if c ≤ c' then pc c' u else 0 := by
  funext r
  unfold pc hiC
  split_ifs <;> first | rfl | simp_all

theorem pc_loC (c c' : ℕ) (u : OffIdx m → ℝ) :
    pc c' (loC c u) = if c' < c then pc c' u else 0 := by
  funext r
  unfold pc loC
  split_ifs <;> first | rfl | simp_all

theorem sum_col_eq (c : ℕ) (X : ℕ → Matrix (Fin m) (Fin m) ℝ) (hX : ∀ c, m ≤ c → X c = 0) :
    ∑ c' : Fin m, (if (c' : ℕ) = c then X c' else 0) = X c := by
  by_cases hc : c < m
  · rw [Finset.sum_eq_single ⟨c, hc⟩]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (Fin.ext e))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hX c (not_lt.mp hc)]
    exact Finset.sum_eq_zero fun c' _ => ite_eq_right (fun e => by have := c'.2; omega)

theorem nMatU_hiC (c : ℕ) (u : OffIdx m → ℝ) :
    nMatU (hiC c u) = nMatU (hiC (c + 1) u) * colM c (pc c u) := by
  rw [nMatU_eq_sum, nMatU_eq_sum]
  simp only [pc_hiC]
  have hz : ∀ (c' : Fin m) (d : ℕ), colN (c' : ℕ) (if d ≤ (c' : ℕ) then pc c' u else 0) =
      if d ≤ (c' : ℕ) then colN (c' : ℕ) (pc c' u) else 0 := fun c' d => by
    split_ifs
    · rfl
    · exact colN_zero _
  simp only [hz]
  set H1 := ∑ c' : Fin m, (if c + 1 ≤ (c' : ℕ) then colN (c' : ℕ) (pc c' u) else 0) with hH1
  set Xc := colN c (pc c u) with hXc
  have hsplit : ∑ c' : Fin m, (if c ≤ (c' : ℕ) then colN (c' : ℕ) (pc c' u) else 0) = H1 + Xc := by
    rw [hXc, ← sum_col_eq c (fun c' => colN c' (pc c' u)) (fun c' hc' => colN_of_le hc' _), hH1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases h1 : c + 1 ≤ (c' : ℕ)
    · rw [ite_eq_left (by omega : c ≤ (c' : ℕ)), ite_eq_left h1,
        ite_eq_right (by omega : ¬ (c' : ℕ) = c), add_zero]
    · by_cases h2 : (c' : ℕ) = c
      · rw [ite_eq_left (by omega : c ≤ (c' : ℕ)), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (by omega : ¬ c ≤ (c' : ℕ)), ite_eq_right h1, ite_eq_right h2, add_zero]
  have hcross : H1 * Xc = 0 := by
    rw [hH1, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c' _ => ?_
    split_ifs with h
    · exact colN_mul_colN_gt (by omega) _ _
    · exact Matrix.zero_mul _
  rw [colM, hsplit, show (1 + H1) * (1 + Xc) = 1 + (H1 + Xc) + H1 * Xc by noncomm_ring, hcross,
    add_zero]

theorem nMatU_split (j : ℕ) (u : OffIdx m → ℝ) :
    nMatU u = nMatU (hiC j u) * nMatU (loC j u) := by
  rw [nMatU_eq_sum, nMatU_eq_sum, nMatU_eq_sum]
  simp only [pc_hiC, pc_loC]
  have hz : ∀ (c' : Fin m) (P : Prop) [Decidable P], colN (c' : ℕ) (if P then pc c' u else 0) =
      if P then colN (c' : ℕ) (pc c' u) else 0 := fun c' P _ => by
    split_ifs
    · rfl
    · exact colN_zero _
  simp only [hz]
  set A := ∑ c' : Fin m, (if j ≤ (c' : ℕ) then colN (c' : ℕ) (pc c' u) else 0) with hA
  set L := ∑ c' : Fin m, (if (c' : ℕ) < j then colN (c' : ℕ) (pc c' u) else 0) with hL
  have hcross : A * L = 0 := by
    rw [hA, hL, Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : j ≤ (a : ℕ)
    · by_cases h2 : (b : ℕ) < j
      · rw [ite_eq_left h1, ite_eq_left h2]
        exact colN_mul_colN_gt (by omega) _ _
      · rw [ite_eq_right h2, Matrix.mul_zero]
    · rw [ite_eq_right h1, Matrix.zero_mul]
  rw [show (1 + A) * (1 + L) = 1 + (A + L) + A * L by noncomm_ring, hcross, add_zero, hA, hL,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases h : j ≤ (c' : ℕ)
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ (c' : ℕ) < j), add_zero]
  · rw [ite_eq_right h, ite_eq_left (by omega : (c' : ℕ) < j), zero_add]

theorem nU_hiC (c : ℕ) (u : OffIdx m → ℝ) :
    nU (hiC c u) = nU (hiC (c + 1) u) * colGL c (pc c u) :=
  Units.ext (nMatU_hiC c u)

theorem nU_split (j : ℕ) (u : OffIdx m → ℝ) : nU u = nU (hiC j u) * nU (loC j u) :=
  Units.ext (nMatU_split j u)

theorem nU_zero_eq : nU (0 : OffIdx m → ℝ) = 1 := by
  refine Units.ext ?_
  show nMatU 0 = 1
  ext r s
  simp only [nMatU, Pi.zero_apply, Matrix.one_apply]
  split_ifs with h1 h2 <;> first | rfl | (exact absurd h2 h1.ne)

theorem hiC_of_le {c : ℕ} (hc : m ≤ c) (u : OffIdx m → ℝ) : hiC c u = 0 := by
  funext q
  have := q.1.col.2
  simp only [hiC, Pi.zero_apply]
  rw [ite_eq_right (fun h => by omega)]

theorem inv_hiC {F : GL (Fin m) ℝ → ℂ} {j : ℕ}
    (hc : ∀ c, j < c → ∀ (a : Fin m → ℝ) y, F (colGL c a * y) = F y)
    (u : OffIdx m → ℝ) (w : Fin m → ℝ) :
    ∀ d c, m - c ≤ d → j < c → ∀ (Y : GL (Fin m) ℝ),
      F (colGL j w * nU (hiC c u) * Y) = F (colGL j w * Y) := by
  intro d
  induction d with
  | zero =>
    intro c hd _ Y
    rw [hiC_of_le (by omega), nU_zero_eq, mul_one]
  | succ d ih =>
    intro c hd hjc Y
    by_cases hcm : m ≤ c
    · rw [hiC_of_le hcm, nU_zero_eq, mul_one]
    · rw [nU_hiC, ← mul_assoc, mul_assoc _ (colGL c (pc c u)) Y,
        ih (c + 1) (by omega) (by omega), ← mul_assoc, colGL_comm_gt' hjc, mul_assoc]
      exact hc c hjc _ (colGL j w * Y)

theorem F_nU {F : GL (Fin m) ℝ → ℂ} {j : ℕ}
    (hc : ∀ c, j < c → ∀ (a : Fin m → ℝ) y, F (colGL c a * y) = F y)
    (z : Fin m → ℝ) (u : OffIdx m → ℝ) (Y : GL (Fin m) ℝ) :
    F (colGL j z * nU u * Y) = F (colGL j (z + pc j u) * nU (loC j u) * Y) := by
  rw [nU_split j u, nU_hiC, ← mul_assoc, ← mul_assoc, mul_assoc _ (colGL j (pc j u)),
    mul_assoc _ (colGL j (pc j u) * nU (loC j u)),
    inv_hiC hc u z (m - (j + 1)) (j + 1) le_rfl (Nat.lt_succ_self j), ← mul_assoc,
    ← mul_assoc, colGL_mul]

theorem F_nU_add {F : GL (Fin m) ℝ → ℂ} {j : ℕ}
    (hc : ∀ c, j < c → ∀ (a : Fin m → ℝ) y, F (colGL c a * y) = F y)
    (u v : OffIdx m → ℝ) (hv : ∀ q : OffIdx m, (q.1.col : ℕ) ≠ j → v q = 0)
    (Y : GL (Fin m) ℝ) :
    F (nU (u + v) * Y) = F (colGL j (pc j v) * nU u * Y) := by
  have e1 : nU (u + v) * Y = colGL j 0 * nU (u + v) * Y := by rw [colGL_zero, one_mul]
  have hlo : loC j (u + v) = loC j u := by
    funext q
    unfold loC
    split_ifs with h
    · rw [Pi.add_apply, hv q (by omega), add_zero]
    · rfl
  have hpc : pc j (u + v) = pc j u + pc j v := by
    funext r
    simp only [pc, Pi.add_apply]
    split_ifs <;> simp
  rw [e1, F_nU hc 0 (u + v), F_nU hc (pc j v) u, hlo, hpc, zero_add, add_comm]

def ιC (j : ℕ) (w : Fin m → ℝ) : OffIdx m → ℝ := fun q => if (q.1.col : ℕ) = j then w q.1.row else 0

theorem mask_pc_ιC {j : ℕ} (hj : j < m) (w : Fin m → ℝ) : mask j (pc j (ιC j w)) = mask j w := by
  funext r
  unfold mask
  split_ifs with hr
  · unfold pc
    rw [dite_eq_left (show (r : ℕ) < j ∧ j < m from ⟨hr, hj⟩)]
    simp [ιC]
  · rfl

end algebra

section colmean

open Selberg.Automorphic.Arch

def colMean (j : ℕ) (Ψ : AdelicGL m → ℂ) (x : AdelicGL m) : ℂ :=
  mean fun z => Ψ (colGL j z * x.1, x.2)

structure ColOK (j : ℕ) (Ψ : AdelicGL m → ℂ) : Prop where
  rat : ∀ γ ∈ Hj (n := m) 0, ∀ x, Ψ (γ • x) = Ψ x
  col : ∀ c, j < c → ∀ (a : Fin m → ℝ) x, Ψ (colGL c a * x.1, x.2) = Ψ x
  loc : ∃ U : Subgroup (GL (Fin m) FiniteAdeles), IsOpen (U : Set (GL (Fin m) FiniteAdeles)) ∧
    ∀ x, ∀ u ∈ U, Ψ (x.1, x.2 * u) = Ψ x
  cont : ∀ κ, Continuous fun y => Ψ (y, κ)

variable {j : ℕ} {Ψ : AdelicGL m → ℂ}

theorem ColOK.per (h : ColOK j Ψ) (κ : GL (Fin m) FiniteAdeles) :
    ∃ M : ℕ, 0 < M ∧ ∀ (c : ℕ) (k : Fin m → ℤ) (y : GL (Fin m) ℝ),
      Ψ (colGL c ((M : ℝ) • intV k) * y, κ) = Ψ (y, κ) := by
  obtain ⟨U, hU, hUΨ⟩ := h.loc
  exact exists_per h.rat U hU hUΨ κ

theorem ColOK.per_Kf (h : ColOK j Ψ) :
    ∃ M : ℕ, 0 < M ∧ ∀ κ ∈ Reduce.Kf m, ∀ (c : ℕ) (k : Fin m → ℤ) (y : GL (Fin m) ℝ),
      Ψ (colGL c ((M : ℝ) • intV k) * y, κ) = Ψ (y, κ) := by
  obtain ⟨U, hU, hUΨ⟩ := h.loc
  exact exists_per_Kf h.rat U hU hUΨ

theorem ColOK.kern_cont (h : ColOK j Ψ) (c : ℕ) (y : GL (Fin m) ℝ)
    (κ : GL (Fin m) FiniteAdeles) : Continuous fun z : Fin m → ℝ => Ψ (colGL c z * y, κ) :=
  (h.cont κ).comp ((continuous_colGL c).mul continuous_const)

theorem kern_per {κ : GL (Fin m) FiniteAdeles} {M : ℕ}
    (hM : ∀ (c : ℕ) (k : Fin m → ℤ) (y : GL (Fin m) ℝ),
      Ψ (colGL c ((M : ℝ) • intV k) * y, κ) = Ψ (y, κ)) (c : ℕ) (y : GL (Fin m) ℝ) :
    PerN M fun z : Fin m → ℝ => Ψ (colGL c z * y, κ) := by
  intro k x
  show Ψ (colGL c ((M : ℝ) • (x + fun i => (k i : ℝ))) * y, κ) =
    Ψ (colGL c ((M : ℝ) • x) * y, κ)
  rw [smul_add, add_comm, ← colGL_mul, mul_assoc]
  exact hM c k _

theorem colGL_comm_lt'' {i j : ℕ} (hij : i < j) (x z : Fin m → ℝ) :
    colGL j z * colGL i x = colGL i x * colGL j (z - atI z i • mask i x) := by
  have e : atI (z - atI z i • mask i x) i = atI z i := by
    by_cases hi : i < m
    · simp [atI, hi, mask]
    · simp [atI, hi]
  rw [colGL_comm_lt hij, e, sub_add_cancel]

theorem colN_mulVec (i : ℕ) (w z : Fin m → ℝ) : (colN i w).mulVec z = atI z i • mask i w := by
  funext r
  by_cases hi : i < m
  · simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, atI, dite_eq_left hi]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [colN, Matrix.of_apply, mask, true_and]
      split_ifs <;> ring
    · intro c _ hc
      have : (c : ℕ) ≠ i := fun e => hc (Fin.ext e)
      simp [colN, this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [colN_of_le (not_lt.mp hi), Matrix.zero_mulVec]
    simp [atI, hi]

theorem mulVec_colM_neg (i : ℕ) (q : Fin m → ℚ) (z : Fin m → ℝ) :
    ((colM i (-q)).map (Rat.cast : ℚ → ℝ)).mulVec z =
      z - atI z i • mask i (fun r => (q r : ℝ)) := by
  have e : (colM i (-q)).map (Rat.cast : ℚ → ℝ) = colM i (-fun r => (q r : ℝ)) := by
    ext r c
    simp only [colM, colN, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Pi.neg_apply]
    split_ifs <;> simp
  rw [e, colM, Matrix.add_mulVec, Matrix.one_mulVec, colN_mulVec]
  funext r
  simp only [mask, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  split_ifs <;> ring

theorem ColOK.colMean_gen (h : ColOK j Ψ) (i : ℕ) (q : Fin m → ℚ) (x : AdelicGL m) :
    colMean j Ψ (colGL i q • x) = colMean j Ψ x := by
  have hγ := colGL_mem_Hj0 (m := m) i q
  have e1 : ∀ x : AdelicGL m, colGL i q • x = (colGL i (fun r => (q r : ℝ)) * x.1,
      colGL i (fun r => algebraMap ℚ FiniteAdeles (q r)) * x.2) := fun x => by
    rw [smul_def, rationalPoint_colGL]
    rfl
  have hrat : ∀ y κ, Ψ (colGL i (fun r => (q r : ℝ)) * y,
      colGL i (fun r => algebraMap ℚ FiniteAdeles (q r)) * κ) = Ψ (y, κ) := fun y κ => by
    rw [← e1 (y, κ)]
    exact h.rat _ hγ (y, κ)
  unfold colMean
  rw [e1]
  dsimp only
  rcases lt_trichotomy i j with hij | rfl | hij
  · have e2 : (fun z => Ψ (colGL j z * (colGL i (fun r => (q r : ℝ)) * x.1),
        colGL i (fun r => algebraMap ℚ FiniteAdeles (q r)) * x.2)) =
        fun z => Ψ (colGL j (((colM i (-q)).map (Rat.cast : ℚ → ℝ)).mulVec z) * x.1, x.2) := by
      funext z
      rw [mulVec_colM_neg, ← mul_assoc, colGL_comm_lt'' hij, mul_assoc, hrat]
    rw [e2]
    obtain ⟨M, hM0, hM⟩ := h.per x.2
    exact mean_comp (h.kern_cont j x.1 x.2) hM0 (kern_per hM j x.1) _
      (by rw [det_colM]; exact one_ne_zero)
  · congr 1
    funext z
    rw [← mul_assoc, colGL_mul, add_comm, ← colGL_mul, mul_assoc, hrat]
  · congr 1
    funext z
    rw [← mul_assoc, colGL_comm_gt' hij, ← colGL_mul, mul_assoc, mul_assoc, hrat]
    exact h.col i hij _ (colGL j z * x.1, x.2)

theorem ColOK.colMean_rat (h : ColOK j Ψ) {γ : GL (Fin m) ℚ} (hγ : γ ∈ Hj (n := m) 0) :
    ∀ x, colMean j Ψ (γ • x) = colMean j Ψ x := by
  have hu := mem_closure_of_UT0 γ (mem_Hj.mp hγ)
  clear hγ
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨c, q, rfl⟩ := hg
    exact h.colMean_gen c q
  | one => intro x; rw [one_smul]
  | mul a b _ _ ha hb => intro x; rw [mul_smul, ha, hb]
  | inv a _ ha => intro x; rw [← ha (a⁻¹ • x), smul_inv_smul]

theorem dPR_colGL (t : PosQ m) (c : Fin m) (a : Fin m → ℝ) :
    dPR t * colGL (c : ℕ) a =
      colGL (c : ℕ) (fun r => (t.1 r : ℝ) * a r * ((t.1 c : ℝ))⁻¹) * dPR t := by
  have key : colGL (c : ℕ) a =
      (dPR t)⁻¹ * colGL (c : ℕ) (fun r => (t.1 r : ℝ) * a r * ((t.1 c : ℝ))⁻¹) * dPR t := by
    rw [dPR_eq, diag_conj_colGL]
    congr 1
    funext r
    rw [dR_inv_val, dR_val]
    have h1 : (t.1 r : ℝ) ≠ 0 := by exact_mod_cast (t.2 r).ne'
    have h2 : (t.1 c : ℝ) ≠ 0 := by exact_mod_cast (t.2 c).ne'
    field_simp
  rw [key]
  group

theorem conj_unip (t : PosQ m) {γ : GL (Fin m) ℚ} (hγ : γ ∈ unipSub ℚ m) :
    dP t * γ * (dP t)⁻¹ ∈ unipSub ℚ m := by
  have e : ∀ i k, ((dP t * γ * (dP t)⁻¹ : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) i k =
      t.1 i * (γ : Matrix (Fin m) (Fin m) ℚ) i k * (t.1 k)⁻¹ := by
    intro i k
    rw [dP, Reduce.diagGL_inv, Units.val_mul, Units.val_mul]
    change (Matrix.diagonal _ * (γ : Matrix (Fin m) (Fin m) ℚ) * Matrix.diagonal _ :
      Matrix (Fin m) (Fin m) ℚ) i k = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp
  refine ⟨fun i k hik => ?_, fun i => ?_⟩
  · rw [e, hγ.1 hik, mul_zero, zero_mul]
  · rw [e, hγ.2 i, mul_one, mul_inv_cancel₀ (t.2 i).ne']

theorem ColOK.conjP (h : ColOK j Ψ) (t : PosQ m) : ColOK j fun x => Ψ (dP t • x) where
  rat γ hγ x := by
    have hδ : dP t * γ * (dP t)⁻¹ ∈ Hj (n := m) 0 := by
      rw [Hj_zero_eq_unipSub] at hγ ⊢
      exact conj_unip t hγ
    show Ψ (dP t • γ • x) = Ψ (dP t • x)
    rw [← h.rat _ hδ (dP t • x), smul_smul, smul_smul, inv_mul_cancel_right]
  col c hc a x := by
    show Ψ (dPR t * (colGL c a * x.1), Reduce.ratGL m (dP t) * x.2) = Ψ (dPR t * x.1, Reduce.ratGL m (dP t) * x.2)
    by_cases hcm : c < m
    · rw [← mul_assoc, dPR_colGL t ⟨c, hcm⟩ a, mul_assoc]
      exact h.col c hc _ (dPR t * x.1, Reduce.ratGL m (dP t) * x.2)
    · rw [colGL_of_le (not_lt.mp hcm), one_mul]
  loc := by
    obtain ⟨U, hU, hUΨ⟩ := h.loc
    refine ⟨U, hU, fun x u hu => ?_⟩
    show Ψ (dPR t * x.1, Reduce.ratGL m (dP t) * (x.2 * u)) = Ψ (dPR t * x.1, Reduce.ratGL m (dP t) * x.2)
    rw [← mul_assoc]
    exact hUΨ (dPR t * x.1, Reduce.ratGL m (dP t) * x.2) u hu
  cont κ := by
    show Continuous fun y => Ψ (dPR t * y, Reduce.ratGL m (dP t) * κ)
    exact (h.cont _).comp (continuous_const.mul continuous_id)

theorem ColOK.colMean_dP (h : ColOK j Ψ) (hj : j < m) (t : PosQ m) (x : AdelicGL m) :
    colMean j Ψ (dP t • x) = colMean j (fun x => Ψ (dP t • x)) x := by
  unfold colMean
  have hv : ∀ z : Fin m → ℝ, (fun r => (t.1 r : ℝ) * z r * ((t.1 ⟨j, hj⟩ : ℝ))⁻¹) =
      ((Matrix.diagonal fun r => t.1 r / t.1 ⟨j, hj⟩).map (Rat.cast : ℚ → ℝ)).mulVec z := by
    intro z
    funext r
    rw [Matrix.diagonal_map (by simp), Matrix.mulVec_diagonal]
    push_cast
    ring
  have e : (fun z => Ψ (dP t • (colGL j z * x.1, x.2))) =
      fun z => Ψ (colGL j (((Matrix.diagonal fun r => t.1 r / t.1 ⟨j, hj⟩).map
        (Rat.cast : ℚ → ℝ)).mulVec z) * (dPR t * x.1), Reduce.ratGL m (dP t) * x.2) := by
    funext z
    show Ψ (dPR t * (colGL j z * x.1), Reduce.ratGL m (dP t) * x.2) = _
    rw [← mul_assoc, dPR_colGL t ⟨j, hj⟩, mul_assoc, hv]
  rw [e]
  obtain ⟨M, hM0, hM⟩ := h.per (Reduce.ratGL m (dP t) * x.2)
  refine (mean_comp (h.kern_cont j (dPR t * x.1) (Reduce.ratGL m (dP t) * x.2)) hM0
    (kern_per hM j (dPR t * x.1)) _ ?_).symm
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun r _ => div_ne_zero (t.2 r).ne' (t.2 _).ne'

end colmean

section cube

variable {ι : Type*} [Fintype ι]

def cubeI (ι : Type*) : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1

theorem measurableSet_cubeI : MeasurableSet (cubeI ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cubeI_ae : cubeI ι =ᵐ[volume]
    {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} := by
  have h1 : cubeI ι =ᵐ[Measure.pi fun _ => (volume : Measure ℝ)] Set.Icc (0 : ι → ℝ) 1 :=
    Measure.univ_pi_Ico_ae_eq_Icc
  have e : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
      Set.pi Set.univ fun i => Set.Ioc ((0 : ι → ℝ) i) ((1 : ι → ℝ) i) := by
    ext x
    simp
  have h2 : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[Measure.pi
      fun _ => (volume : Measure ℝ)] Set.Icc (0 : ι → ℝ) 1 := by
    rw [e]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  exact h1.trans h2.symm

theorem setIntegral_cube_eq_torusAvg {k : (ι → ℝ) → ℂ} (hk : ZPeriodic k) :
    ∫ u in cubeI ι, k u = torusAvg k := by
  have key : ∀ x : ι → ℝ, k (liftT fun i => (x i : UnitAddCircle)) = k x := fun x =>
    hk.eq_of_coe fun i => coe_liftC _
  have hv : (volume : Measure (UnitAddTorus ι)) = Measure.pi fun _ => AddCircle.haarAddCircle := by
    show Measure.pi (fun _ => (volume : Measure UnitAddCircle)) = _
    congr 1
    funext i
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [setIntegral_congr_set cubeI_ae, torusAvg, hv]
  refine Eq.trans ?_
    (UnitAddTorus.integral_preimage (fun t : UnitAddTorus ι => k (liftT t)) (0 : ι → ℝ)).symm
  simp_rw [key]

theorem setIntegral_cube_add {k : (ι → ℝ) → ℂ} (P : ι → Prop) [DecidablePred P]
    (hk : ∀ v : ι → ℝ, (∀ i, ¬ P i → v i = 0) → (∀ i, ∃ z : ℤ, v i = z) → ∀ u, k (u + v) = k u)
    (v : ι → ℝ) (hv : ∀ i, ¬ P i → v i = 0) :
    ∫ u in cubeI ι, k (u + v) = ∫ u in cubeI ι, k u := by
  set fr : (ι → ℝ) → (ι → ℝ) := fun u i => if P i then u i else Int.fract (u i) with hfr
  have hper : ZPeriodic fun u => k (fr u) := by
    intro l u
    have e : fr (u + fun i => (l i : ℝ)) = fr u + fun i => if P i then (l i : ℝ) else 0 := by
      funext i
      simp only [hfr, Pi.add_apply]
      split_ifs
      · rfl
      · rw [Int.fract_add_intCast, add_zero]
    show k (fr (u + fun i => (l i : ℝ))) = k (fr u)
    rw [e]
    refine hk _ (fun i hi => ite_eq_right hi) (fun i => ?_) _
    by_cases hi : P i
    · exact ⟨l i, ite_eq_left hi⟩
    · exact ⟨0, by rw [ite_eq_right hi, Int.cast_zero]⟩
  have h1 : ∀ u ∈ cubeI ι, k (u + v) = k (fr (u + v)) := fun u hu => by
    congr 1
    funext i
    simp only [hfr, Pi.add_apply]
    split_ifs with hP
    · rfl
    · rw [hv i hP, add_zero, Int.fract_eq_self.mpr (hu i (Set.mem_univ i))]
  have h2 : ∀ u ∈ cubeI ι, k u = k (fr u) := fun u hu => by
    congr 1
    funext i
    simp only [hfr]
    split_ifs
    · rfl
    · rw [Int.fract_eq_self.mpr (hu i (Set.mem_univ i))]
  rw [setIntegral_congr_fun measurableSet_cubeI h1, setIntegral_congr_fun measurableSet_cubeI h2,
    setIntegral_cube_eq_torusAvg (hper.comp_add v), setIntegral_cube_eq_torusAvg hper,
    hper.torusAvg_add]

end cube

section real

open Selberg.Automorphic.Arch

theorem iwPsi_mem_cubeR (p : (Fin m → ℝ) × Ksub m) (u : OffIdx m → ℝ) :
    iwPsi m (p, u) ∈ cubeR m ↔ u ∈ cubeI (OffIdx m) := by
  change (∀ q, (iwCoord (iwPsi m (p, u))).2 q ∈ Set.Ico (0 : ℝ) 1) ↔
    ∀ q ∈ Set.univ, u q ∈ Set.Ico (0 : ℝ) 1
  rw [iwCoord_iwPsi]
  simp

theorem setIntegral_cubeR_iw {f : GL (Fin m) ℝ → ℂ} (hf : IntegrableOn f (cubeR m) (haarR m)) :
    ∫ y in cubeR m, f y ∂haarR m = (iwC (haarB m) : ℝ) • ∫ p, Real.exp (-rhoB p.1) •
      (∫ u in cubeI (OffIdx m), f (nU u * iwPt p)) ∂iwMeas m := by
  have hi : Integrable ((cubeR m).indicator f) (haarR m) :=
    hf.integrable_indicator measurableSet_cubeR
  rw [← integral_indicator measurableSet_cubeR, integral_iwasawa hi.aestronglyMeasurable, iwMeasN,
    integral_prod _ (integrable_iwasawa hi)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [integral_smul, ← integral_indicator measurableSet_cubeI]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases hu : u ∈ cubeI (OffIdx m)
  · rw [Set.indicator_of_mem ((iwPsi_mem_cubeR p u).mpr hu), Set.indicator_of_mem hu]
    rfl
  · rw [Set.indicator_of_notMem (fun h => hu ((iwPsi_mem_cubeR p u).mp h)),
      Set.indicator_of_notMem hu]

theorem setIntegral_cubeR_colGL {j : ℕ} (hj : j < m) {F : GL (Fin m) ℝ → ℂ}
    (hper : ∀ (l : Fin m → ℤ) y, F (colGL j (intV l) * y) = F y)
    (hc : ∀ c, j < c → ∀ (a : Fin m → ℝ) y, F (colGL c a * y) = F y)
    (w : Fin m → ℝ) (h0 : IntegrableOn F (cubeR m) (haarR m))
    (hw : IntegrableOn (fun y => F (colGL j w * y)) (cubeR m) (haarR m)) :
    ∫ y in cubeR m, F (colGL j w * y) ∂haarR m = ∫ y in cubeR m, F y ∂haarR m := by
  rw [setIntegral_cubeR_iw hw, setIntegral_cubeR_iw h0]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  congr 1
  have hvw : ∀ q : OffIdx m, ¬ (q.1.col : ℕ) = j → ιC j w q = 0 := fun q hq => by
    simp [ιC, hq]
  have e : ∀ u, F (colGL j w * (nU u * iwPt p)) = F (nU (u + ιC j w) * iwPt p) := by
    intro u
    rw [F_nU_add hc u (ιC j w) hvw, ← mul_assoc, ← colGL_mask j w,
      ← colGL_mask j (pc j (ιC j w)), mask_pc_ιC hj]
  have hk : ∀ v : OffIdx m → ℝ, (∀ q, ¬ (q.1.col : ℕ) = j → v q = 0) →
      (∀ q, ∃ z : ℤ, v q = z) → ∀ u, F (nU (u + v) * iwPt p) = F (nU u * iwPt p) := by
    intro v hv hz u
    rw [F_nU_add hc u v hv]
    have hint : ∀ r, ∃ z : ℤ, pc j v r = z := by
      intro r
      unfold pc
      split_ifs
      · exact hz _
      · exact ⟨0, by simp⟩
    choose l hl using hint
    have : pc j v = intV l := funext hl
    rw [this, mul_assoc, hper]
  simp_rw [e]
  exact setIntegral_cube_add (k := fun u => F (nU u * iwPt p))
    (fun q : OffIdx m => (q.1.col : ℕ) = j) hk (ιC j w) hvw

end real

section box

open Selberg.Automorphic.Arch

theorem setIntegral_Kf_mul_left {f : GL (Fin m) FiniteAdeles → ℂ} {g : GL (Fin m) FiniteAdeles}
    (hg : g ∈ Reduce.Kf m) :
    ∫ κ in (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles)), f (g * κ) ∂haarF m =
      ∫ κ in (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles)), f κ ∂haarF m := by
  have hpre : (fun κ => g * κ) ⁻¹' (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles)) =
      Reduce.Kf m := by
    ext κ
    simp only [Set.mem_preimage, SetLike.mem_coe]
    exact Subgroup.mul_mem_cancel_left _ hg
  have := (measurePreserving_mul_left (haarF m) g).setIntegral_preimage_emb
    (measurableEmbedding_mulLeft g) f (Reduce.Kf m)
  rwa [hpre] at this

theorem colGL_int_mem_Kf (c : ℕ) (l : Fin m → ℤ) :
    colGL c (fun r => algebraMap ℚ FiniteAdeles ((l r : ℤ) : ℚ)) ∈ Reduce.Kf m := by
  have h := Reduce.ratGL_intGL_mem_Kf (colGL c l)
  rw [Reduce.intGL, Reduce.ratGL, colGL_map, colGL_map] at h
  simpa using h

theorem Fbar_per {G : AdelicGL m → ℂ} (hΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, G (γ • x) = G x) (j : ℕ)
    (l : Fin m → ℤ) (y : GL (Fin m) ℝ) :
    ∫ κ in (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles)), G (colGL j (intV l) * y, κ) ∂haarF m =
      ∫ κ in (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles)), G (y, κ) ∂haarF m := by
  have hv : (fun r => -((((-l r : ℤ)) : ℚ) : ℝ)) = intV l := by
    funext r
    simp [intV]
  have e : ∀ κ, G (colGL j (intV l) * y, κ) =
      G (y, colGL j (fun r => algebraMap ℚ FiniteAdeles (((-l r : ℤ)) : ℚ)) * κ) := by
    intro κ
    rw [rat_colGL_G hΓ j (fun r => ((-l r : ℤ) : ℚ)) y κ, hv]
  simp_rw [e]
  exact setIntegral_Kf_mul_left (f := fun κ => G (y, κ)) (colGL_int_mem_Kf j (-l))

theorem setIntegral_boxA_colGL {j : ℕ} (hj : j < m) {G : AdelicGL m → ℂ}
    (hΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, G (γ • x) = G x)
    (hc : ∀ c, j < c → ∀ (a : Fin m → ℝ) x, G (colGL c a * x.1, x.2) = G x)
    (h0 : IntegrableOn G (boxA m) (haarA m)) (w : Fin m → ℝ)
    (hw : IntegrableOn (fun x : AdelicGL m => G (colGL j w * x.1, x.2)) (boxA m) (haarA m)) :
    ∫ x in boxA m, G (colGL j w * x.1, x.2) ∂haarA m = ∫ x in boxA m, G x ∂haarA m := by
  have : IsFiniteMeasure ((haarF m).restrict (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles))) :=
    isFiniteMeasure_restrict.mpr (by rw [haarF_Kf]; exact ENNReal.one_ne_top)
  have hprod : ∀ {f : AdelicGL m → ℂ}, IntegrableOn f (boxA m) (haarA m) →
      Integrable f (((haarR m).restrict (cubeR m)).prod
        ((haarF m).restrict (Reduce.Kf m : Set (GL (Fin m) FiniteAdeles)))) := by
    intro f hf
    rw [Measure.prod_restrict]
    exact hf
  rw [boxA, haarA, ← Measure.prod_restrict, integral_prod _ (hprod hw),
    integral_prod _ (hprod h0)]
  dsimp only
  refine setIntegral_cubeR_colGL hj (F := fun y => ∫ κ in (Reduce.Kf m : Set (GL (Fin m)
    FiniteAdeles)), G (y, κ) ∂haarF m) (fun l y => Fbar_per hΓ j l y) (fun c hc' a y =>
      integral_congr_ae (Eventually.of_forall fun κ => hc c hc' a (y, κ))) w
    (hprod h0).integral_prod_left (hprod hw).integral_prod_left

theorem setIntegral_boxA_colMean {j : ℕ} (hj : j < m) {G : AdelicGL m → ℂ} {B : AdelicGL m → ℝ}
    (h : ColOK j G) (hm : Measurable G) (hB : IntegrableOn B (boxA m) (haarA m))
    (hGB : ∀ z x, ‖G (colGL j z * x.1, x.2)‖ ≤ B x) :
    ∫ x in boxA m, colMean j G x ∂haarA m = ∫ x in boxA m, G x ∂haarA m := by
  obtain ⟨M, hM0, hM⟩ := h.per_Kf
  have hmeas : ∀ z : Fin m → ℝ, Measurable fun x : AdelicGL m => G (colGL j z * x.1, x.2) :=
    fun z => hm.comp ((measurable_fst.const_mul _).prodMk measurable_snd)
  have hint : ∀ z, IntegrableOn (fun x : AdelicGL m => G (colGL j z * x.1, x.2)) (boxA m)
      (haarA m) := fun z =>
    Integrable.mono' hB (hmeas z).aestronglyMeasurable (Eventually.of_forall fun x => hGB z x)
  have h0 : IntegrableOn G (boxA m) (haarA m) :=
    Integrable.mono' hB hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      have := hGB 0 x
      rwa [colGL_zero, one_mul] at this)
  have e1 : ∀ x ∈ boxA m, colMean j G x =
      ∫ t : UnitAddTorus (Fin m), G (colGL j ((M : ℝ) • liftT t) * x.1, x.2) := by
    intro x hx
    unfold colMean
    rw [mean_eq (h.kern_cont j x.1 x.2) hM0 (kern_per (hM x.2 hx.2) j x.1)]
    rfl
  have key : ∀ w : Fin m → ℝ, ∫ x in boxA m, G (colGL j w * x.1, x.2) ∂haarA m =
      ∫ x in boxA m, G x ∂haarA m := fun w =>
    setIntegral_boxA_colGL hj h.rat h.col h0 w (hint w)
  rw [setIntegral_congr_fun measurableSet_boxA e1, integral_integral_swap ?_]
  · simp_rw [key]
    rw [integral_const, real_univ_torus, one_smul]
  · refine (Integrable.comp_fst hB volume).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine (hm.comp (Measurable.prodMk (Measurable.mul ?_ measurable_fst.fst)
        measurable_fst.snd)).aestronglyMeasurable
      exact (continuous_colGL j).measurable.comp ((continuous_const_smul (M : ℝ)).measurable.comp
        (measurable_liftT.comp measurable_snd))
    · exact hGB _ p.1

end box

theorem integral_colMean {j : ℕ} (hj : j < m) {Ψ : AdelicGL m → ℂ} {B : AdelicGL m → ℝ}
    (hΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, Ψ (γ • x) = Ψ x)
    (hc : ∀ c, j < c → ∀ (a : Fin m → ℝ) x, Ψ (colGL c a * x.1, x.2) = Ψ x)
    (hU : ∃ U : Subgroup (GL (Fin m) FiniteAdeles), IsOpen (U : Set (GL (Fin m) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, Ψ (x.1, x.2 * u) = Ψ x)
    (hcont : ∀ κ, Continuous fun y => Ψ (y, κ))
    (hm : Measurable Ψ)
    (hm' : Measurable fun x : AdelicGL m => mean fun z => Ψ (colGL j z * x.1, x.2))
    (hBΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, B (γ • x) = B x)
    (hB : IntegrableOn B (fundH (Hj (n := m) 0)) (haarA m))
    (hΨB : ∀ z x, ‖Ψ (colGL j z * x.1, x.2)‖ ≤ B x) :
    ∫ x in fundH (Hj (n := m) 0), Ψ x ∂haarA m =
      ∫ x in fundH (Hj (n := m) 0), (mean fun z => Ψ (colGL j z * x.1, x.2)) ∂haarA m := by
  have h : ColOK j Ψ := ⟨hΓ, hc, hU, hcont⟩
  have hU0 : ∀ {γ : GL (Fin m) ℚ}, γ ∈ unipSub ℚ m → γ ∈ Hj (n := m) 0 := fun hγ => by
    rw [Hj_zero_eq_unipSub]
    exact hγ
  change _ = ∫ x in fundH (Hj (n := m) 0), colMean j Ψ x ∂haarA m
  rw [Hj_zero_eq_unipSub] at hB ⊢
  have hBd : IntegrableOn B (domD m) (haarA m) :=
    ((isFundamentalDomain_fundH (unipSub ℚ m) (haarA m)).integrableOn_iff
      (isFundamentalDomain_domD (haarA m)) (f := B)
      fun γ x => hBΓ (γ : GL (Fin m) ℚ) (hU0 γ.2) x).mp hB
  have hΨd : IntegrableOn Ψ (domD m) (haarA m) :=
    Integrable.mono' hBd hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      have := hΨB 0 x
      rwa [colGL_zero, one_mul] at this)
  have hB0 : ∀ x, 0 ≤ B x := fun x => (norm_nonneg _).trans (hΨB 0 x)
  have hmd : IntegrableOn (colMean j Ψ) (domD m) (haarA m) :=
    Integrable.mono' hBd hm'.aestronglyMeasurable (Eventually.of_forall fun x =>
      norm_mean_le (hB0 x) fun z => hΨB z x)
  rw [setIntegral_fundH_domD (fun γ hγ x => hΓ γ (hU0 hγ) x),
    setIntegral_fundH_domD (fun γ hγ x => h.colMean_rat (hU0 hγ) x),
    setIntegral_domD hΨd, setIntegral_domD hmd]
  refine tsum_congr fun t => ?_
  have hBt : IntegrableOn (fun x => B (dP t • x)) (boxA m) (haarA m) := by
    have h1 : IntegrableOn B (dP t • boxA m) (haarA m) :=
      hBd.mono_set (Set.subset_iUnion (fun t => dP t • boxA m) t)
    have h2 := (measurePreserving_smul (dP t) (haarA m)).integrableOn_comp_preimage
      (measurableEmbedding_const_smul (dP t)) (f := B) (s := dP t • boxA m)
    rw [Set.preimage_smul, inv_smul_smul] at h2
    exact h2.mpr h1
  simp_rw [h.colMean_dP hj t]
  refine (setIntegral_boxA_colMean hj (h.conjP t) (hm.comp (measurable_const_smul (dP t))) hBt
    fun z x => ?_).symm
  have e : dP t • ((colGL j z * x.1, x.2) : AdelicGL m) =
      (colGL j (fun r => (t.1 r : ℝ) * z r * ((t.1 ⟨j, hj⟩ : ℝ))⁻¹) * (dPR t * x.1),
        Reduce.ratGL m (dP t) * x.2) := by
    show (dPR t * (colGL j z * x.1), Reduce.ratGL m (dP t) * x.2) = _
    rw [← mul_assoc, dPR_colGL t ⟨j, hj⟩, mul_assoc]
  show ‖Ψ (dP t • (colGL j z * x.1, x.2))‖ ≤ B (dP t • x)
  rw [e]
  exact hΨB _ (dP t • x)

theorem integral_chain {φ : AdelicGL m → ℂ} (hφ : WhitOK φ) {A : AdelicGL m → ℂ}
    {β : AdelicGL m → ℝ}
    (hAΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, A (γ • x) = A x)
    (hAc : ∀ c a x, A (colGL c a * x.1, x.2) = chi c (-a) * A x)
    (hAU : ∃ U : Subgroup (GL (Fin m) FiniteAdeles), IsOpen (U : Set (GL (Fin m) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, A (x.1, x.2 * u) = A x)
    (hA : Continuous A)
    (hβΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, β (γ • x) = β x)
    (hβc : ∀ c a x, β (colGL c a * x.1, x.2) = β x)
    (hφβ : ∀ x, ‖φ x‖ ≤ β x)
    (hint : IntegrableOn (fun x => ‖A x‖ * β x) (fundH (Hj (n := m) 0)) (haarA m)) :
    ∀ d, d ≤ m → ∫ x in fundH (Hj (n := m) 0), A x * conj (φ x) ∂haarA m =
      ∫ x in fundH (Hj (n := m) 0), A x * conj (sA φ d x) ∂haarA m := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [ih (by omega)]
    set j := m - 1 - d with hj
    obtain ⟨U, hU, hUA⟩ := hAU
    obtain ⟨V, hV, hVφ⟩ := hφ.loc
    have hS : ∀ e, e ≤ m → Continuous fun x => A x * conj (sA φ e x) := fun e he =>
      hA.mul (Complex.continuous_conj.comp (continuous_sA hφ he))
    have hmean : ∀ x, (mean fun z => A (colGL j z * x.1, x.2) *
        conj (sA φ d (colGL j z * x.1, x.2))) = A x * conj (sA φ (d + 1) x) := by
      intro x
      obtain ⟨M, hM, hP⟩ := perR_of hφ x.2
      obtain ⟨hK, hKP⟩ := mstage_kern hM hP (hφ.cont x.2) (d := d) (by omega) x.1
      have e : (fun z => A (colGL j z * x.1, x.2) * conj (sA φ d (colGL j z * x.1, x.2))) =
          fun z => A x * conj (sA φ d (colGL j z * x.1, x.2) * chi j z) := by
        funext z
        rw [hAc, map_mul, conj_chi]
        ring
      rw [e, sA_succ]
      exact mean_mul_conj hK hM hKP (A x)
    refine (integral_colMean (j := j) (by omega) (B := fun x => ‖A x‖ * β x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hint ?_).trans
      (integral_congr_ae (Eventually.of_forall hmean))
    · intro γ hγ x
      rw [hAΓ γ hγ, sA_Hj hφ (j := 0) (by omega) hγ]
    · intro c hc a x
      rw [hAc, sA_colGL_real hφ (by omega) (by omega), map_mul, conj_chi, ← mul_assoc,
        mul_comm (chi c (-a)), mul_assoc (A x), ← chi_add, neg_neg, neg_add_cancel, chi_zero,
        mul_one]
    · refine ⟨U ⊓ V, hU.inter hV, fun x u hu => ?_⟩
      rw [hUA x u hu.1, sA_mem hVφ d x hu.2]
    · intro κ
      exact (hS d (by omega)).comp (continuous_id.prodMk continuous_const)
    · exact (hS d (by omega)).measurable
    · have e : (fun x => mean fun z => A (colGL j z * x.1, x.2) *
          conj (sA φ d (colGL j z * x.1, x.2))) = fun x => A x * conj (sA φ (d + 1) x) :=
        funext hmean
      rw [e]
      exact (hS (d + 1) hd).measurable
    · intro γ hγ x
      rw [hAΓ γ hγ, hβΓ γ hγ]
    · intro z x
      rw [norm_mul, RCLike.norm_conj, hAc, norm_mul, norm_chi, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := norm_sA_le hβc hφβ d (colGL j z * x.1, x.2)
      rwa [hβc] at this

theorem integral_whit {φ : AdelicGL m → ℂ} (hφ : WhitOK φ) {A : AdelicGL m → ℂ}
    {β : AdelicGL m → ℝ}
    (hAΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, A (γ • x) = A x)
    (hAc : ∀ c a x, A (colGL c a * x.1, x.2) = chi c (-a) * A x)
    (hAU : ∃ U : Subgroup (GL (Fin m) FiniteAdeles), IsOpen (U : Set (GL (Fin m) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, A (x.1, x.2 * u) = A x)
    (hA : Continuous A)
    (hβΓ : ∀ γ ∈ Hj (n := m) 0, ∀ x, β (γ • x) = β x)
    (hβc : ∀ c a x, β (colGL c a * x.1, x.2) = β x)
    (hφβ : ∀ x, ‖φ x‖ ≤ β x)
    (hint : IntegrableOn (fun x => ‖A x‖ * β x) (fundH (Hj (n := m) 0)) (haarA m)) :
    ∫ x in fundH (Hj (n := m) 0), A x * conj (φ x) ∂haarA m =
      ∫ x in fundH (Hj (n := m) 0), A x * conj (whit φ x) ∂haarA m := by
  rw [integral_chain hφ hAΓ hAc hAU hA hβΓ hβc hφβ hint m le_rfl]
  simp_rw [whit_eq_sA hφ]

end Selberg.Automorphic.JPSS
