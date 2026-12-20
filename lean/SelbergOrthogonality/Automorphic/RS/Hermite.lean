module

public import SelbergOrthogonality.Automorphic.Local.Block
public import SelbergOrthogonality.Automorphic.RS.Shintani

@[expose] public section

noncomputable section

open Matrix Finset Selberg.Automorphic.Local

namespace Selberg.Automorphic.RS

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem norm_det_le_one {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : Integral A) : ‖A.det‖ ≤ 1 := by
  rw [det_apply]
  refine norm_sum_le' _ _ zero_le_one fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  have h1 : ‖((σ.sign : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
  have h2 : ∏ i, ‖A (σ i) i‖ ≤ 1 := prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem integral_adjugate {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : Integral A) :
    Integral A.adjugate := by
  intro i j
  rw [adjugate_apply]
  refine norm_det_le_one fun a b => ?_
  by_cases h : a = j
  · subst h
    rw [updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  · rw [updateRow_ne h]
    exact hA a b

theorem integral_inv {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : Integral A) (hd : ‖A.det‖ = 1) :
    Integral A⁻¹ := by
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one,
    one_mul]
  exact integral_adjugate hA i j

theorem integral_near_zero {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : Integral A) : Near 0 A := by
  intro i j
  calc ‖A i j - (1 : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖
      ≤ max ‖A i j‖ ‖(1 : Matrix (Fin m) (Fin m) ℚ_[p]) i j‖ := by
        rw [sub_eq_add_neg, ← norm_neg ((1 : Matrix (Fin m) (Fin m) ℚ_[p]) i j)]
        exact Padic.nonarchimedean _ _
    _ ≤ 1 := max_le (hA i j) (norm_one_apply_le i j)
    _ = (p : ℝ) ^ (-((0 : ℕ) : ℤ)) := by simp

theorem mem_K_iff {g : GL (Fin m) ℚ_[p]} :
    g ∈ congr (p := p) m 0 ↔ Integral (g : Matrix (Fin m) (Fin m) ℚ_[p]) ∧
      Integral ((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) :=
  ⟨fun h => ⟨h.1.integral, h.2.integral⟩,
    fun h => ⟨integral_near_zero h.1, integral_near_zero h.2⟩⟩

theorem mem_K_of_det {g : GL (Fin m) ℚ_[p]} (hg : Integral (g : Matrix (Fin m) (Fin m) ℚ_[p]))
    (hd : ‖(g : Matrix (Fin m) (Fin m) ℚ_[p]).det‖ = 1) : g ∈ congr (p := p) m 0 := by
  refine mem_K_iff.mpr ⟨hg, ?_⟩
  rw [coe_units_inv]
  exact integral_inv hg hd

theorem exists_digit {y : ℚ_[p]} (hy : ‖y‖ ≤ 1) :
    ∃ a : ℕ, a < p ∧ ‖(y - a) / p‖ ≤ 1 := by
  set x : ℤ_[p] := Padic.lift y hy with hxdef
  have hxy : (x : ℚ_[p]) = y := rfl
  obtain ⟨a, ha, hx⟩ := PadicInt.exists_mem_range x
  refine ⟨a, ha, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd] at hx
  obtain ⟨z, hz⟩ := hx
  have hz' : y - a = (p : ℚ_[p]) * (z : ℚ_[p]) := by
    have h1 := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
    simp only [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, hxy] at h1
    exact h1
  rw [hz', mul_div_cancel_left₀ _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  exact PadicInt.norm_le_one z

theorem integral_blk {A : Matrix (Fin m) (Fin m) ℚ_[p]} {b c : Fin m → ℚ_[p]} {d : ℚ_[p]}
    (hA : Integral A) (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    Integral (blk A b c d) := by
  intro i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => simpa using hd
    | cast j => simpa using hc j
  | cast i => induction j using Fin.lastCases with
    | last => simpa using hb i
    | cast j => simpa using hA i j

theorem Integral.blk_A {A : Matrix (Fin m) (Fin m) ℚ_[p]} {b c : Fin m → ℚ_[p]} {d : ℚ_[p]}
    (h : Integral (blk A b c d)) : Integral A := fun i j => by
  simpa using h i.castSucc j.castSucc

theorem Integral.blk_b {A : Matrix (Fin m) (Fin m) ℚ_[p]} {b c : Fin m → ℚ_[p]} {d : ℚ_[p]}
    (h : Integral (blk A b c d)) (i : Fin m) : ‖b i‖ ≤ 1 := by
  simpa using h i.castSucc (Fin.last m)

theorem blk_inj {A A' : Matrix (Fin m) (Fin m) ℚ_[p]} {b b' c c' : Fin m → ℚ_[p]} {d d' : ℚ_[p]}
    (h : blk A b c d = blk A' b' c' d') : A = A' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simpa using congrFun (congrFun h i.castSucc) j.castSucc
  · funext i
    simpa using congrFun (congrFun h i.castSucc) (Fin.last m)
  · funext j
    simpa using congrFun (congrFun h (Fin.last m)) j.castSucc
  · simpa using congrFun (congrFun h (Fin.last m)) (Fin.last m)

theorem integral_one : Integral (1 : Matrix (Fin m) (Fin m) ℚ_[p]) := fun i j => norm_one_apply_le i j

def blkGL (A : GL (Fin m) ℚ_[p]) (b : Fin m → ℚ_[p]) (d : ℚ_[p]) (hd : d ≠ 0) :
    GL (Fin (m + 1)) ℚ_[p] where
  val := blk (A : Matrix (Fin m) (Fin m) ℚ_[p]) b 0 d
  inv := blk ((A⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p])
    (-(d⁻¹ • (((A⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) *ᵥ b))) 0 d⁻¹
  val_inv := by
    rw [blk_mul, ← blk_one]
    congr 1
    · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp
    · rw [mulVec_neg, mulVec_smul, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_mulVec, neg_add_cancel]
    · simp
    · simp [mul_inv_cancel₀ hd]
  inv_val := by
    rw [blk_mul, ← blk_one]
    congr 1
    · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp
    · rw [smul_neg, smul_smul, mul_inv_cancel₀ hd, one_smul, add_neg_cancel]
    · simp
    · simp [inv_mul_cancel₀ hd]

@[simp] theorem coe_blkGL (A : GL (Fin m) ℚ_[p]) (b : Fin m → ℚ_[p]) (d : ℚ_[p]) (hd : d ≠ 0) :
    ((blkGL A b d hd : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) =
      blk (A : Matrix (Fin m) (Fin m) ℚ_[p]) b 0 d := rfl

def pGL (σ : Equiv.Perm (Fin m)) : GL (Fin m) ℚ_[p] :=
  (permMatrixHom (n := Fin m) (R := ℚ_[p])).toHomUnits σ

theorem coe_pGL (σ : Equiv.Perm (Fin m)) :
    ((pGL (p := p) σ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) = σ⁻¹.permMatrix ℚ_[p] :=
  rfl

theorem pGL_inv (σ : Equiv.Perm (Fin m)) : (pGL (p := p) σ)⁻¹ = pGL σ⁻¹ :=
  (map_inv (permMatrixHom (n := Fin m) (R := ℚ_[p])).toHomUnits σ).symm

theorem mul_pGL_apply (M : Matrix (Fin m) (Fin m) ℚ_[p]) (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    (M * ((pGL σ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p])) i j = M i (σ j) := by
  rw [coe_pGL, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id,
    Equiv.Perm.inv_def, Equiv.symm_symm]

theorem integral_permMatrix (σ : Equiv.Perm (Fin m)) :
    Integral (σ.permMatrix ℚ_[p]) := by
  intro i j
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  split_ifs <;> simp

theorem pGL_mem_K (σ : Equiv.Perm (Fin m)) : pGL (p := p) σ ∈ congr (p := p) m 0 := by
  refine mem_K_iff.mpr ⟨?_, ?_⟩
  · rw [coe_pGL]
    exact integral_permMatrix σ⁻¹
  · rw [pGL_inv, coe_pGL]
    exact integral_permMatrix σ⁻¹⁻¹

theorem mul_blk_col_cast (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) (c : Fin m → ℚ_[p])
    (e : ℚ_[p]) (i : Fin (m + 1)) (j : Fin m) :
    (M * blk 1 0 c e) i j.castSucc = M i j.castSucc + M i (Fin.last m) * c j := by
  rw [mul_apply, Fin.sum_univ_castSucc]
  simp [one_apply]

theorem mul_blk_col_last (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) (c : Fin m → ℚ_[p])
    (e : ℚ_[p]) (i : Fin (m + 1)) :
    (M * blk 1 0 c e) i (Fin.last m) = M i (Fin.last m) * e := by
  rw [mul_apply, Fin.sum_univ_castSucc]
  simp

theorem norm_mulVec_le {M : Matrix (Fin m) (Fin m) ℚ_[p]} (hM : Integral M) {v : Fin m → ℚ_[p]}
    (hv : ∀ i, ‖v i‖ ≤ 1) (i : Fin m) : ‖(M *ᵥ v) i‖ ≤ 1 := by
  rw [mulVec, dotProduct]
  refine norm_sum_le' _ _ zero_le_one fun l _ => ?_
  rw [norm_mul]
  calc ‖M i l‖ * ‖v l‖ ≤ 1 * 1 := mul_le_mul (hM i l) (hv l) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

def Dig (y : ℚ_[p]) : Prop := ∃ d : ℕ, d < p ∧ y = d

def IsHerm (ε : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℚ_[p]) : Prop :=
  ∀ i j, (i = j → M i j = (p : ℚ_[p]) ^ ind ε i) ∧
    (i ≠ j → ¬ (i < j ∧ i ∈ ε ∧ j ∉ ε) → M i j = 0) ∧
    (i < j → i ∈ ε → j ∉ ε → Dig (M i j))

def nM (ε : Finset (Fin m)) (a : Pos ε → Fin p) : Matrix (Fin m) (Fin m) ℚ_[p] :=
  Matrix.of fun i j => if h : i < j ∧ i ∈ ε ∧ j ∉ ε then (((a ⟨(i, j), h⟩ : Fin p) : ℕ) : ℚ_[p])
    else 0

theorem uM_eq (ε : Finset (Fin m)) (a : Pos ε → Fin p) : uM ε a = 1 + nM ε a := by
  ext i j
  simp only [uM, nM, of_apply, Matrix.add_apply, one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem nM_mul_nM_apply {ε ε' : Finset (Fin m)} (a : Pos ε → Fin p) (a' : Pos ε' → Fin p)
    (i j : Fin m) (h : ∀ k, i < k → k < j → k ∉ ε → k ∈ ε' → False) :
    (nM ε a * nM ε' a') i j = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun k _ => ?_
  simp only [nM, of_apply]
  split_ifs with h1 h2
  · exact (h k h1.1 h2.1 h1.2.2 h2.2.1).elim
  all_goals simp

theorem nM_mul_nM (ε : Finset (Fin m)) (a a' : Pos ε → Fin p) : nM ε a * nM ε a' = 0 := by
  ext i j
  exact nM_mul_nM_apply a a' i j fun k _ _ h1 h2 => h1 h2

theorem nM_mulVec_eq_zero (ε : Finset (Fin m)) (a : Pos ε → Fin p) {b : Fin m → ℚ_[p]}
    (hb : ∀ j, j ∉ ε → b j = 0) : nM ε a *ᵥ b = 0 := by
  funext i
  rw [mulVec, dotProduct, Pi.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  simp only [nM, of_apply]
  split_ifs with h1
  · rw [hb k h1.2.2, mul_zero]
  · rw [zero_mul]

theorem integral_nM (ε : Finset (Fin m)) (a : Pos ε → Fin p) : Integral (nM ε a) := by
  intro i j
  simp only [nM, of_apply]
  split_ifs
  · exact_mod_cast Padic.norm_int_le_one (((a _ : Fin p) : ℕ) : ℤ)
  · simp

theorem coe_pN_ind (ε : Finset (Fin m)) :
    ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) =
      diagonal fun i => (p : ℚ_[p]) ^ ind ε i := by
  rw [pN, coe_pD]
  congr 1
  funext i
  rw [zpow_natCast]

theorem herm_eq {ε : Finset (Fin m)} {M : Matrix (Fin m) (Fin m) ℚ_[p]} (hM : IsHerm ε M) :
    ∃ a : Pos ε → Fin p, M = uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) :
      Matrix (Fin m) (Fin m) ℚ_[p]) := by
  refine ⟨fun q => ⟨Classical.choose ((hM q.1.1 q.1.2).2.2 q.2.1 q.2.2.1 q.2.2.2),
    (Classical.choose_spec ((hM q.1.1 q.1.2).2.2 q.2.1 q.2.2.1 q.2.2.2)).1⟩, ?_⟩
  ext i j
  rw [coe_pN_ind, mul_diagonal]
  simp only [uM, of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, one_mul]
    exact (hM i i).1 rfl
  · simp only [hij, ↓reduceIte]
    by_cases hq : i < j ∧ i ∈ ε ∧ j ∉ ε
    · simp only [hq, not_false_eq_true, and_self, ↓reduceDIte, ind, ↓reduceIte, pow_zero, mul_one]
      exact (Classical.choose_spec ((hM i j).2.2 hq.1 hq.2.1 hq.2.2)).2
    · simp only [hq, ↓reduceDIte, zero_mul]
      exact (hM i j).2.1 hij hq

theorem reduce (ε : Finset (Fin m)) (a : Pos ε → Fin p) {b : Fin m → ℚ_[p]}
    (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∃ y : Fin m → ℚ_[p], (∀ i, ‖y i‖ ≤ 1) ∧ ∀ i,
      (i ∈ ε → Dig (((uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) :
        Matrix (Fin m) (Fin m) ℚ_[p])) *ᵥ y + b) i)) ∧
      (i ∉ ε → ((uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) :
        Matrix (Fin m) (Fin m) ℚ_[p])) *ᵥ y + b) i = 0) := by
  set N := nM ε a with hN
  set z : Fin m → ℚ_[p] := b - N *ᵥ b with hz
  have hzi : ∀ i, ‖z i‖ ≤ 1 := fun i => by
    rw [hz, Pi.sub_apply, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le (hb i) ?_)
    rw [norm_neg]
    exact norm_mulVec_le (integral_nM ε a) hb i
  have hd : ∀ i, ∃ d : ℕ, d < p ∧ ‖(z i - d) / p‖ ≤ 1 := fun i => exists_digit (hzi i)
  choose d hdp hdn using hd
  set b' : Fin m → ℚ_[p] := fun i => if i ∈ ε then (d i : ℚ_[p]) else 0 with hb'
  set y : Fin m → ℚ_[p] := fun i => if i ∈ ε then (b' i - z i) / p else -z i with hy
  have hDy : (diagonal fun i => (p : ℚ_[p]) ^ ind ε i) *ᵥ y = b' - z := by
    funext i
    rw [mulVec_diagonal, Pi.sub_apply, hy, hb', ind]
    by_cases hi : i ∈ ε
    · simp only [hi, ↓reduceIte, pow_one]
      rw [mul_div_cancel₀ _ p_ne_zero']
    · simp [hi]
  have hNb' : N *ᵥ b' = 0 := nM_mulVec_eq_zero ε a fun j hj => by simp [hb', hj]
  have key : (uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) :
      Matrix (Fin m) (Fin m) ℚ_[p])) *ᵥ y + b = b' := by
    rw [coe_pN_ind, ← mulVec_mulVec, hDy, uM_eq, ← hN, add_mulVec, one_mulVec, mulVec_sub, hNb',
      hz, mulVec_sub, mulVec_mulVec, nM_mul_nM, zero_mulVec]
    abel
  refine ⟨y, fun i => ?_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [hy]
    by_cases hi : i ∈ ε
    · simp only [hi, ↓reduceIte, hb']
      rw [← neg_sub, neg_div, norm_neg]
      exact hdn i
    · simp only [hi, ↓reduceIte, norm_neg]
      exact hzi i
  · rw [key]
    exact ⟨d i, hdp i, by simp [hb', hi]⟩
  · rw [key]
    simp [hb', hi]

theorem ind_map_castSucc (ε : Finset (Fin m)) (i : Fin m) :
    ind (ε.map Fin.castSuccEmb) i.castSucc = ind ε i := by
  simp [ind]

theorem ind_insert_map_castSucc (ε : Finset (Fin m)) (i : Fin m) :
    ind (insert (Fin.last m) (ε.map Fin.castSuccEmb)) i.castSucc = ind ε i := by
  simp [ind, Fin.castSucc_ne_last]

theorem herm_blk_one {ε : Finset (Fin m)} {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : IsHerm ε A)
    {b : Fin m → ℚ_[p]} (hb1 : ∀ i, i ∈ ε → Dig (b i)) (hb0 : ∀ i, i ∉ ε → b i = 0) :
    IsHerm (ε.map Fin.castSuccEmb) (blk A b 0 1) := by
  intro i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => exact ⟨fun _ => by simp [ind], fun h => (h rfl).elim, fun h => (lt_irrefl _ h).elim⟩
    | cast j =>
      refine ⟨fun h => (Fin.castSucc_ne_last j h.symm).elim, fun _ _ => by simp,
        fun h => (not_lt.mpr (Fin.castSucc_lt_last j).le h).elim⟩
  | cast i => induction j using Fin.lastCases with
    | last =>
      refine ⟨fun h => (Fin.castSucc_ne_last i h).elim, fun _ h => ?_, fun _ h _ => ?_⟩
      · rw [blk_cl]
        refine hb0 i fun hi => h ⟨Fin.castSucc_lt_last i, ?_, ?_⟩
        · simpa using hi
        · simp
      · rw [blk_cl]
        exact hb1 i (by simpa using h)
    | cast j =>
      obtain ⟨h1, h2, h3⟩ := hA i j
      refine ⟨fun h => ?_, fun h h' => ?_, fun h h' h'' => ?_⟩
      · rw [blk_cc, ind_map_castSucc]
        exact h1 (Fin.castSucc_inj.mp h)
      · rw [blk_cc]
        refine h2 (fun e => h (congrArg _ e)) fun hq => h' ⟨?_, ?_, ?_⟩
        · exact Fin.castSucc_lt_castSucc_iff.mpr hq.1
        · simpa using hq.2.1
        · simpa using hq.2.2
      · rw [blk_cc]
        exact h3 (Fin.castSucc_lt_castSucc_iff.mp h) (by simpa using h') (by simpa using h'')

theorem herm_blk_p {ε : Finset (Fin m)} {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : IsHerm ε A) :
    IsHerm (insert (Fin.last m) (ε.map Fin.castSuccEmb)) (blk A 0 0 (p : ℚ_[p])) := by
  intro i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => exact ⟨fun _ => by simp [ind], fun h => (h rfl).elim, fun h => (lt_irrefl _ h).elim⟩
    | cast j =>
      refine ⟨fun h => (Fin.castSucc_ne_last j h.symm).elim, fun _ _ => by simp,
        fun h => (not_lt.mpr (Fin.castSucc_lt_last j).le h).elim⟩
  | cast i => induction j using Fin.lastCases with
    | last =>
      refine ⟨fun h => (Fin.castSucc_ne_last i h).elim, fun _ _ => by simp, fun _ _ h => ?_⟩
      exact (h (mem_insert_self _ _)).elim
    | cast j =>
      obtain ⟨h1, h2, h3⟩ := hA i j
      refine ⟨fun h => ?_, fun h h' => ?_, fun h h' h'' => ?_⟩
      · rw [blk_cc, ind_insert_map_castSucc]
        exact h1 (Fin.castSucc_inj.mp h)
      · rw [blk_cc]
        refine h2 (fun e => h (congrArg _ e)) fun hq => h' ⟨?_, ?_, ?_⟩
        · exact Fin.castSucc_lt_castSucc_iff.mpr hq.1
        · simp [hq.2.1]
        · simp [hq.2.2, Fin.castSucc_ne_last]
      · rw [blk_cc]
        exact h3 (Fin.castSucc_lt_castSucc_iff.mp h) (by simpa [Fin.castSucc_ne_last] using h')
          (by simpa using h'')

theorem det_ne_zero_GL (h : GL (Fin m) ℚ_[p]) : (h : Matrix (Fin m) (Fin m) ℚ_[p]).det ≠ 0 := by
  intro h0
  have e := congrArg Matrix.det (Units.mul_inv h)
  rw [det_mul, h0, zero_mul, det_one] at e
  exact zero_ne_one e

theorem norm_cases {x : ℚ_[p]} (hx : x ≠ 0) (h1 : (p : ℝ)⁻¹ ≤ ‖x‖) (h2 : ‖x‖ ≤ 1) :
    ‖x‖ = 1 ∨ ‖x‖ = (p : ℝ)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation hx] at h1 h2 ⊢
  have hp := one_lt_p (p := p)
  have a1 : (-1 : ℤ) ≤ -x.valuation := by
    rw [← zpow_le_zpow_iff_right₀ hp, _root_.zpow_neg_one]
    exact h1
  have a2 : -x.valuation ≤ 0 := by
    rw [← zpow_le_zpow_iff_right₀ hp, zpow_zero]
    exact h2
  rcases (show -x.valuation = 0 ∨ -x.valuation = -1 by omega) with h | h <;> rw [h]
  · left
    exact zpow_zero _
  · right
    exact _root_.zpow_neg_one _

def lowGL (c : Fin m → ℚ_[p]) (e : ℚ_[p]) (he : e ≠ 0) : GL (Fin (m + 1)) ℚ_[p] where
  val := blk 1 0 c e
  inv := blk 1 0 (-(e⁻¹ • c)) e⁻¹
  val_inv := by
    rw [blk_mul, ← blk_one]
    simp [smul_smul, he]
  inv_val := by
    rw [blk_mul, ← blk_one]
    simp [he]

theorem lowGL_mem_K {c : Fin m → ℚ_[p]} {e : ℚ_[p]} (he : e ≠ 0) (hc : ∀ j, ‖c j‖ ≤ 1)
    (he1 : ‖e‖ = 1) : lowGL c e he ∈ congr (p := p) (m + 1) 0 := by
  refine mem_K_iff.mpr ⟨integral_blk integral_one (fun _ => by simp) hc he1.le, ?_⟩
  refine integral_blk integral_one (fun _ => by simp) (fun j => ?_) (by simp [he1])
  rw [Pi.neg_apply, norm_neg, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, he1, inv_one, one_mul]
  exact hc j

theorem exists_lastRow (h : GL (Fin (m + 1)) ℚ_[p])
    (hh : Integral (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]))
    (hi : Integral ((p : ℚ_[p]) • ((h⁻¹ : GL (Fin (m + 1)) ℚ_[p]) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]))) :
    ∃ κ ∈ congr (p := p) (m + 1) 0, ∃ d : ℚ_[p], (d = 1 ∨ d = p) ∧
      (∀ j : Fin m, ((h * κ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p])
        (Fin.last m) j.castSucc = 0) ∧
      ((h * κ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p])
        (Fin.last m) (Fin.last m) = d := by
  obtain ⟨H, hH⟩ : ∃ H, H = (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) := ⟨_, rfl⟩
  rw [← hH] at hh
  obtain ⟨j0, -, hj0⟩ := exists_max_image univ (fun j => ‖H (Fin.last m) j‖) univ_nonempty
  obtain ⟨r0, hr0d⟩ : ∃ r0, r0 = H (Fin.last m) j0 := ⟨_, rfl⟩
  have hj0' : ∀ j, ‖H (Fin.last m) j‖ ≤ ‖r0‖ := fun j => hr0d ▸ hj0 j (mem_univ _)
  have hr0 : r0 ≠ 0 := by
    intro h0
    apply det_ne_zero_GL h
    rw [← hH]
    refine det_eq_zero_of_row_eq_zero (Fin.last m) fun j => ?_
    have := hj0' j
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hlow : (p : ℝ)⁻¹ ≤ ‖r0‖ := by
    have e : H * ((p : ℚ_[p]) • ((h⁻¹ : GL (Fin (m + 1)) ℚ_[p]) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p])) = (p : ℚ_[p]) • 1 := by
      rw [mul_smul_comm, hH, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e2 := congrFun (congrFun e (Fin.last m)) (Fin.last m)
    rw [mul_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at e2
    rw [← Padic.norm_p, ← e2]
    refine norm_sum_le' _ _ (norm_nonneg _) fun k _ => ?_
    rw [norm_mul]
    calc _ ≤ ‖r0‖ * 1 := mul_le_mul (hj0' k) (hi k _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖r0‖ := mul_one _
  obtain ⟨d, hd, hdn⟩ : ∃ d : ℚ_[p], (d = 1 ∨ d = p) ∧ ‖d‖ = ‖r0‖ := by
    rcases norm_cases hr0 hlow (hr0d ▸ hh _ _) with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [h1, norm_one]⟩
    · exact ⟨p, Or.inr rfl, by rw [h1, Padic.norm_p]⟩
  have hd0 : d ≠ 0 := by
    rcases hd with rfl | rfl
    · exact one_ne_zero
    · exact p_ne_zero'
  set σ := Equiv.swap j0 (Fin.last m) with hσ
  have hσl : σ (Fin.last m) = j0 := Equiv.swap_apply_right _ _
  set c : Fin m → ℚ_[p] := fun j => -(H (Fin.last m) (σ j.castSucc)) / r0 with hc
  have he0 : d / r0 ≠ 0 := div_ne_zero hd0 hr0
  have hcn : ∀ j, ‖c j‖ ≤ 1 := fun j => by
    rw [hc, norm_div, norm_neg, div_le_one (norm_pos_iff.mpr hr0)]
    exact hj0' _
  have hen : ‖d / r0‖ = 1 := by
    rw [norm_div, hdn, div_self (norm_ne_zero_iff.mpr hr0)]
  refine ⟨pGL σ * lowGL c (d / r0) he0, mul_mem (pGL_mem_K σ) (lowGL_mem_K he0 hcn hen), d, hd,
    fun j => ?_, ?_⟩
  · rw [← mul_assoc, Units.val_mul, Units.val_mul, ← hH]
    change ((H * ((pGL σ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]))
      * blk 1 0 c (d / r0)) (Fin.last m) j.castSucc = 0
    rw [mul_blk_col_cast, mul_pGL_apply, mul_pGL_apply, hσl, ← hr0d, hc]
    field_simp
    ring
  · rw [← mul_assoc, Units.val_mul, Units.val_mul, ← hH]
    change ((H * ((pGL σ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]))
      * blk 1 0 c (d / r0)) (Fin.last m) (Fin.last m) = d
    rw [mul_blk_col_last, mul_pGL_apply, hσl, ← hr0d]
    field_simp

theorem smul_blk (x : ℚ_[p]) (A : Matrix (Fin m) (Fin m) ℚ_[p]) (b c : Fin m → ℚ_[p]) (d : ℚ_[p]) :
    x • blk A b c d = blk (x • A) (x • b) (x • c) (x * d) :=
  blk_ext (fun i j => by simp) (fun i => by simp) (fun j => by simp) (by simp)

theorem blk_mul_colM_mul_embM (M K : Matrix (Fin m) (Fin m) ℚ_[p]) (b y : Fin m → ℚ_[p])
    (d : ℚ_[p]) : blk M b 0 d * colM (-y) * embM K = blk (M * K) (b - M *ᵥ y) 0 d := by
  simp only [colM, embM, blk_mul]
  congr 1
  · simp
  · simp [sub_eq_add_neg, mulVec_neg, add_comm]
  · simp
  · simp

theorem exists_herm : ∀ (m : ℕ) (h : GL (Fin m) ℚ_[p]),
    Integral (h : Matrix (Fin m) (Fin m) ℚ_[p]) →
    Integral ((p : ℚ_[p]) • ((h⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p])) →
    ∃ (ε : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℚ_[p]) (κ : GL (Fin m) ℚ_[p]),
      κ ∈ congr (p := p) m 0 ∧ IsHerm ε M ∧ (h : Matrix (Fin m) (Fin m) ℚ_[p]) = M * κ
  | 0, h, _, _ => ⟨∅, 1, 1, one_mem _, fun i => i.elim0, by ext i; exact i.elim0⟩
  | m + 1, h, hh, hi => by
    obtain ⟨κ, hκ, d, hd, hrow, hcorner⟩ := exists_lastRow h hh hi
    have hd0 : d ≠ 0 := by
      rcases hd with rfl | rfl
      · exact one_ne_zero
      · exact p_ne_zero'
    obtain ⟨h2, hh2⟩ : ∃ h2, h2 = h * κ := ⟨_, rfl⟩
    rw [← hh2] at hrow hcorner
    set A : Matrix (Fin m) (Fin m) ℚ_[p] := fun i j =>
      (h2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) i.castSucc j.castSucc with hAdef
    set b : Fin m → ℚ_[p] := fun i =>
      (h2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) i.castSucc (Fin.last m) with hbdef
    have hblk : blk A b 0 d = (h2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) :=
      blk_ext (fun i j => blk_cc _ _ _ _ i j) (fun i => blk_cl _ _ _ _ i)
        (fun j => by rw [blk_lc, hrow j]; rfl) (by rw [blk_ll, hcorner])
    have hint2 : Integral (h2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) := by
      rw [hh2, Units.val_mul]
      exact hh.mul hκ.1.integral
    have hinv2 : Integral ((p : ℚ_[p]) • ((h2⁻¹ : GL (Fin (m + 1)) ℚ_[p]) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p])) := by
      rw [hh2, _root_.mul_inv_rev, Units.val_mul, ← mul_smul_comm]
      exact hκ.2.integral.mul hi
    obtain ⟨A2, b2, c2, d2, hN⟩ : ∃ A2 b2 c2 d2, blk A2 b2 c2 d2 =
        ((h2⁻¹ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) :=
      ⟨_, _, _, _, blk_eta _⟩
    have hmul : blk A b 0 d * blk A2 b2 c2 d2 = blk 1 0 0 1 := by
      rw [hblk, hN, ← Units.val_mul, mul_inv_cancel, Units.val_one, blk_one]
    rw [blk_mul] at hmul
    obtain ⟨hm1, -, hm3, -⟩ := blk_inj hmul
    have hc2 : c2 = 0 := by
      simpa [hd0] using hm3
    rw [hc2] at hm1
    have hAA : A * A2 = 1 := by simpa using hm1
    let AG : GL (Fin m) ℚ_[p] := ⟨A, A2, hAA, mul_eq_one_comm.mp hAA⟩
    have hGL : h2 = blkGL AG b d hd0 := Units.ext hblk.symm
    have hinvblk : ((h2⁻¹ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) =
        blk A2 (-(d⁻¹ • (A2 *ᵥ b))) 0 d⁻¹ := by
      rw [hGL]
      rfl
    rw [hinvblk, smul_blk] at hinv2
    rw [← hblk] at hint2
    have hAi : Integral A := Integral.blk_A hint2
    have hbi : ∀ i, ‖b i‖ ≤ 1 := Integral.blk_b hint2
    obtain ⟨ε', M', κA, hκA, hM', hAeq⟩ := exists_herm m AG hAi (Integral.blk_A hinv2)
    obtain ⟨a', ha'⟩ := herm_eq hM'
    have hκAi : Integral (κA : Matrix (Fin m) (Fin m) ℚ_[p]) := hκA.1.integral
    have key : ∃ (y : Fin m → ℚ_[p]) (ε : Finset (Fin (m + 1))) (b'' : Fin m → ℚ_[p]),
        (∀ i, ‖y i‖ ≤ 1) ∧ IsHerm ε (blk M' b'' 0 d) ∧ b'' = M' *ᵥ y + b := by
      rcases hd with rfl | rfl
      · obtain ⟨y, hy, hred⟩ := reduce ε' a' hbi
        rw [← ha'] at hred
        exact ⟨y, _, _, hy, herm_blk_one hM' (fun i hi => (hred i).1 hi) (fun i hi => (hred i).2 hi),
          rfl⟩
      · have e : (p : ℚ_[p]) • -((p : ℚ_[p])⁻¹ • (A2 *ᵥ b)) = -(A2 *ᵥ b) := by
          rw [smul_neg, smul_smul, mul_inv_cancel₀ p_ne_zero', one_smul]
        have hv : ∀ i, ‖(A2 *ᵥ b) i‖ ≤ 1 := fun i => by
          have := Integral.blk_b hinv2 i
          rwa [e, Pi.neg_apply, norm_neg] at this
        refine ⟨-(κA *ᵥ (A2 *ᵥ b)), _, 0, fun i => ?_, herm_blk_p hM', ?_⟩
        · rw [Pi.neg_apply, norm_neg]
          exact norm_mulVec_le hκAi hv i
        · have hA' : (AG : Matrix (Fin m) (Fin m) ℚ_[p]) = A := rfl
          rw [mulVec_neg, mulVec_mulVec, ← hAeq, hA', mulVec_mulVec, hAA, one_mulVec,
            neg_add_cancel]
    obtain ⟨y, ε, b'', hy, hH, hb''⟩ := key
    refine ⟨ε, blk M' b'' 0 d, colU (-y) * emb κA * κ⁻¹, ?_, hH, ?_⟩
    · refine mul_mem (mul_mem (colU_mem_congr fun i => ?_) (emb_mem_congr hκA)) (inv_mem hκ)
      rw [Pi.neg_apply, norm_neg, Nat.cast_zero, neg_zero, zpow_zero]
      exact hy i
    · have e1 : h = h2 * κ⁻¹ := by rw [hh2, mul_inv_cancel_right]
      rw [e1, Units.val_mul, Units.val_mul, Units.val_mul, coe_colU, coe_emb, ← mul_assoc,
        ← mul_assoc, blk_mul_colM_mul_embM, ← hAeq, hb'', add_sub_cancel_left]
      rw [hblk]

theorem nM_diag (ε : Finset (Fin m)) (a : Pos ε → Fin p) (i : Fin m) : nM ε a i i = 0 := by
  simp [nM]

theorem one_sub_nM_mul_uM (ε : Finset (Fin m)) (a : Pos ε → Fin p) :
    (1 - nM ε a) * uM ε a = 1 := by
  rw [uM_eq, sub_mul, one_mul, mul_add, mul_one, nM_mul_nM]
  abel

theorem uniq_eq {ε ε' : Finset (Fin m)} (a : Pos ε → Fin p) (a' : Pos ε' → Fin p)
    (κ : Matrix (Fin m) (Fin m) ℚ_[p])
    (h : uM ε' a' * ((pN (p := p) (ind ε') : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) =
      uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * κ)
    (i j : Fin m) :
    (1 + nM ε' a' - nM ε a - nM ε a * nM ε' a') i j * (p : ℚ_[p]) ^ ind ε' j =
      (p : ℚ_[p]) ^ ind ε i * κ i j := by
  have e : (1 - nM ε a) * (uM ε' a' * ((pN (p := p) (ind ε') : GL (Fin m) ℚ_[p]) :
      Matrix (Fin m) (Fin m) ℚ_[p])) = (1 - nM ε a) * (uM ε a * ((pN (p := p) (ind ε) :
      GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * κ) := by rw [h]
  rw [mul_assoc, ← mul_assoc (1 - nM ε a), ← mul_assoc (1 - nM ε a), one_sub_nM_mul_uM, one_mul,
    coe_pN_ind, coe_pN_ind] at e
  have e2 := congrFun (congrFun e i) j
  rw [mul_diagonal, diagonal_mul] at e2
  have e3 : (1 - nM ε a) * uM ε' a' = 1 + nM ε' a' - nM ε a - nM ε a * nM ε' a' := by
    rw [uM_eq, sub_mul, one_mul, mul_add, mul_one]
    abel
  rw [← e3]
  exact e2

theorem uniq_ind {ε ε' : Finset (Fin m)} (a : Pos ε → Fin p) (a' : Pos ε' → Fin p)
    {κ : Matrix (Fin m) (Fin m) ℚ_[p]} (hκ : Integral κ)
    (h : uM ε' a' * ((pN (p := p) (ind ε') : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) =
      uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * κ)
    (i : Fin m) : ind ε i ≤ ind ε' i := by
  have e := uniq_eq a a' κ h i i
  have hN : (nM ε a * nM ε' a') i i = 0 :=
    nM_mul_nM_apply a a' i i fun k h1 h2 _ _ => lt_asymm h1 h2
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, one_apply_eq, nM_diag, nM_diag, hN,
    add_zero, sub_zero, sub_zero, one_mul] at e
  have e2 := congrArg norm e
  rw [norm_mul, norm_pow, norm_pow, Padic.norm_p] at e2
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith [one_lt_p (p := p)])
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_p (p := p))
  rw [← pow_le_pow_iff_right_of_lt_one₀ hp0 hp1, e2]
  calc (p : ℝ)⁻¹ ^ ind ε i * ‖κ i i‖ ≤ (p : ℝ)⁻¹ ^ ind ε i * 1 :=
        mul_le_mul_of_nonneg_left (hκ i i) (pow_nonneg hp0.le _)
    _ = _ := mul_one _

theorem ind_injective : Function.Injective (ind : Finset (Fin m) → Fin m → ℕ) := by
  intro ε ε' h
  ext i
  have := congrFun h i
  simp only [ind] at this
  split_ifs at this with h1 h2 h2 <;> simp_all

theorem uniq_a {ε : Finset (Fin m)} (a a' : Pos ε → Fin p)
    {κ : Matrix (Fin m) (Fin m) ℚ_[p]} (hκ : Integral κ)
    (h : uM ε a' * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) =
      uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * κ) :
    a = a' := by
  funext q
  obtain ⟨⟨i, j⟩, hij, hi, hj⟩ := q
  have e := uniq_eq a a' κ h i j
  have hN : (nM ε a * nM ε a') i j = 0 := by rw [nM_mul_nM]; rfl
  have hq : i < j ∧ i ∈ ε ∧ j ∉ ε := ⟨hij, hi, hj⟩
  have hij' : i ≠ j := ne_of_lt hij
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, one_apply_ne hij', hN, sub_zero,
    zero_add] at e
  simp only [nM, of_apply, hq, not_false_eq_true, and_self, ↓reduceDIte, ind,
    ↓reduceIte, pow_zero, mul_one, pow_one] at e
  have e2 : ‖(((((a' ⟨(i, j), hq⟩ : Fin p) : ℕ) : ℤ) - (((a ⟨(i, j), hq⟩ : Fin p) : ℕ) : ℤ) : ℤ) :
      ℚ_[p])‖ < 1 := by
    push_cast
    rw [e, norm_mul, Padic.norm_p]
    calc (p : ℝ)⁻¹ * ‖κ i j‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hκ i j) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ (one_lt_p (p := p))
  rw [Padic.norm_intCast_lt_one_iff] at e2
  have h0 := Int.eq_zero_of_abs_lt_dvd e2 (by
    have h1 := (a ⟨(i, j), hq⟩).isLt
    have h2 := (a' ⟨(i, j), hq⟩).isLt
    rw [abs_lt]
    constructor <;> omega)
  exact Fin.ext (by omega)

theorem norm_det_K {κ : GL (Fin m) ℚ_[p]} (hκ : κ ∈ congr (p := p) m 0) :
    ‖(κ : Matrix (Fin m) (Fin m) ℚ_[p]).det‖ = 1 := by
  have h1 := norm_det_le_one hκ.1.integral
  have h2 := norm_det_le_one hκ.2.integral
  have e : (κ : Matrix (Fin m) (Fin m) ℚ_[p]).det *
      ((κ⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]).det = 1 := by
    rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  have e' := congrArg norm e
  rw [norm_mul, norm_one] at e'
  nlinarith [norm_nonneg (κ : Matrix (Fin m) (Fin m) ℚ_[p]).det,
    norm_nonneg ((κ⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]).det]

theorem norm_det_pN (ε : Finset (Fin m)) :
    ‖((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]).det‖ =
      ‖(p : ℚ_[p])‖ ^ ε.card := by
  rw [coe_pN_ind, det_diagonal, prod_pow_eq_pow_sum, norm_pow]
  congr 1
  simp [ind]

theorem norm_det_herm (ε : Finset (Fin m)) (a : Pos ε → Fin p) :
    ‖(uM ε a * ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) :
      Matrix (Fin m) (Fin m) ℚ_[p])).det‖ = ‖(p : ℚ_[p])‖ ^ ε.card := by
  rw [det_mul, det_uM, one_mul]
  exact norm_det_pN ε

theorem rep_eq_of_K {k : ℕ} {x y : Idx p m k}
    (h : (rep x)⁻¹ * rep y ∈ congr (p := p) m 0) : x = y := by
  obtain ⟨⟨ε, hε⟩, a⟩ := x
  obtain ⟨⟨ε', hε'⟩, a'⟩ := y
  have e1 := congrArg (fun g : GL (Fin m) ℚ_[p] => (g : Matrix (Fin m) (Fin m) ℚ_[p]))
    (mul_inv_cancel_left (rep (⟨⟨ε, hε⟩, a⟩ : Idx p m k)) (rep (⟨⟨ε', hε'⟩, a'⟩ : Idx p m k))).symm
  have e2 := congrArg (fun g : GL (Fin m) ℚ_[p] => (g : Matrix (Fin m) (Fin m) ℚ_[p]))
    (mul_inv_cancel_left (rep (⟨⟨ε', hε'⟩, a'⟩ : Idx p m k)) (rep (⟨⟨ε, hε⟩, a⟩ : Idx p m k))).symm
  have h' : (rep (⟨⟨ε', hε'⟩, a'⟩ : Idx p m k))⁻¹ * rep (⟨⟨ε, hε⟩, a⟩ : Idx p m k) ∈
      congr (p := p) m 0 := by
    have := inv_mem h
    rwa [_root_.mul_inv_rev, inv_inv] at this
  have hεε : ε = ε' := ind_injective (funext fun i =>
    le_antisymm (uniq_ind a a' h.1.integral (by simpa only [rep, Units.val_mul, coe_uGL,
      mul_assoc] using e1) i)
      (uniq_ind a' a h'.1.integral (by simpa only [rep, Units.val_mul, coe_uGL,
      mul_assoc] using e2) i))
  subst hεε
  have := uniq_a a a' h.1.integral (by simpa only [rep, Units.val_mul, coe_uGL, mul_assoc] using e1)
  subst this
  rfl

theorem cosetReps_local {k : ℕ} (h : GL (Fin m) ℚ_[p])
    (hh : Integral (h : Matrix (Fin m) (Fin m) ℚ_[p]))
    (hi : Integral ((p : ℚ_[p]) • ((h⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p])))
    (hdet : ‖(h : Matrix (Fin m) (Fin m) ℚ_[p]).det‖ = ‖(p : ℚ_[p])‖ ^ k) :
    ∃! x : Idx p m k, (rep x)⁻¹ * h ∈ congr (p := p) m 0 := by
  obtain ⟨ε, M, κ, hκ, hM, hhM⟩ := exists_herm m h hh hi
  obtain ⟨a, ha⟩ := herm_eq hM
  have hcard : ε.card = k := by
    have e : ‖(h : Matrix (Fin m) (Fin m) ℚ_[p]).det‖ = ‖(M * (κ : Matrix (Fin m) (Fin m) ℚ_[p])).det‖ := by
      rw [hhM]
    rw [det_mul, norm_mul, norm_det_K hκ, mul_one, ha, norm_det_herm, hdet] at e
    have hp0 : (0 : ℝ) < ‖(p : ℚ_[p])‖ := by
      rw [Padic.norm_p]
      exact inv_pos.mpr (by linarith [one_lt_p (p := p)])
    have hp1 : ‖(p : ℚ_[p])‖ ≠ 1 := by
      rw [Padic.norm_p]
      exact (inv_lt_one_of_one_lt₀ (one_lt_p (p := p))).ne
    exact (pow_right_injective₀ hp0 hp1 e).symm
  let x : Idx p m k := ⟨⟨ε, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩, a⟩
  have hx : h = rep x * κ := by
    apply Units.ext
    rw [Units.val_mul, hhM, ha]
    rfl
  refine ⟨x, ?_, fun y hy => ?_⟩
  · show (rep x)⁻¹ * h ∈ congr (p := p) m 0
    rw [hx, inv_mul_cancel_left]
    exact hκ
  · apply rep_eq_of_K
    have := mul_mem hy (inv_mem (show (rep x)⁻¹ * h ∈ congr (p := p) m 0 by
      rw [hx, inv_mul_cancel_left]; exact hκ))
    rwa [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this

def tS (m k : ℕ) : Finset (Fin m) := univ.filter fun i : Fin m => (i : ℕ) < k

theorem card_tS {k : ℕ} (hk : k ≤ m) : (tS m k).card = k := by
  rw [tS, Fin.card_filter_val_lt, min_eq_right hk]

theorem pGL_mul_pN_mul (τ : Equiv.Perm (Fin m)) (μ : Fin m → ℕ) :
    pGL τ * pN (p := p) μ * (pGL τ)⁻¹ = pN (fun i => μ (τ⁻¹ i)) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, pGL_inv, mul_pGL_apply, Units.val_mul, coe_pGL, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id]
  simp only [pN, coe_pD, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem uGL_mem_K (ε : Finset (Fin m)) (a : Pos ε → Fin p) : uGL ε a ∈ congr (p := p) m 0 :=
  mem_K_of_det (fun i j => norm_uM_le ε a i j) (by rw [coe_uGL, det_uM, norm_one])

theorem rep_KtK {k : ℕ} (x : Idx p m k) : ∃ κ₁ ∈ congr (p := p) m 0, ∃ κ₂ ∈ congr (p := p) m 0,
    rep x = κ₁ * pN (ind (tS m k)) * κ₂ := by
  obtain ⟨⟨ε, hε⟩, a⟩ := x
  rw [mem_powersetCard] at hε
  have hk : k ≤ m := hε.2 ▸ (card_le_univ ε).trans (by simp)
  have hc : Fintype.card {i // i ∈ tS m k} = Fintype.card {i // i ∈ ε} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_tS hk, hε.2]
  set τ := (Fintype.equivOfCardEq hc).extendSubtype with hτdef
  have hτ : ∀ i, ind ε i = ind (tS m k) (τ⁻¹ i) := by
    intro i
    obtain ⟨j, rfl⟩ := τ.surjective i
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    by_cases hj : j ∈ tS m k
    · have := (Fintype.equivOfCardEq hc).extendSubtype_mem j hj
      rw [← hτdef] at this
      simp [ind, hj, this]
    · have := (Fintype.equivOfCardEq hc).extendSubtype_not_mem j hj
      rw [← hτdef] at this
      simp [ind, hj, this]
  refine ⟨uGL ε a * pGL τ, mul_mem (uGL_mem_K ε a) (pGL_mem_K τ), (pGL τ)⁻¹,
    inv_mem (pGL_mem_K τ), ?_⟩
  rw [mul_assoc (uGL ε a), mul_assoc (uGL ε a), pGL_mul_pN_mul]
  show uGL ε a * pN (ind ε) = _
  congr 2
  funext i
  exact hτ i

theorem norm_p_le_one' : ‖(p : ℚ_[p])‖ ≤ 1 := by
  rw [Padic.norm_p]
  exact inv_le_one_of_one_le₀ (one_lt_p (p := p)).le

theorem integral_pN_ind (ε : Finset (Fin m)) :
    Integral ((pN (p := p) (ind ε) : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) := by
  intro i j
  rw [coe_pN_ind, diagonal_apply]
  split_ifs
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) norm_p_le_one'
  · simp

theorem integral_p_pN_inv (ε : Finset (Fin m)) :
    Integral ((p : ℚ_[p]) • (((pN (p := p) (ind ε))⁻¹ : GL (Fin m) ℚ_[p]) :
      Matrix (Fin m) (Fin m) ℚ_[p])) := by
  intro i j
  rw [pN, coe_pD_inv, Matrix.smul_apply, diagonal_apply]
  split_ifs
  · simp only [ind, smul_eq_mul]
    split_ifs
    · rw [Nat.cast_one, _root_.zpow_neg_one, mul_inv_cancel₀ p_ne_zero', norm_one]
    · rw [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      exact norm_p_le_one'
  · simp

theorem cosetReps_KtK {k : ℕ} (hk : k ≤ m) {h κ₁ κ₂ : GL (Fin m) ℚ_[p]}
    (h1 : κ₁ ∈ congr (p := p) m 0) (h2 : κ₂ ∈ congr (p := p) m 0)
    (hh : h = κ₁ * pN (ind (tS m k)) * κ₂) :
    ∃! x : Idx p m k, (rep x)⁻¹ * h ∈ congr (p := p) m 0 := by
  subst hh
  refine cosetReps_local _ ?_ ?_ ?_
  · rw [Units.val_mul, Units.val_mul]
    exact (h1.1.integral.mul (integral_pN_ind _)).mul h2.1.integral
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← mul_smul_comm,
      ← smul_mul_assoc]
    exact h2.2.integral.mul ((integral_p_pN_inv _).mul h1.2.integral)
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_K h1,
      norm_det_K h2, norm_det_pN, card_tS hk, one_mul, mul_one]

end Selberg.Automorphic.RS
