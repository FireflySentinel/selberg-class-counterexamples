module

public import SelbergOrthogonality.Automorphic.RS.Schur
public import SelbergOrthogonality.Automorphic.Local.Basic

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Local

namespace Selberg.Automorphic.RS

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem p_ne_zero' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

def pD (μ : Fin n → ℤ) : GL (Fin n) ℚ_[p] where
  val := diagonal fun i => (p : ℚ_[p]) ^ μ i
  inv := diagonal fun i => (p : ℚ_[p]) ^ (-μ i)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← zpow_add₀ p_ne_zero', add_neg_cancel, zpow_zero]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← zpow_add₀ p_ne_zero', neg_add_cancel, zpow_zero]

theorem coe_pD (μ : Fin n → ℤ) : ((pD (p := p) μ : GL (Fin n) ℚ_[p]) :
    Matrix (Fin n) (Fin n) ℚ_[p]) = diagonal fun i => (p : ℚ_[p]) ^ μ i := rfl

theorem coe_pD_inv (μ : Fin n → ℤ) : (((pD (p := p) μ)⁻¹ : GL (Fin n) ℚ_[p]) :
    Matrix (Fin n) (Fin n) ℚ_[p]) = diagonal fun i => (p : ℚ_[p]) ^ (-μ i) := rfl

theorem pD_add (μ ν : Fin n → ℤ) : pD (p := p) (μ + ν) = pD μ * pD ν := by
  apply Units.ext
  rw [Units.val_mul, coe_pD, coe_pD, coe_pD, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.add_apply, zpow_add₀ p_ne_zero']

theorem pD_zero : pD (p := p) (0 : Fin n → ℤ) = 1 := by
  apply Units.ext
  rw [coe_pD, Units.val_one, ← diagonal_one]
  simp

def pN (μ : Fin n → ℕ) : GL (Fin n) ℚ_[p] := pD fun i => (μ i : ℤ)

theorem pN_add (μ ν : Fin n → ℕ) : pN (p := p) (μ + ν) = pN μ * pN ν := by
  rw [pN, pN, pN, ← pD_add]
  congr 1

theorem pN_zero : pN (p := p) (0 : Fin n → ℕ) = 1 := by
  rw [pN, ← pD_zero]
  congr 1

abbrev Pos (ε : Finset (Fin n)) := {q : Fin n × Fin n // q.1 < q.2 ∧ q.1 ∈ ε ∧ q.2 ∉ ε}

def uM (ε : Finset (Fin n)) (a : Pos ε → Fin p) : Matrix (Fin n) (Fin n) ℚ_[p] :=
  Matrix.of fun i j => if i = j then 1 else
    if h : i < j ∧ i ∈ ε ∧ j ∉ ε then (((a ⟨(i, j), h⟩ : Fin p) : ℕ) : ℚ_[p]) else 0

theorem uM_upper (ε : Finset (Fin n)) (a : Pos ε → Fin p) : (uM ε a).IsUpperTriangular := by
  intro i j hij
  have h1 : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  have h2 : ¬ i < j := fun h => lt_asymm h hij
  simp [uM, h1, h2]

theorem det_uM (ε : Finset (Fin n)) (a : Pos ε → Fin p) : (uM ε a).det = 1 := by
  rw [det_of_isUpperTriangular (uM_upper ε a)]
  simp [uM]

theorem norm_uM_le (ε : Finset (Fin n)) (a : Pos ε → Fin p) (i j : Fin n) :
    ‖uM ε a i j‖ ≤ 1 := by
  simp only [uM, of_apply]
  split_ifs
  · simp
  · exact_mod_cast Padic.norm_int_le_one (((a _ : Fin p) : ℕ) : ℤ)
  · simp

def uGL (ε : Finset (Fin n)) (a : Pos ε → Fin p) : GL (Fin n) ℚ_[p] :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (uM ε a) (by rw [det_uM]; exact one_ne_zero)

theorem coe_uGL (ε : Finset (Fin n)) (a : Pos ε → Fin p) :
    ((uGL ε a : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) = uM ε a := rfl

abbrev Idx (p n k : ℕ) := Σ ε : (powersetCard k (univ : Finset (Fin n))), (Pos ε.1 → Fin p)

def rep {k : ℕ} (x : Idx p n k) : GL (Fin n) ℚ_[p] := uGL x.1.1 x.2 * pN (ind x.1.1)

variable {ψ : AddChar ℚ_[p] ℂ}

theorem norm_le_one_of_conj {l : Fin n → ℕ} (hl : Antitone l) (ε : Finset (Fin n))
    (a : Pos ε → Fin p) (i j : Fin n) (hij : i ≤ j) :
    ‖(p : ℚ_[p]) ^ (l i : ℤ) * uM ε a i j * (p : ℚ_[p]) ^ (-(l j : ℤ))‖ ≤ 1 := by
  have hp1 := one_lt_p (p := p)
  rw [norm_mul, norm_mul, Padic.norm_p_zpow, Padic.norm_p_zpow, neg_neg]
  have hle := hl hij
  calc (p : ℝ) ^ (-(l i : ℤ)) * ‖uM ε a i j‖ * (p : ℝ) ^ (l j : ℤ)
      ≤ (p : ℝ) ^ (-(l i : ℤ)) * 1 * (p : ℝ) ^ (l j : ℤ) := by
        gcongr
        exact norm_uM_le ε a i j
    _ = (p : ℝ) ^ ((l j : ℤ) - l i) := by
        rw [mul_one, ← zpow_add₀ (by positivity)]
        ring_nf
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

theorem W_conj (hψ : StdChar ψ) {W : GL (Fin n) ℚ_[p] → ℂ}
    (heq : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      W (u * h) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) * W h)
    {l : Fin n → ℕ} (hl : Antitone l) (ε : Finset (Fin n)) (a : Pos ε → Fin p)
    (g : GL (Fin n) ℚ_[p]) : W (pN l * (uGL ε a * g)) = W (pN l * g) := by
  set u' := pN (p := p) l * uGL ε a * (pN l)⁻¹ with hu'
  have hu : pN l * (uGL ε a * g) = u' * (pN l * g) := by
    rw [hu']
    group
  have hent : ∀ i j, (u' : Matrix (Fin n) (Fin n) ℚ_[p]) i j =
      (p : ℚ_[p]) ^ (l i : ℤ) * uM ε a i j * (p : ℚ_[p]) ^ (-(l j : ℤ)) := by
    intro i j
    rw [hu', Units.val_mul, Units.val_mul, pN, coe_pD, coe_pD_inv, coe_uGL, mul_diagonal,
      diagonal_mul]
  have hU : Unip (u' : Matrix (Fin n) (Fin n) ℚ_[p]) := by
    refine ⟨fun i => ?_, fun i j hji => ?_⟩
    · rw [hent]
      simp only [uM, of_apply, ↓reduceIte, mul_one]
      rw [← zpow_add₀ p_ne_zero', add_neg_cancel, zpow_zero]
    · rw [hent, uM_upper ε a hji, mul_zero, zero_mul]
  have hpsi : psiN ψ (u' : Matrix (Fin n) (Fin n) ℚ_[p]) = 1 := by
    rw [psiN, hψ]
    refine norm_sum_le' _ _ zero_le_one fun i _ => norm_sum_le' _ _ zero_le_one fun j _ => ?_
    split_ifs with h
    · rw [hent]
      exact norm_le_one_of_conj hl ε a i j (Fin.le_def.mpr (by omega))
    · simp
  rw [hu, heq u' _ hU, hpsi, one_mul]

theorem heckeSum_pN (hψ : StdChar ψ) {W : GL (Fin n) ℚ_[p] → ℂ}
    (heq : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      W (u * h) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) * W h)
    {l : Fin n → ℕ} (hl : Antitone l) (k : ℕ) :
    ∑ x : Idx p n k, W (pN l * rep x) =
      ∑ ε ∈ powersetCard k (univ : Finset (Fin n)),
        ((p : ℂ) ^ Fintype.card (Pos ε)) * W (pN (l + ind ε)) := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (powersetCard k (univ : Finset (Fin n)))]
  refine sum_congr rfl fun ε _ => ?_
  simp only [rep]
  rw [sum_congr rfl fun a _ => W_conj hψ heq hl ε.1 a (pN (ind ε.1)), sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, pN_add]
  push_cast
  rfl

def tGL (i j : Fin n) (hij : i ≠ j) (c : ℚ_[p]) : GL (Fin n) ℚ_[p] where
  val := transvection i j c
  inv := transvection i j (-c)
  val_inv := by rw [transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same i j hij, neg_add_cancel, transvection_zero]

theorem near_transvection (i j : Fin n) {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) :
    Near 0 (transvection i j c) := by
  intro a b
  simp only [transvection, Matrix.add_apply, single, of_apply, add_sub_cancel_left]
  split_ifs <;> simp [hc]

theorem unip_transvection {i j : Fin n} (hij : i < j) (c : ℚ_[p]) :
    Unip (transvection i j c) := by
  refine ⟨fun a => ?_, fun a b hba => ?_⟩
  · have : ¬ (i = a ∧ j = a) := fun h => (ne_of_lt hij) (h.1.trans h.2.symm)
    simp [transvection, single, this]
  · have h1 : a ≠ b := fun h => by subst h; exact lt_irrefl _ hba
    have h2 : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hij hba
    simp [transvection, single, h1, h2]

theorem superSum_transvection {i j : Fin n} (hij : (j : ℕ) = i + 1) (c : ℚ_[p]) :
    superSum (transvection i j c) = c := by
  have key : ∀ a b : Fin n, (if (b : ℕ) = a + 1 then transvection i j c a b else 0) =
      if i = a ∧ j = b then c else 0 := by
    intro a b
    by_cases hab : (b : ℕ) = a + 1
    · have hne : a ≠ b := fun h => by rw [h] at hab; omega
      rw [ite_eq_left hab]
      simp only [transvection, Matrix.add_apply, one_apply_ne hne, zero_add, single, of_apply]
    · rw [ite_eq_right hab, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hab hij
  simp only [superSum, key]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  simp

theorem pN_mul_tGL (μ : Fin n → ℕ) {i j : Fin n} (hne : i ≠ j) :
    pN (p := p) μ * tGL i j hne 1 =
      tGL i j hne ((p : ℚ_[p]) ^ ((μ i : ℤ) - μ j)) * pN μ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext a b
  change (diagonal (fun i => (p : ℚ_[p]) ^ (μ i : ℤ)) * transvection i j 1 :
      Matrix (Fin n) (Fin n) ℚ_[p]) a b =
    (transvection i j ((p : ℚ_[p]) ^ ((μ i : ℤ) - μ j)) *
      diagonal (fun i => (p : ℚ_[p]) ^ (μ i : ℤ)) : Matrix (Fin n) (Fin n) ℚ_[p]) a b
  rw [diagonal_mul, mul_diagonal]
  simp only [transvection, Matrix.add_apply, one_apply, single, of_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬ (i = a ∧ j = a) := fun h => hne (h.1.trans h.2.symm)
    simp [this]
  · by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h
      simp only [hab, ite_false, and_self, ite_true, zero_add, mul_one]
      rw [← zpow_add₀ p_ne_zero', sub_add_cancel]
    · simp [hab, h]

variable (ψ) in
theorem W_pN_eq_zero (hψ : StdChar ψ) {W : GL (Fin n) ℚ_[p] → ℂ}
    (heq : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      W (u * h) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) * W h)
    (hK : ∀ h, ∀ κ ∈ congr (p := p) n 0, W (h * κ) = W h)
    {μ : Fin n → ℕ} (hμ : ¬ Antitone μ) : W (pN μ) = 0 := by
  obtain ⟨i, j, hij, hlt⟩ := exists_adj_lt hμ
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hlt' : i < j := Fin.lt_def.mpr (by omega)
  have hmem : tGL i j hne 1 ∈ congr (p := p) n 0 :=
    ⟨near_transvection i j (by simp), near_transvection i j (by simp)⟩
  have hU := unip_transvection hlt' ((p : ℚ_[p]) ^ ((μ i : ℤ) - μ j))
  have hc : ψ ((p : ℚ_[p]) ^ ((μ i : ℤ) - μ j)) ≠ 1 := by
    rw [Ne, hψ, Padic.norm_p_zpow, not_le]
    exact one_lt_zpow₀ one_lt_p (by omega)
  have h1 := hK (pN μ) _ hmem
  rw [pN_mul_tGL μ hne, heq _ _ hU] at h1
  change psiN ψ (transvection i j ((p : ℚ_[p]) ^ ((μ i : ℤ) - μ j))) * W (pN μ) = W (pN μ) at h1
  rw [psiN, superSum_transvection hij] at h1
  have : (ψ ((p : ℚ_[p]) ^ ((μ i : ℤ) - μ j)) - 1) * W (pN μ) = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)

theorem two_card_pos (ε : Finset (Fin n)) :
    2 * (Fintype.card (Pos ε) : ℤ) = ε.card * (n - ε.card) + ∑ i ∈ ε, ((n : ℤ) - 1 - 2 * i) := by
  classical
  have hA : (Fintype.card (Pos ε) : ℤ) = ∑ i ∈ ε, ∑ j ∈ εᶜ, if i < j then (1 : ℤ) else 0 := by
    rw [Fintype.card_subtype, card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product, ← Fintype.sum_ite_mem ε]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ ε
    · rw [ite_eq_left hi, ← Fintype.sum_ite_mem εᶜ]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ ε <;> simp [hi, hj]
    · simp [hi]
  have hB : ∑ i ∈ ε, ∑ j ∈ εᶜ, ((if i < j then (1 : ℤ) else 0) + (if j < i then 1 else 0)) =
      ε.card * (n - ε.card) := by
    have h1 : ∀ i ∈ ε, ∀ j ∈ εᶜ,
        ((if i < j then (1 : ℤ) else 0) + (if j < i then 1 else 0)) = 1 := by
      intro i hi j hj
      have hne : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h, not_lt.mpr h.le]
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => h1 i hi j hj]
    simp only [sum_const, card_compl, Fintype.card_fin, mul_one, nsmul_eq_mul]
    push_cast [Nat.cast_sub (show ε.card ≤ n by simpa using card_le_univ ε)]
    ring
  have hC0 : ∑ i ∈ ε, ∑ j ∈ ε, ((if i < j then (1 : ℤ) else 0) - (if j < i then 1 else 0)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have : ∑ i ∈ ε, ∑ j ∈ ε, (if j < i then (1 : ℤ) else 0) =
        ∑ i ∈ ε, ∑ j ∈ ε, (if i < j then (1 : ℤ) else 0) := Finset.sum_comm
    rw [this, sub_self]
  have hU : ∀ i : Fin n, ∑ j, ((if i < j then (1 : ℤ) else 0) - (if j < i then 1 else 0)) =
      (n : ℤ) - 1 - 2 * i := by
    intro i
    rw [sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have h1 : (univ.filter fun j : Fin n => i < j) = Ioi i := by ext; simp
    have h2 : (univ.filter fun j : Fin n => j < i) = Iio i := by ext; simp
    rw [h1, h2, Fin.card_Ioi, Fin.card_Iio]
    have := i.isLt
    omega
  have hC : ∑ i ∈ ε, ∑ j ∈ εᶜ, ((if i < j then (1 : ℤ) else 0) - (if j < i then 1 else 0)) =
      ∑ i ∈ ε, ((n : ℤ) - 1 - 2 * i) := by
    have h1 : ∀ i, ∑ j ∈ εᶜ, ((if i < j then (1 : ℤ) else 0) - (if j < i then 1 else 0)) =
        ∑ j, ((if i < j then (1 : ℤ) else 0) - (if j < i then 1 else 0)) -
          ∑ j ∈ ε, ((if i < j then (1 : ℤ) else 0) - (if j < i then 1 else 0)) := by
      intro i
      rw [← Finset.sum_compl_add_sum ε, add_sub_cancel_right]
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, hC0, sub_zero]
    exact sum_congr rfl fun i _ => hU i
  rw [hA, mul_sum, ← hB, ← hC, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

def cw (μ : Fin n → ℕ) : ℤ := ∑ i, (μ i : ℤ) * ((n : ℤ) - 1 - 2 * i)

theorem cw_add (μ ν : Fin n → ℕ) : cw (μ + ν) = cw μ + cw ν := by
  simp only [cw, Pi.add_apply, Nat.cast_add, add_mul, sum_add_distrib]

theorem cw_zero : cw (0 : Fin n → ℕ) = 0 := by simp [cw]

theorem cw_ind (ε : Finset (Fin n)) : cw (ind ε) = ∑ i ∈ ε, ((n : ℤ) - 1 - 2 * i) := by
  classical
  rw [cw, ← Fintype.sum_ite_mem ε]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ε <;> simp [ind, hi]

variable (ψ) in
theorem shintani (hψ : StdChar ψ) {W : GL (Fin n) ℚ_[p] → ℂ}
    (heq : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      W (u * h) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) * W h)
    (hK : ∀ h, ∀ κ ∈ congr (p := p) n 0, W (h * κ) = W h)
    {q : ℂ} (hq : q ^ 2 = p) (β : Fin n → ℂ)
    (hH : ∀ k, 1 ≤ k → k ≤ n → ∀ h, ∑ x : Idx p n k, W (h * rep x) =
      q ^ (k * (n - k)) * (univ.val.map β).esymm k * W h)
    {l : Fin n → ℕ} (hl : Antitone l) :
    W (pN l) = q ^ (-cw l) * MvPolynomial.aeval β (schur l) * W 1 := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : (p : ℂ) = 0 := by rw [← hq]; ring
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)
  set f : (Fin n → ℕ) → ℂ := fun μ => q ^ (cw μ) * W (pN μ) with hfdef
  have hf : IsPieri (fun k => (univ.val.map β).esymm k) f := by
    refine ⟨fun l' hl' t ht => ?_, fun l' hl' k hk1 hkn => ?_⟩
    · simp [f, W_pN_eq_zero ψ hψ heq hK ht]
    · have h := hH k hk1 hkn (pN l')
      rw [heckeSum_pN hψ heq hl' k] at h
      have key : ∀ ε ∈ powersetCard k (univ : Finset (Fin n)),
          (p : ℂ) ^ Fintype.card (Pos ε) * W (pN (l' + ind ε)) =
            q ^ (k * (n - k)) * (q ^ (cw (ind ε)) * W (pN (l' + ind ε))) := by
        intro ε hε
        have hc := (mem_powersetCard.mp hε).2
        have h2 := two_card_pos ε
        rw [hc] at h2
        rw [← mul_assoc]
        congr 1
        rw [← hq, ← pow_mul, ← zpow_natCast, ← zpow_natCast q (k * (n - k)), ← zpow_add₀ hq0]
        congr 1
        rw [cw_ind]
        push_cast [Nat.cast_sub hkn]
        linarith
      rw [sum_congr rfl key, ← mul_sum, mul_assoc] at h
      have h' := mul_left_cancel₀ (pow_ne_zero _ hq0) h
      simp only [f, cw_add, zpow_add₀ hq0]
      calc ∑ t ∈ powersetCard k (univ : Finset (Fin n)),
            q ^ cw l' * q ^ cw (ind t) * W (pN (l' + ind t))
          = q ^ cw l' * ∑ t ∈ powersetCard k (univ : Finset (Fin n)),
              q ^ cw (ind t) * W (pN (l' + ind t)) := by
            rw [mul_sum]
            exact sum_congr rfl fun t _ => mul_assoc _ _ _
        _ = _ := by rw [h']; ring
  have hf0 := eq_schur β hf hl
  simp only [f, pN_zero, cw_zero, zpow_zero, one_mul] at hf0
  calc W (pN l) = q ^ (-cw l) * (q ^ cw l * W (pN l)) := by
        rw [← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
    _ = _ := by rw [hf0]; ring

end Selberg.Automorphic.RS
