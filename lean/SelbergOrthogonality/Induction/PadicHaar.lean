module

public import SelbergDefinitions.Induction.PadicHaar
public import SelbergOrthogonality.Induction.Averages
public import SelbergOrthogonality.Induction.Whittaker
public import SelbergOrthogonality.Automorphic.Cusp.Cartan

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

instance separableSpacePadic : TopologicalSpace.SeparableSpace ℚ_[p] :=
  ⟨Set.range ((↑) : ℚ → ℚ_[p]), Set.countable_range _, Padic.denseRange_ratCast p⟩

instance secondCountablePadic : SecondCountableTopology ℚ_[p] :=
  UniformSpace.secondCountable_of_separable ℚ_[p]

instance secondCountableMat : SecondCountableTopology (Mat p n) :=
  show SecondCountableTopology (Fin n → Fin n → ℚ_[p]) from inferInstance

instance secondCountableMatOp : SecondCountableTopology (Mat p n)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology

instance secondCountableGL : SecondCountableTopology (GL (Fin n) ℚ_[p]) :=
  (Units.isInducing_embedProduct (M := Mat p n)).secondCountableTopology

instance secondCountableSubgroup {H : Type*} [Group H] [TopologicalSpace H]
    [SecondCountableTopology H] (U : Subgroup H) : SecondCountableTopology U :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

def modChar (p n : ℕ) [Fact p.Prime] (b : G p n) : ℝ :=
  ∏ i : Fin n, (p : ℝ) ^ (-(((n : ℤ) - 1 - 2 * i.val) * (b.val i i).valuation))

theorem modChar_pos (b : G p n) : 0 < modChar p n b := by
  unfold modChar
  refine prod_pos fun i _ => zpow_pos ?_ _
  exact_mod_cast (Fact.out : p.Prime).pos

theorem modChar_mul {a b : G p n} (ha : a ∈ B p n) (hb : b ∈ B p n) :
    modChar p n (a * b) = modChar p n a * modChar p n b := by
  unfold modChar
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [diag_basic ha hb, Padic.valuation_mul (diag_nz ha i) (diag_nz hb i),
    mul_add, neg_add, zpow_add₀ hp]

theorem modChar_unit {b : G p n} (hb : b ∈ B p n) (hk : b ∈ K p n) : modChar p n b = 1 := by
  unfold modChar
  refine prod_eq_one fun i _ => ?_
  have e := diag_unit_norm hb hk i
  rw [Padic.norm_eq_zpow_neg_valuation (diag_nz hb i)] at e
  have h := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective (e.trans (zpow_zero _).symm)
  rw [neg_eq_zero.mp h, mul_zero, neg_zero, zpow_zero]

theorem modChar_T (i : Fin n) :
    modChar p n (T p i) = (p : ℝ) ^ ((2 * (i.val : ℤ)) - ((n : ℤ) - 1)) := by
  unfold modChar
  rw [Fintype.prod_eq_single i]
  · rw [T_matrix, diagonal_apply_eq, ite_eq_left rfl, Padic.valuation_p, mul_one]
    congr 1
    ring
  · intro j hj
    rw [T_matrix, diagonal_apply_eq, ite_eq_right hj, Padic.valuation_one, mul_zero, neg_zero,
      zpow_zero]

theorem norm_sq_value {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) (b : G p n) :
    ‖value (fun i => α i * (Real.sqrt p : ℂ) ^ (-((n : ℤ) - 1 - 2 * i.val))) b‖ ^ 2 =
      modChar p n b := by
  unfold value modChar
  rw [norm_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_zpow, norm_mul, hα i, one_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← _root_.zpow_mul, ← zpow_natCast,
    ← _root_.zpow_mul,
    show (-((n : ℤ) - 1 - 2 * (i.val : ℤ)) * (b.val i i).valuation * (2 : ℕ)) =
      2 * (-(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * (b.val i i).valuation)) by push_cast; ring,
    _root_.zpow_mul, zpow_two, Real.mul_self_sqrt (Nat.cast_nonneg p)]

theorem avg_iso {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space J] [SecondCountableTopology J]
    (e : H ≃* J) (hc : Continuous e) (hi : Continuous e.symm) (F : J → ℂ) :
    avg (fun h => F (e h)) = avg F := by
  borelize H J
  let he : H ≃ₜ J := { toEquiv := e.toEquiv, continuous_toFun := hc, continuous_invFun := hi }
  let μ : Measure J := (prob H).map e
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_inv : IsMulLeftInvariant μ := by
    refine ⟨fun j => ?_⟩
    rw [Measure.map_map (measurable_const_mul j) hc.measurable]
    have h1 : (fun x => j * x) ∘ (e : H → J) = (e : H → J) ∘ (fun h => e.symm j * h) := by
      funext h; simp [map_mul]
    rw [h1, ← Measure.map_map hc.measurable (measurable_const_mul (e.symm j)),
      map_mul_left_eq_self]
  have hμ_fin : IsFiniteMeasureOnCompacts μ := ⟨fun K _ => measure_lt_top μ K⟩
  have hμ_open : IsOpenPosMeasure μ := by
    refine ⟨fun U hU hne => ?_⟩
    rw [Measure.map_apply hc.measurable hU.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact (IsOpen.measure_pos (prob H) (hU.preimage hc) ⟨e.symm y, by simpa using hy⟩).ne'
  have hμ_haar : IsHaarMeasure μ := {}
  have heq : μ = prob J := by
    have h1 := isMulInvariant_eq_smul_of_compactSpace μ (prob J)
    have hu := congrArg (fun ν : Measure J => ν Set.univ) h1
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    have hsf : haarScalarFactor μ (prob J) = 1 := by exact_mod_cast hu.symm
    rw [h1, hsf, one_smul]
  change (∫ h, F (e h) ∂prob H) = ∫ j, F j ∂prob J
  rw [← heq]
  exact (he.toMeasurableEquiv.measurableEmbedding.integral_map F).symm

def T0 (hn : 0 < n) : G p n := T p ⟨0, hn⟩

def J1 (hn : 0 < n) : Subgroup (K p n) where
  carrier := {k | (T0 (p := p) hn)⁻¹ * k.val * T0 hn ∈ K p n}
  one_mem' := by simp [(K p n).one_mem]
  mul_mem' := by
    intro a b ha hb
    change (T0 hn)⁻¹ * (a.val * b.val) * T0 hn ∈ K p n
    rw [show (T0 hn)⁻¹ * (a.val * b.val) * T0 hn =
      ((T0 hn)⁻¹ * a.val * T0 hn) * ((T0 hn)⁻¹ * b.val * T0 hn) by group]
    exact (K p n).mul_mem ha hb
  inv_mem' := by
    intro a ha
    change (T0 hn)⁻¹ * a.val⁻¹ * T0 hn ∈ K p n
    rw [show (T0 hn)⁻¹ * a.val⁻¹ * T0 hn = ((T0 hn)⁻¹ * a.val * T0 hn)⁻¹ by group]
    exact (K p n).inv_mem ha

def J2 (hn : 0 < n) : Subgroup (K p n) where
  carrier := {k | T0 (p := p) hn * k.val * (T0 hn)⁻¹ ∈ K p n}
  one_mem' := by simp [(K p n).one_mem]
  mul_mem' := by
    intro a b ha hb
    change T0 hn * (a.val * b.val) * (T0 hn)⁻¹ ∈ K p n
    rw [show T0 hn * (a.val * b.val) * (T0 hn)⁻¹ =
      (T0 hn * a.val * (T0 hn)⁻¹) * (T0 hn * b.val * (T0 hn)⁻¹) by group]
    exact (K p n).mul_mem ha hb
  inv_mem' := by
    intro a ha
    change T0 hn * a.val⁻¹ * (T0 hn)⁻¹ ∈ K p n
    rw [show T0 hn * a.val⁻¹ * (T0 hn)⁻¹ = (T0 hn * a.val * (T0 hn)⁻¹)⁻¹ by group]
    exact (K p n).inv_mem ha

theorem isClosed_K : IsClosed (K p n : Set (G p n)) := compact_K.isClosed

instance compactJ1 (hn : 0 < n) : CompactSpace (J1 (p := p) hn) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hc : Continuous fun k : K p n => (T0 (p := p) hn)⁻¹ * k.val * T0 hn := by fun_prop
  exact (isClosed_K.preimage hc).isCompact

instance compactJ2 (hn : 0 < n) : CompactSpace (J2 (p := p) hn) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hc : Continuous fun k : K p n => T0 (p := p) hn * k.val * (T0 hn)⁻¹ := by fun_prop
  exact (isClosed_K.preimage hc).isCompact

def conjT (hn : 0 < n) : J1 (p := p) hn ≃* J2 (p := p) hn where
  toFun v := ⟨⟨(T0 hn)⁻¹ * v.val.val * T0 hn, v.property⟩, by
    change T0 hn * ((T0 hn)⁻¹ * v.val.val * T0 hn) * (T0 hn)⁻¹ ∈ K p n
    simp [mul_assoc]⟩
  invFun u := ⟨⟨T0 hn * u.val.val * (T0 hn)⁻¹, u.property⟩, by
    change (T0 hn)⁻¹ * (T0 hn * u.val.val * (T0 hn)⁻¹) * T0 hn ∈ K p n
    simp [mul_assoc]⟩
  left_inv v := by
    apply Subtype.ext; apply Subtype.ext
    change T0 hn * ((T0 hn)⁻¹ * v.val.val * T0 hn) * (T0 hn)⁻¹ = v.val.val
    group
  right_inv u := by
    apply Subtype.ext; apply Subtype.ext
    change (T0 hn)⁻¹ * (T0 hn * u.val.val * (T0 hn)⁻¹) * T0 hn = u.val.val
    group
  map_mul' a b := by
    apply Subtype.ext; apply Subtype.ext
    change (T0 hn)⁻¹ * (a.val.val * b.val.val) * T0 hn =
      ((T0 hn)⁻¹ * a.val.val * T0 hn) * ((T0 hn)⁻¹ * b.val.val * T0 hn)
    group

theorem T0_inv_matrix (hn : 0 < n) :
    ((T0 (p := p) hn)⁻¹).val = diagonal (fun j : Fin n => if j = ⟨0, hn⟩ then (p : ℚ_[p])⁻¹ else 1) := by
  rw [Matrix.coe_units_inv]
  apply Matrix.inv_eq_right_inv
  rw [T0, T_matrix, diagonal_mul_diagonal]
  convert diagonal_one
  split_ifs <;> simp

theorem conj_entry_J1 (hn : 0 < n) (g : G p n) (a b : Fin n) :
    ((T0 (p := p) hn)⁻¹ * g * T0 hn).val a b =
      (if a = ⟨0, hn⟩ then (p : ℚ_[p])⁻¹ else 1) * g.val a b *
        (if b = ⟨0, hn⟩ then (p : ℚ_[p]) else 1) := by
  rw [Units.val_mul, Units.val_mul, T0_inv_matrix, T0, T_matrix, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

theorem conj_entry_J2 (hn : 0 < n) (g : G p n) (a b : Fin n) :
    (T0 (p := p) hn * g * (T0 hn)⁻¹).val a b =
      (if a = ⟨0, hn⟩ then (p : ℚ_[p]) else 1) * g.val a b *
        (if b = ⟨0, hn⟩ then (p : ℚ_[p])⁻¹ else 1) := by
  rw [Units.val_mul, Units.val_mul, T0_inv_matrix, T0, T_matrix, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

theorem row_small_inv {k : G p n} (hk : k ∈ K p n) (r : Fin n)
    (h : ∀ j, j ≠ r → ‖k.val r j‖ ≤ q p) :
    ‖k.val r r‖ = 1 ∧ ∀ j, j ≠ r → ‖(k⁻¹).val r j‖ ≤ q p := by
  have hu : ‖k.val r r‖ = 1 := by
    refine le_antisymm ((mem_K_iff.mp hk).1 r r) ?_
    by_contra! hlt
    have he : ‖(k.val * (k⁻¹).val) r r‖ ≤ q p := by
      rw [Matrix.mul_apply]
      refine norm_sum_le' _ _ (q_pos p).le fun j _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ((mem_K_iff.mp hk).2 j r)).trans ?_
      rcases eq_or_ne j r with rfl | hj
      · exact small.mpr hlt
      exact h j hj
    rw [Units.mul_inv, Matrix.one_apply_eq, norm_one] at he
    exact (q_lt p).not_ge he
  refine ⟨hu, fun j hj => ?_⟩
  have he : (k.val * (k⁻¹).val) r j = 0 := by rw [Units.mul_inv, Matrix.one_apply_ne hj.symm]
  rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ r), add_eq_zero_iff_eq_neg'] at he
  have ht := congrArg norm he
  rw [norm_neg, norm_mul, hu, one_mul] at ht
  rw [← ht]
  refine norm_sum_le' _ _ (q_pos p).le fun l hl => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_K_iff.mp hk).2 l j)).trans
    (h l (mem_erase.mp hl).1)

theorem col_small_inv {k : G p n} (hk : k ∈ K p n) (c : Fin n)
    (h : ∀ i, i ≠ c → ‖k.val i c‖ ≤ q p) :
    ‖k.val c c‖ = 1 ∧ ∀ i, i ≠ c → ‖(k⁻¹).val i c‖ ≤ q p := by
  have htr : trGL k ∈ K p n := (gelfand_trGL n).mem k hk
  have hh := row_small_inv htr c h
  exact ⟨hh.1, fun i hi => by simpa [trGL] using hh.2 i hi⟩

theorem mem_J1_iff (hn : 0 < n) (k : K p n) :
    k ∈ J1 (p := p) hn ↔ ∀ j : Fin n, j ≠ ⟨0, hn⟩ → ‖k.val.val ⟨0, hn⟩ j‖ ≤ q p := by
  have hqp : ‖(p : ℚ_[p])‖ = q p := rfl
  constructor
  · intro hk j hj
    have h1 := (mem_K_iff.mp hk).1 ⟨0, hn⟩ j
    rw [conj_entry_J1, ite_eq_left rfl, ite_eq_right hj, mul_one, norm_mul, norm_inv, hqp] at h1
    exact (inv_mul_le_iff₀ (q_pos p)).mp h1 |>.trans (by rw [mul_one])
  · intro h
    have hi := (row_small_inv k.property ⟨0, hn⟩ h).2
    refine mem_K_iff.mpr ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [conj_entry_J1]
      by_cases ha : a = ⟨0, hn⟩ <;> by_cases hb : b = ⟨0, hn⟩
      · subst ha hb
        simp only [↓reduceIte, norm_mul, norm_inv, hqp]
        rw [mul_right_comm, inv_mul_cancel₀ (q_pos p).ne', one_mul]
        exact (mem_K_iff.mp k.property).1 _ _
      · subst ha
        simp only [↓reduceIte, hb, mul_one, norm_mul, norm_inv, hqp]
        rw [inv_mul_le_iff₀ (q_pos p), mul_one]
        exact h b hb
      · subst hb
        simp only [ha, ↓reduceIte, one_mul, norm_mul, hqp]
        exact (mul_le_of_le_one_left (q_pos p).le ((mem_K_iff.mp k.property).1 _ _)).trans (q_lt p).le
      · simp only [ha, hb, ↓reduceIte, one_mul, mul_one]
        exact (mem_K_iff.mp k.property).1 _ _
    · rw [show ((T0 hn)⁻¹ * k.val * T0 hn)⁻¹ = (T0 hn)⁻¹ * k.val⁻¹ * T0 hn by group, conj_entry_J1]
      by_cases ha : a = ⟨0, hn⟩ <;> by_cases hb : b = ⟨0, hn⟩
      · subst ha hb
        simp only [↓reduceIte, norm_mul, norm_inv, hqp]
        rw [mul_right_comm, inv_mul_cancel₀ (q_pos p).ne', one_mul]
        exact (mem_K_iff.mp k.property).2 _ _
      · subst ha
        simp only [↓reduceIte, hb, mul_one, norm_mul, norm_inv, hqp]
        rw [inv_mul_le_iff₀ (q_pos p), mul_one]
        exact hi b hb
      · subst hb
        simp only [ha, ↓reduceIte, one_mul, norm_mul, hqp]
        exact (mul_le_of_le_one_left (q_pos p).le ((mem_K_iff.mp k.property).2 _ _)).trans (q_lt p).le
      · simp only [ha, hb, ↓reduceIte, one_mul, mul_one]
        exact (mem_K_iff.mp k.property).2 _ _

theorem mem_J2_iff (hn : 0 < n) (k : K p n) :
    k ∈ J2 (p := p) hn ↔ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → ‖k.val.val i ⟨0, hn⟩‖ ≤ q p := by
  have hqp : ‖(p : ℚ_[p])‖ = q p := rfl
  constructor
  · intro hk i hi
    have h1 := (mem_K_iff.mp hk).1 i ⟨0, hn⟩
    rw [conj_entry_J2, ite_eq_right hi, ite_eq_left rfl, one_mul, norm_mul, norm_inv, hqp] at h1
    exact (mul_inv_le_iff₀ (q_pos p)).mp h1 |>.trans (by rw [one_mul])
  · intro h
    have hi := (col_small_inv k.property ⟨0, hn⟩ h).2
    refine mem_K_iff.mpr ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [conj_entry_J2]
      by_cases ha : a = ⟨0, hn⟩ <;> by_cases hb : b = ⟨0, hn⟩
      · subst ha hb
        simp only [↓reduceIte, norm_mul, norm_inv, hqp]
        rw [mul_right_comm, mul_inv_cancel₀ (q_pos p).ne', one_mul]
        exact (mem_K_iff.mp k.property).1 _ _
      · subst ha
        simp only [↓reduceIte, hb, mul_one, norm_mul, hqp]
        exact (mul_le_of_le_one_right (q_pos p).le ((mem_K_iff.mp k.property).1 _ _)).trans (q_lt p).le
      · subst hb
        simp only [ha, ↓reduceIte, one_mul, norm_mul, norm_inv, hqp]
        rw [mul_inv_le_iff₀ (q_pos p), one_mul]
        exact h a ha
      · simp only [ha, hb, ↓reduceIte, one_mul, mul_one]
        exact (mem_K_iff.mp k.property).1 _ _
    · rw [show (T0 hn * k.val * (T0 hn)⁻¹)⁻¹ = T0 hn * k.val⁻¹ * (T0 hn)⁻¹ by group, conj_entry_J2]
      by_cases ha : a = ⟨0, hn⟩ <;> by_cases hb : b = ⟨0, hn⟩
      · subst ha hb
        simp only [↓reduceIte, norm_mul, norm_inv, hqp]
        rw [mul_right_comm, mul_inv_cancel₀ (q_pos p).ne', one_mul]
        exact (mem_K_iff.mp k.property).2 _ _
      · subst ha
        simp only [↓reduceIte, hb, mul_one, norm_mul, hqp]
        exact (mul_le_of_le_one_right (q_pos p).le ((mem_K_iff.mp k.property).2 _ _)).trans (q_lt p).le
      · subst hb
        simp only [ha, ↓reduceIte, one_mul, norm_mul, norm_inv, hqp]
        rw [mul_inv_le_iff₀ (q_pos p), one_mul]
        exact hi a ha
      · simp only [ha, hb, ↓reduceIte, one_mul, mul_one]
        exact (mem_K_iff.mp k.property).2 _ _

abbrev I1 (p n : ℕ) := (i : Fin n) × ({j : Fin n // i < j} → Fin p)
abbrev I2 (p n : ℕ) := (i : Fin n) × ({r : Fin n // r < i} → Fin p)

def rowUMat (i : Fin n) (a : {j : Fin n // i < j} → ℚ_[p]) : Mat p n :=
  Matrix.of fun r c =>
    if r = c then 1 else if h : r = i ∧ i < c then a ⟨c, h.2⟩ else 0

theorem rowUMat_mul_neg (i : Fin n) (a : {j : Fin n // i < j} → ℚ_[p]) :
    rowUMat i a * rowUMat i (-a) = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left rfl, Fintype.sum_eq_single r]
    · simp [rowUMat]
    · intro k hk
      by_cases h1 : r = i ∧ i < k
      · rcases h1 with ⟨rfl, hik⟩
        simp [rowUMat, hik.ne, hik.ne']
      · simp [rowUMat, hk.symm, h1]
  · rw [ite_eq_right hrc]
    by_cases hri : r = i ∧ i < c
    · rcases hri with ⟨rfl, hic⟩
      rw [← add_sum_erase _ _ (mem_univ r),
        sum_eq_single_of_mem c (mem_erase.mpr ⟨hic.ne', mem_univ _⟩)]
      · simp [rowUMat, hic, hic.ne]
      · intro k hk hkc
        have hkr := (mem_erase.mp hk).1
        have hk' : ¬ (k = r ∧ r < c) := by omega
        simp [rowUMat, hkc, hk']
    · refine sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        simp [rowUMat, hrc, hri]
      · by_cases h1 : r = i ∧ i < k
        · have hk' : ¬ (k = i ∧ i < c) := by omega
          by_cases hkc : k = c
          · subst hkc; exact (hri h1).elim
          · simp [rowUMat, hkc, hk']
        · simp [rowUMat, hkr, h1]

def rowU (i : Fin n) (a : {j : Fin n // i < j} → Fin p) : G p n where
  val := rowUMat (p := p) i fun j => ((a j).val : ℚ_[p])
  inv := rowUMat (p := p) i fun j => -((a j).val : ℚ_[p])
  val_inv := rowUMat_mul_neg (p := p) i _
  inv_val := by
    have h : (fun j : {j : Fin n // i < j} => ((a j).val : ℚ_[p])) =
        -(fun j => -((a j).val : ℚ_[p])) := by funext j; simp
    rw [h]
    exact rowUMat_mul_neg (p := p) i _

theorem rowU_val (i : Fin n) (a : {j : Fin n // i < j} → Fin p) :
    (rowU (p := p) i a).val = rowUMat (p := p) i fun j => ((a j).val : ℚ_[p]) := rfl

theorem rowU_inv_val (i : Fin n) (a : {j : Fin n // i < j} → Fin p) :
    ((rowU (p := p) i a)⁻¹).val = rowUMat (p := p) i fun j => -((a j).val : ℚ_[p]) := rfl

theorem rowU_mem_B (i : Fin n) (a : {j : Fin n // i < j} → Fin p) : rowU (p := p) i a ∈ B p n := by
  intro r c hcr
  rw [rowU_val]
  have h1 : r ≠ c := hcr.ne'
  have h2 : ¬ (r = i ∧ i < c) := by intro h; rw [h.1] at hcr; exact hcr.not_gt h.2
  simp [rowUMat, h1, h2]

theorem rowU_mem_K (i : Fin n) (a : {j : Fin n // i < j} → Fin p) : rowU (p := p) i a ∈ K p n := by
  refine mem_K_iff.mpr ⟨fun r c => ?_, fun r c => ?_⟩
  · rw [rowU_val]
    unfold rowUMat; simp only [of_apply]
    split_ifs
    · exact norm_one.le
    · exact_mod_cast Padic.norm_int_le_one (((a _).val : ℕ) : ℤ)
    · simp
  · rw [rowU_inv_val]
    unfold rowUMat; simp only [of_apply]
    split_ifs
    · exact norm_one.le
    · rw [norm_neg]; exact_mod_cast Padic.norm_int_le_one (((a _).val : ℕ) : ℤ)
    · simp

def colUMat (i : Fin n) (c : {r : Fin n // r < i} → ℚ_[p]) : Mat p n :=
  Matrix.of fun r j =>
    if r = j then 1 else if h : r < i ∧ j = i then c ⟨r, h.1⟩ else 0

theorem colUMat_mul_neg (i : Fin n) (c : {r : Fin n // r < i} → ℚ_[p]) :
    colUMat i c * colUMat i (-c) = 1 := by
  ext r j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hrj : r = j
  · subst hrj
    rw [ite_eq_left rfl, Fintype.sum_eq_single r]
    · simp [colUMat]
    · intro k hk
      by_cases h1 : r < i ∧ k = i
      · rcases h1 with ⟨hri, rfl⟩
        simp [colUMat, hri.ne, hri.ne']
      · simp [colUMat, hk.symm, h1]
  · rw [ite_eq_right hrj]
    by_cases hji : r < i ∧ j = i
    · rcases hji with ⟨hri, rfl⟩
      rw [← add_sum_erase _ _ (mem_univ r),
        sum_eq_single_of_mem j (mem_erase.mpr ⟨hri.ne', mem_univ _⟩)]
      · simp [colUMat, hri, hri.ne]
      · intro k hk hkj
        have hkr := (mem_erase.mp hk).1
        have hk' : ¬ (r < j ∧ k = j) := by omega
        simp [colUMat, hkr.symm, hk']
    · refine sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        simp [colUMat, hrj, hji]
      · by_cases h1 : r < i ∧ k = i
        · have hk' : ¬ (k < i ∧ j = i) := by omega
          by_cases hkj : k = j
          · subst hkj; exact (hji h1).elim
          · simp [colUMat, hkj, hk']
        · simp [colUMat, hkr, h1]

def colU' (i : Fin n) (c : {r : Fin n // r < i} → Fin p) : G p n where
  val := colUMat (p := p) i fun r => ((c r).val : ℚ_[p])
  inv := colUMat (p := p) i fun r => -((c r).val : ℚ_[p])
  val_inv := colUMat_mul_neg (p := p) i _
  inv_val := by
    have h : (fun r : {r : Fin n // r < i} => ((c r).val : ℚ_[p])) =
        -(fun r => -((c r).val : ℚ_[p])) := by funext r; simp
    rw [h]
    exact colUMat_mul_neg (p := p) i _

theorem colU'_val (i : Fin n) (c : {r : Fin n // r < i} → Fin p) :
    (colU' (p := p) i c).val = colUMat (p := p) i fun r => ((c r).val : ℚ_[p]) := rfl

theorem colU'_inv_val (i : Fin n) (c : {r : Fin n // r < i} → Fin p) :
    ((colU' (p := p) i c)⁻¹).val = colUMat (p := p) i fun r => -((c r).val : ℚ_[p]) := rfl

theorem colU'_mem_B (i : Fin n) (c : {r : Fin n // r < i} → Fin p) : colU' (p := p) i c ∈ B p n := by
  intro r j hjr
  rw [colU'_val]
  have h1 : r ≠ j := hjr.ne'
  have h2 : ¬ (r < i ∧ j = i) := by intro h; rw [h.2] at hjr; exact hjr.not_gt h.1
  simp [colUMat, h1, h2]

theorem colU'_mem_K (i : Fin n) (c : {r : Fin n // r < i} → Fin p) : colU' (p := p) i c ∈ K p n := by
  refine mem_K_iff.mpr ⟨fun r j => ?_, fun r j => ?_⟩
  · rw [colU'_val]
    unfold colUMat; simp only [of_apply]
    split_ifs
    · exact norm_one.le
    · exact_mod_cast Padic.norm_int_le_one (((c _).val : ℕ) : ℤ)
    · simp
  · rw [colU'_inv_val]
    unfold colUMat; simp only [of_apply]
    split_ifs
    · exact norm_one.le
    · rw [norm_neg]; exact_mod_cast Padic.norm_int_le_one (((c _).val : ℕ) : ℤ)
    · simp

def sMat (hn : 0 < n) (i : Fin n) : K p n := ⟨pGL (Equiv.swap ⟨0, hn⟩ i), pGL_mem_K _⟩

theorem sMat_inv (hn : 0 < n) (i : Fin n) : (sMat (p := p) hn i)⁻¹ = sMat hn i := by
  apply Subtype.ext
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  ext r c
  rw [Units.val_mul, sMat, pGL_mul_apply, coe_pGL, Units.val_one]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.swap_inv, Equiv.swap_apply_self, Matrix.one_apply]

theorem sMat_T0 (hn : 0 < n) (i : Fin n) :
    (sMat (p := p) hn i).val * T0 hn = T p i * (sMat hn i).val := by
  apply Units.ext
  ext r c
  rw [Units.val_mul, Units.val_mul, sMat, T0, T_matrix, T_matrix, Matrix.mul_diagonal,
    Matrix.diagonal_mul, coe_pGL]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.swap_inv]
  by_cases h : Equiv.swap ⟨0, hn⟩ i r = c
  · rw [ite_eq_left h, one_mul, mul_one]
    subst h
    have hiff : Equiv.swap ⟨0, hn⟩ i r = ⟨0, hn⟩ ↔ r = i := by
      constructor
      · intro h1; simpa using congrArg (Equiv.swap ⟨0, hn⟩ i) h1
      · rintro rfl; exact Equiv.swap_apply_right _ _
    by_cases hr : r = i
    · rw [ite_eq_left hr, ite_eq_left (hiff.mpr hr)]
    · rw [ite_eq_right hr, ite_eq_right (mt hiff.mp hr)]
  · rw [ite_eq_right h, zero_mul, mul_zero]

def rep1 (hn : 0 < n) (x : I1 p n) : K p n :=
  ⟨rowU x.1 x.2, rowU_mem_K x.1 x.2⟩ * sMat hn x.1

def rep2 (hn : 0 < n) (y : I2 p n) : K p n :=
  ⟨colU' y.1 y.2, colU'_mem_K y.1 y.2⟩ * sMat hn y.1

theorem mul_rowU_apply (M : Mat p n) (i : Fin n) (a : {j : Fin n // i < j} → Fin p) (r c : Fin n) :
    (M * (rowU (p := p) i a).val) r c =
      M r c + if h : i < c then M r i * ((a ⟨c, h⟩).val : ℚ_[p]) else 0 := by
  rw [Matrix.mul_apply, rowU_val]
  by_cases h : i < c
  · rw [dite_eq_left h, ← add_sum_erase _ _ (mem_univ c),
      sum_eq_single_of_mem i (mem_erase.mpr ⟨h.ne, mem_univ _⟩)]
    · simp [rowUMat, h.ne, h]
    · intro k hk hki
      have hkc := (mem_erase.mp hk).1
      simp [rowUMat, hkc, hki]
  · rw [dite_eq_right h, Fintype.sum_eq_single c]
    · simp [rowUMat]
    · intro k hkc
      simp [rowUMat, hkc, h]

theorem colU'_inv_mul_apply (M : Mat p n) (i : Fin n) (c : {r : Fin n // r < i} → Fin p)
    (r j : Fin n) :
    (((colU' (p := p) i c)⁻¹).val * M) r j =
      M r j - if h : r < i then ((c ⟨r, h⟩).val : ℚ_[p]) * M i j else 0 := by
  rw [Matrix.mul_apply, colU'_inv_val]
  by_cases h : r < i
  · rw [dite_eq_left h, ← add_sum_erase _ _ (mem_univ r),
      sum_eq_single_of_mem i (mem_erase.mpr ⟨h.ne', mem_univ _⟩)]
    · simp [colUMat, h.ne, h, sub_eq_add_neg]
    · intro k hk hki
      have hkr := (mem_erase.mp hk).1
      simp [colUMat, hkr.symm, hki]
  · rw [dite_eq_right h, Fintype.sum_eq_single r]
    · simp [colUMat]
    · intro k hkr
      simp [colUMat, hkr.symm, h]

theorem exists_row_unit {k : G p n} (hk : k ∈ K p n) (r : Fin n) :
    ∃ i : Fin n, ‖k.val r i‖ = 1 := by
  by_contra h
  push Not at h
  have hle : ∀ i, ‖k.val r i‖ ≤ q p := fun i =>
    small.mpr (lt_of_le_of_ne ((mem_K_iff.mp hk).1 r i) (h i))
  have he : ‖(k.val * (k⁻¹).val) r r‖ ≤ q p := by
    rw [Matrix.mul_apply]
    refine norm_sum_le' _ _ (q_pos p).le fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_K_iff.mp hk).2 j r)).trans (hle j)
  rw [Units.mul_inv, Matrix.one_apply_eq, norm_one] at he
  exact (q_lt p).not_ge he

theorem exists_col_unit {k : G p n} (hk : k ∈ K p n) (c : Fin n) :
    ∃ i : Fin n, ‖k.val i c‖ = 1 :=
  exists_row_unit ((gelfand_trGL n).mem k hk) c

theorem rep1_inv_row0 (hn : 0 < n) (i : Fin n) (a : {j : Fin n // i < j} → Fin p) (c : Fin n) :
    (((rep1 (p := p) hn ⟨i, a⟩)⁻¹).val).val ⟨0, hn⟩ c =
      if i = c then 1 else if h : i < c then -((a ⟨c, h⟩).val : ℚ_[p]) else 0 := by
  have he : ((rep1 hn ⟨i, a⟩)⁻¹).val = (sMat hn i).val * (rowU i a)⁻¹ := by
    rw [rep1, _root_.mul_inv_rev, sMat_inv]
    rfl
  rw [he, Units.val_mul, sMat, pGL_mul_apply, Equiv.swap_inv, Equiv.swap_apply_left]
  change rowUMat (p := p) i (fun j => -((a j).val : ℚ_[p])) i c = _
  unfold rowUMat
  simp only [of_apply, true_and]

theorem rep2_col0 (hn : 0 < n) (i : Fin n) (c : {r : Fin n // r < i} → Fin p) (r : Fin n) :
    (rep2 (p := p) hn ⟨i, c⟩).val.val r ⟨0, hn⟩ =
      if r = i then 1 else if h : r < i then ((c ⟨r, h⟩).val : ℚ_[p]) else 0 := by
  rw [rep2, Subgroup.coe_mul, Units.val_mul, sMat, mul_pGL_apply, Equiv.swap_apply_left]
  change colUMat (p := p) i (fun j => ((c j).val : ℚ_[p])) r i = _
  unfold colUMat
  simp only [of_apply, and_true]

theorem tiles_J1 (hn : 0 < n) : Tiles (rep1 (p := p) hn) (J1 (p := p) hn).subtype := by
  intro k
  let S : Finset (Fin n) := univ.filter fun i => ‖(k.val⁻¹).val ⟨0, hn⟩ i‖ = 1
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_row_unit ((K p n).inv_mem k.property) ⟨0, hn⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := S.min' hSne
  have hi : ‖(k.val⁻¹).val ⟨0, hn⟩ i‖ = 1 := (mem_filter.mp (S.min'_mem hSne)).2
  have hmin : ∀ j : Fin n, j < i → ‖(k.val⁻¹).val ⟨0, hn⟩ j‖ ≤ q p := by
    intro j hj
    have hne : ‖(k.val⁻¹).val ⟨0, hn⟩ j‖ ≠ 1 := fun he =>
      hj.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _, he⟩))
    exact small.mpr (lt_of_le_of_ne ((mem_K_iff.mp k.property).2 _ _) hne)
  let u := (k.val⁻¹).val ⟨0, hn⟩ i
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hi]; exact one_ne_zero)
  let a : {j : Fin n // i < j} → Fin p := fun j => digit (-(u⁻¹ * (k.val⁻¹).val ⟨0, hn⟩ j.val))
  have hv : (rep1 hn ⟨i, a⟩)⁻¹ * k ∈ J1 hn := by
    have hinv : ((rep1 hn ⟨i, a⟩)⁻¹ * k)⁻¹ ∈ J1 hn ↔ (rep1 hn ⟨i, a⟩)⁻¹ * k ∈ J1 hn :=
      (J1 hn).inv_mem_iff
    rw [← hinv, mem_J1_iff]
    intro c hc
    have hmul : (((rep1 hn ⟨i, a⟩)⁻¹ * k)⁻¹).val = k.val⁻¹ * (rowU i a * (sMat hn i).val) := by
      simp [rep1]
    rw [hmul, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, sMat, mul_pGL_apply]
    let c' := Equiv.swap ⟨0, hn⟩ i c
    have hc' : c' ≠ i := by
      intro h
      apply hc
      have := congrArg (Equiv.swap ⟨0, hn⟩ i) h
      simpa [c'] using this
    rw [mul_rowU_apply]
    rcases lt_or_gt_of_ne hc' with hlt | hgt
    · rw [dite_eq_right hlt.not_gt, add_zero]
      exact hmin c' hlt
    · rw [dite_eq_left hgt]
      have hle : ‖-(u⁻¹ * (k.val⁻¹).val ⟨0, hn⟩ c')‖ ≤ 1 := by
        rw [norm_neg, norm_mul, norm_inv, hi, inv_one, one_mul]
        exact (mem_K_iff.mp k.property).2 _ _
      have hd := digit_spec hle
      have he : (k.val⁻¹).val ⟨0, hn⟩ c' + u * ((a ⟨c', hgt⟩).val : ℚ_[p]) =
          -u * (-(u⁻¹ * (k.val⁻¹).val ⟨0, hn⟩ c') - ((a ⟨c', hgt⟩).val : ℚ_[p])) := by
        field_simp [hu0]
        ring
      change ‖(k.val⁻¹).val ⟨0, hn⟩ c' + u * ((a ⟨c', hgt⟩).val : ℚ_[p])‖ ≤ q p
      rw [he, norm_mul, norm_neg, hi, one_mul]
      exact hd
  refine ⟨⟨i, a⟩, ⟨⟨(rep1 hn ⟨i, a⟩)⁻¹ * k, hv⟩, by simp⟩, ?_⟩
  rintro ⟨i', a'⟩ ⟨v', hv'⟩
  have hkinv : k.val⁻¹ = (v'.val⁻¹).val * ((rep1 hn ⟨i', a'⟩)⁻¹).val := by
    have h1 := congrArg (fun z : K p n => z.val⁻¹) hv'
    simpa [_root_.mul_inv_rev] using h1
  have hv'inv := (mem_J1_iff hn _).mp ((J1 hn).inv_mem v'.property)
  have hu' : ‖(v'.val⁻¹).val.val ⟨0, hn⟩ ⟨0, hn⟩‖ = 1 :=
    (row_small_inv (v'.val⁻¹).property ⟨0, hn⟩ hv'inv).1
  let u' := (v'.val⁻¹).val.val ⟨0, hn⟩ ⟨0, hn⟩
  have happrox : ∀ c : Fin n,
      ‖(k.val⁻¹).val ⟨0, hn⟩ c - u' * (((rep1 hn ⟨i', a'⟩)⁻¹).val).val ⟨0, hn⟩ c‖ ≤ q p := by
    intro c
    rw [hkinv, Units.val_mul, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ ⟨0, hn⟩),
      add_sub_cancel_left]
    refine norm_sum_le' _ _ (q_pos p).le fun l hl => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((mem_K_iff.mp (rep1 hn ⟨i', a'⟩).property).2 l c)).trans (hv'inv l (mem_erase.mp hl).1)
  have hi'_norm : ‖(k.val⁻¹).val ⟨0, hn⟩ i'‖ = 1 := by
    have ha' := happrox i'
    rw [rep1_inv_row0, ite_eq_left rfl, mul_one] at ha'
    have hnot : ¬ ‖(k.val⁻¹).val ⟨0, hn⟩ i'‖ ≤ q p :=
      (near_norm ha').not.mpr (by rw [hu']; exact (q_lt p).not_ge)
    exact le_antisymm ((mem_K_iff.mp k.property).2 _ _)
      (by by_contra! hlt; exact hnot (small.mpr hlt))
  have hi'_min : ∀ c : Fin n, c < i' → ‖(k.val⁻¹).val ⟨0, hn⟩ c‖ ≤ q p := by
    intro c hc
    have ha' := happrox c
    rw [rep1_inv_row0, ite_eq_right hc.ne', dite_eq_right hc.not_gt, mul_zero, sub_zero] at ha'
    exact ha'
  have hieq : i' = i := by
    refine le_antisymm ?_ (S.min'_le i' (mem_filter.mpr ⟨mem_univ _, hi'_norm⟩))
    by_contra! hlt
    exact (q_lt p).not_ge (hi ▸ hi'_min i hlt)
  subst hieq
  congr 1
  funext ⟨c, hc⟩
  have hu_near : ‖u - u'‖ ≤ q p := by
    have ha' := happrox i
    rwa [rep1_inv_row0, ite_eq_left rfl, mul_one] at ha'
  have hc_near : ‖(k.val⁻¹).val ⟨0, hn⟩ c + u' * ((a' ⟨c, hc⟩).val : ℚ_[p])‖ ≤ q p := by
    have ha' := happrox c
    rw [rep1_inv_row0, ite_eq_right hc.ne, dite_eq_left hc, mul_neg, sub_neg_eq_add] at ha'
    exact ha'
  have hc_near2 : ‖(k.val⁻¹).val ⟨0, hn⟩ c + u * ((a' ⟨c, hc⟩).val : ℚ_[p])‖ ≤ q p := by
    have he : (k.val⁻¹).val ⟨0, hn⟩ c + u * ((a' ⟨c, hc⟩).val : ℚ_[p]) =
        ((k.val⁻¹).val ⟨0, hn⟩ c + u' * ((a' ⟨c, hc⟩).val : ℚ_[p])) +
        (u - u') * ((a' ⟨c, hc⟩).val : ℚ_[p]) := by ring
    rw [he]
    refine (Padic.nonarchimedean _ _).trans (max_le hc_near ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (by exact_mod_cast Padic.norm_int_le_one (((a' ⟨c, hc⟩).val : ℕ) : ℤ))).trans hu_near
  have hle : ‖-(u⁻¹ * (k.val⁻¹).val ⟨0, hn⟩ c)‖ ≤ 1 := by
    rw [norm_neg, norm_mul, norm_inv, hi, inv_one, one_mul]
    exact (mem_K_iff.mp k.property).2 _ _
  apply digit_sep
  have hd : ‖-(u⁻¹ * (k.val⁻¹).val ⟨0, hn⟩ c) - ((a' ⟨c, hc⟩).val : ℚ_[p])‖ ≤ q p := by
    have he : -(u⁻¹ * (k.val⁻¹).val ⟨0, hn⟩ c) - ((a' ⟨c, hc⟩).val : ℚ_[p]) =
        -u⁻¹ * ((k.val⁻¹).val ⟨0, hn⟩ c + u * ((a' ⟨c, hc⟩).val : ℚ_[p])) := by
      field_simp [hu0]
      ring
    rw [he, norm_mul, norm_neg, norm_inv, hi, inv_one, one_mul]
    exact hc_near2
  exact sub_small (by rw [norm_sub_rev]; exact hd) (digit_spec hle)

theorem tiles_J2 (hn : 0 < n) : Tiles (rep2 (p := p) hn) (J2 (p := p) hn).subtype := by
  intro k
  let S : Finset (Fin n) := univ.filter fun i => ‖k.val.val i ⟨0, hn⟩‖ = 1
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_col_unit k.property ⟨0, hn⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := S.max' hSne
  have hi : ‖k.val.val i ⟨0, hn⟩‖ = 1 := (mem_filter.mp (S.max'_mem hSne)).2
  have hmax : ∀ r : Fin n, i < r → ‖k.val.val r ⟨0, hn⟩‖ ≤ q p := by
    intro r hr
    have hne : ‖k.val.val r ⟨0, hn⟩‖ ≠ 1 := fun he =>
      hr.not_ge (S.le_max' r (mem_filter.mpr ⟨mem_univ _, he⟩))
    exact small.mpr (lt_of_le_of_ne ((mem_K_iff.mp k.property).1 _ _) hne)
  let u := k.val.val i ⟨0, hn⟩
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hi]; exact one_ne_zero)
  let c : {r : Fin n // r < i} → Fin p := fun r => digit (k.val.val r.val ⟨0, hn⟩ * u⁻¹)
  have hv : (rep2 hn ⟨i, c⟩)⁻¹ * k ∈ J2 hn := by
    rw [mem_J2_iff]
    intro r hr
    have hmul : ((rep2 hn ⟨i, c⟩)⁻¹ * k).val = (sMat hn i).val * ((colU' i c)⁻¹ * k.val) := by
      rw [rep2, _root_.mul_inv_rev, sMat_inv]
      simp [mul_assoc]
    rw [hmul, Units.val_mul, sMat, pGL_mul_apply, Equiv.swap_inv]
    let r' := Equiv.swap ⟨0, hn⟩ i r
    have hr' : r' ≠ i := by
      intro h
      apply hr
      have := congrArg (Equiv.swap ⟨0, hn⟩ i) h
      simpa [r'] using this
    rw [Units.val_mul, colU'_inv_mul_apply]
    rcases lt_or_gt_of_ne hr' with hlt | hgt
    · rw [dite_eq_left hlt]
      have hle : ‖k.val.val r' ⟨0, hn⟩ * u⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv, hi, inv_one, mul_one]
        exact (mem_K_iff.mp k.property).1 _ _
      have hd := digit_spec hle
      have he : k.val.val r' ⟨0, hn⟩ - ((c ⟨r', hlt⟩).val : ℚ_[p]) * u =
          (k.val.val r' ⟨0, hn⟩ * u⁻¹ - ((c ⟨r', hlt⟩).val : ℚ_[p])) * u := by
        field_simp [hu0]
      change ‖k.val.val r' ⟨0, hn⟩ - ((c ⟨r', hlt⟩).val : ℚ_[p]) * u‖ ≤ q p
      rw [he, norm_mul, hi, mul_one]
      exact hd
    · rw [dite_eq_right hgt.not_gt, sub_zero]
      exact hmax r' hgt
  refine ⟨⟨i, c⟩, ⟨⟨(rep2 hn ⟨i, c⟩)⁻¹ * k, hv⟩, by simp⟩, ?_⟩
  rintro ⟨i', c'⟩ ⟨v', hv'⟩
  have hkval : k.val = (rep2 hn ⟨i', c'⟩).val * v'.val.val := congrArg Subtype.val hv'
  have hv'j2 := (mem_J2_iff hn _).mp v'.property
  have hu' : ‖v'.val.val.val ⟨0, hn⟩ ⟨0, hn⟩‖ = 1 :=
    (col_small_inv v'.val.property ⟨0, hn⟩ hv'j2).1
  let u' := v'.val.val.val ⟨0, hn⟩ ⟨0, hn⟩
  have happrox : ∀ r : Fin n,
      ‖k.val.val r ⟨0, hn⟩ - (rep2 hn ⟨i', c'⟩).val.val r ⟨0, hn⟩ * u'‖ ≤ q p := by
    intro r
    rw [hkval, Units.val_mul, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ ⟨0, hn⟩),
      add_sub_cancel_left]
    refine norm_sum_le' _ _ (q_pos p).le fun l hl => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mem_K_iff.mp (rep2 hn ⟨i', c'⟩).property).1 r l)).trans (hv'j2 l (mem_erase.mp hl).1)
  have hi'_norm : ‖k.val.val i' ⟨0, hn⟩‖ = 1 := by
    have ha' := happrox i'
    rw [rep2_col0, ite_eq_left rfl, one_mul] at ha'
    have hnot : ¬ ‖k.val.val i' ⟨0, hn⟩‖ ≤ q p :=
      (near_norm ha').not.mpr (by rw [hu']; exact (q_lt p).not_ge)
    exact le_antisymm ((mem_K_iff.mp k.property).1 _ _)
      (by by_contra! hlt; exact hnot (small.mpr hlt))
  have hi'_max : ∀ r : Fin n, i' < r → ‖k.val.val r ⟨0, hn⟩‖ ≤ q p := by
    intro r hr
    have ha' := happrox r
    rw [rep2_col0, ite_eq_right hr.ne', dite_eq_right hr.not_gt, zero_mul, sub_zero] at ha'
    exact ha'
  have hieq : i' = i := by
    refine le_antisymm (S.le_max' i' (mem_filter.mpr ⟨mem_univ _, hi'_norm⟩)) ?_
    by_contra! hlt
    exact (q_lt p).not_ge (hi ▸ hi'_max i hlt)
  subst hieq
  congr 1
  funext ⟨r, hr⟩
  have hu_near : ‖u - u'‖ ≤ q p := by
    have ha' := happrox i
    rwa [rep2_col0, ite_eq_left rfl, one_mul] at ha'
  have hr_near : ‖k.val.val r ⟨0, hn⟩ - ((c' ⟨r, hr⟩).val : ℚ_[p]) * u'‖ ≤ q p := by
    have ha' := happrox r
    rwa [rep2_col0, ite_eq_right hr.ne, dite_eq_left hr] at ha'
  have hr_near2 : ‖k.val.val r ⟨0, hn⟩ - ((c' ⟨r, hr⟩).val : ℚ_[p]) * u‖ ≤ q p := by
    have he : k.val.val r ⟨0, hn⟩ - ((c' ⟨r, hr⟩).val : ℚ_[p]) * u =
        (k.val.val r ⟨0, hn⟩ - ((c' ⟨r, hr⟩).val : ℚ_[p]) * u') -
        ((c' ⟨r, hr⟩).val : ℚ_[p]) * (u - u') := by ring
    rw [he, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le hr_near ?_)
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by exact_mod_cast Padic.norm_int_le_one (((c' ⟨r, hr⟩).val : ℕ) : ℤ))).trans hu_near
  have hle : ‖k.val.val r ⟨0, hn⟩ * u⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hi, inv_one, mul_one]
    exact (mem_K_iff.mp k.property).1 _ _
  apply digit_sep
  have hd : ‖k.val.val r ⟨0, hn⟩ * u⁻¹ - ((c' ⟨r, hr⟩).val : ℚ_[p])‖ ≤ q p := by
    have he : k.val.val r ⟨0, hn⟩ * u⁻¹ - ((c' ⟨r, hr⟩).val : ℚ_[p]) =
        (k.val.val r ⟨0, hn⟩ - ((c' ⟨r, hr⟩).val : ℚ_[p]) * u) * u⁻¹ := by
      field_simp [hu0]
    rw [he, norm_mul, norm_inv, hi, inv_one, mul_one]
    exact hr_near2
  exact sub_small (by rw [norm_sub_rev]; exact hd) (digit_spec hle)

omit [Fact p.Prime] in
theorem card_I1_eq_I2 : Fintype.card (I1 p n) = Fintype.card (I2 p n) := by
  simp only [I1, I2, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have e1 : Fintype.card {j : Fin n // i.rev < j} = Fintype.card {r : Fin n // r < i} := by
    refine Fintype.card_congr ⟨fun j => ⟨j.val.rev, ?_⟩, fun r => ⟨r.val.rev, ?_⟩,
      fun j => by ext; simp, fun r => by ext; simp⟩
    · exact Fin.rev_lt_rev.mp (by simpa using j.property)
    · exact Fin.rev_lt_rev.mp (by simpa using r.property)
  exact e1

theorem card_gt (i : Fin n) : Fintype.card {j : Fin n // i < j} = n - 1 - i.val := by
  have he : Fintype.card {j : Fin n // i < j} = (univ.filter fun j : Fin n => i < j).card :=
    Fintype.card_subtype _
  rw [he]
  have h1 : (univ.filter fun j : Fin n => i < j) = Ioi i := by ext; simp
  rw [h1, Fin.card_Ioi]

theorem card_lt (i : Fin n) : Fintype.card {r : Fin n // r < i} = i.val := by
  have he : Fintype.card {r : Fin n // r < i} = (univ.filter fun r : Fin n => r < i).card :=
    Fintype.card_subtype _
  rw [he]
  have h1 : (univ.filter fun r : Fin n => r < i) = Iio i := by ext; simp
  rw [h1, Fin.card_Iio]

theorem iwasawa_T0 (hn : 0 < n) (F : G p n → ℂ) (hFc : Continuous F)
    (hFb : ∀ b ∈ B p n, ∀ g, F (b * g) = (modChar p n b : ℂ) * F g) :
    avg (fun k : K p n => F (k.val * T0 hn)) = avg (fun k : K p n => F k.val) := by
  have hc1 : Continuous fun k : K p n => F (k.val * T0 hn) := by fun_prop
  have hc2 : Continuous fun k : K p n => F k.val := by fun_prop
  have h1 := tile_avg (tiles_J1 (p := p) hn) continuous_subtype_val _ hc1
  have h2 := tile_avg (tiles_J2 (p := p) hn) continuous_subtype_val _ hc2
  have hcard : (Fintype.card (I1 p n) : ℂ) ≠ 0 := by
    have hne : Nonempty (I1 p n) := ⟨⟨⟨0, hn⟩, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard
  rw [h1, card_I1_eq_I2, h2]
  simp only [I1, I2, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have hterm1 : ∀ a : {j : Fin n // i < j} → Fin p,
      avg (fun v : J1 hn => F (((rep1 hn ⟨i, a⟩ * (J1 hn).subtype v).val) * T0 hn)) =
        (modChar p n (T p i) : ℂ) * avg (fun u : J2 hn => F ((sMat hn i).val * u.val.val)) := by
    intro a
    have heq : (fun v : J1 hn => F (((rep1 hn ⟨i, a⟩ * (J1 hn).subtype v).val) * T0 hn)) =
        fun v : J1 hn => (modChar p n (T p i) : ℂ) *
          F ((sMat hn i).val * (conjT hn v).val.val) := by
      funext v
      have hmul : ((rep1 hn ⟨i, a⟩ * (J1 hn).subtype v).val) * T0 hn =
          (rowU i a * T p i) * ((sMat hn i).val * (conjT hn v).val.val) := by
        change rowU i a * (sMat hn i).val * v.val.val * T0 hn =
          rowU i a * T p i * ((sMat hn i).val * ((T0 hn)⁻¹ * v.val.val * T0 hn))
        calc rowU i a * (sMat hn i).val * v.val.val * T0 hn
            = rowU i a * ((sMat hn i).val * T0 hn) * ((T0 hn)⁻¹ * v.val.val * T0 hn) := by group
          _ = rowU i a * (T p i * (sMat hn i).val) * ((T0 hn)⁻¹ * v.val.val * T0 hn) := by
              rw [sMat_T0 hn i]
          _ = rowU i a * T p i * ((sMat hn i).val * ((T0 hn)⁻¹ * v.val.val * T0 hn)) := by group
      rw [hmul, hFb _ ((B p n).mul_mem (rowU_mem_B i a) (T_upper p i)),
        modChar_mul (rowU_mem_B i a) (T_upper p i),
        modChar_unit (rowU_mem_B i a) (rowU_mem_K i a), one_mul]
    have hc_to : Continuous (conjT (p := p) hn) :=
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hc_inv : Continuous (conjT (p := p) hn).symm :=
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    rw [heq, avg_mul, avg_iso (conjT hn) hc_to hc_inv
      (fun u : J2 hn => F ((sMat hn i).val * u.val.val))]
  have hterm2 : ∀ c : {r : Fin n // r < i} → Fin p,
      avg (fun u : J2 hn => F ((rep2 hn ⟨i, c⟩ * (J2 hn).subtype u).val)) =
        avg (fun u : J2 hn => F ((sMat hn i).val * u.val.val)) := by
    intro c
    have heq : (fun u : J2 hn => F ((rep2 hn ⟨i, c⟩ * (J2 hn).subtype u).val)) =
        fun u : J2 hn => F ((sMat hn i).val * u.val.val) := by
      funext u
      have hmul : (rep2 hn ⟨i, c⟩ * (J2 hn).subtype u).val =
          colU' i c * ((sMat hn i).val * u.val.val) := by
        change colU' i c * (sMat hn i).val * u.val.val = _
        group
      rw [hmul, hFb _ (colU'_mem_B i c), modChar_unit (colU'_mem_B i c) (colU'_mem_K i c),
        Complex.ofReal_one, one_mul]
    rw [heq]
  simp_rw [hterm1, hterm2, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_gt,
    card_lt, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [modChar_T]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr : ((p : ℝ) ^ (n - 1 - i.val)) * (p : ℝ) ^ (2 * (i.val : ℤ) - ((n : ℤ) - 1)) =
      (p : ℝ) ^ i.val := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp]
    congr 1
    have hi : i.val ≤ n - 1 := by omega
    omega
  exact_mod_cast hr

theorem T_zpow_matrix (a : Fin n) (m : ℤ) :
    (((T p a) ^ m : G p n) : Mat p n) =
      diagonal (fun j : Fin n => if j = a then (p : ℚ_[p]) ^ m else 1) := by
  have h1 : ∀ k : ℕ, (((T p a) ^ k : G p n) : Mat p n) =
      diagonal (fun j : Fin n => if j = a then (p : ℚ_[p]) ^ k else 1) := by
    intro k
    induction k with
    | zero => simp [diagonal_one]
    | succ k ihk =>
      rw [pow_succ, Units.val_mul, ihk, T_matrix, diagonal_mul_diagonal]
      congr 1; funext j; split_ifs <;> simp [pow_succ]
  rcases m with k | k
  · simpa using h1 k
  · rw [zpow_negSucc, Matrix.coe_units_inv]
    apply Matrix.inv_eq_right_inv
    change (((T p a) ^ (k + 1) : G p n) : Mat p n) *
      diagonal (fun j : Fin n => if j = a then (p : ℚ_[p]) ^ Int.negSucc k else 1) = 1
    rw [h1 (k + 1), diagonal_mul_diagonal]
    convert diagonal_one
    split_ifs
    · rw [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero _ p_ne_zero')]
    · simp

theorem iwasawa_avg (g : G p n) (F : G p n → ℂ) (hFc : Continuous F)
    (hFb : ∀ b ∈ B p n, ∀ x, F (b * x) = (modChar p n b : ℂ) * F x) :
    avg (fun k : K p n => F (k.val * g)) = avg (fun k : K p n => F k.val) := by
  let S : Subgroup (G p n) := {
    carrier := {x | ∀ (F : G p n → ℂ), Continuous F →
      (∀ b ∈ B p n, ∀ y, F (b * y) = (modChar p n b : ℂ) * F y) →
      avg (fun k : K p n => F (k.val * x)) = avg (fun k : K p n => F k.val)}
    one_mem' := fun F _ _ => by simp
    mul_mem' := fun {a b} ha hb F hFc hFb => by
      have h1 := ha (fun y => F (y * b)) (by fun_prop) (fun c hc y => by
        rw [mul_assoc, hFb c hc])
      simpa only [mul_assoc] using h1.trans (hb F hFc hFb)
    inv_mem' := fun {a} ha F hFc hFb => by
      have h1 := ha (fun y => F (y * a⁻¹)) (by fun_prop) (fun c hc y => by
        rw [mul_assoc, hFb c hc])
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using h1.symm }
  have hK : ∀ k ∈ K p n, k ∈ S := fun k hk F _ _ =>
    avg_right ⟨k, hk⟩ (fun j : K p n => F j.val)
  have hgS : g ∈ S := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have he : g = 1 := Units.ext (by ext i; exact i.elim0)
      rw [he]
      exact S.one_mem
    · obtain ⟨k1, hk1, k2, hk2, μ, rfl⟩ := cartan n g
      refine S.mul_mem (S.mul_mem (hK k1 hk1) ?_) (hK k2 hk2)
      have hT : ∀ i : Fin n, T p i ∈ S := fun i => by
        have hT0 : T0 (p := p) hn ∈ S := fun F hFc hFb => iwasawa_T0 hn F hFc hFb
        have heq : T p i = (sMat hn i).val * T0 hn * ((sMat hn i).val)⁻¹ := by
          rw [sMat_T0 hn i]; group
        rw [heq]
        exact S.mul_mem (S.mul_mem (hK _ (sMat hn i).property) hT0)
          (S.inv_mem (hK _ (sMat hn i).property))
      have hprod : ∀ l : List (Fin n), l.Nodup →
          (((l.map fun i => (T p i) ^ (μ i)).prod : G p n) : Mat p n) =
            diagonal (fun j : Fin n => if j ∈ l then (p : ℚ_[p]) ^ (μ j) else 1) := by
        intro l
        induction l with
        | nil => intro _; simp [diagonal_one]
        | cons a l ih =>
          intro hnd
          obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.prod_cons, Units.val_mul, T_zpow_matrix, ih hl,
            diagonal_mul_diagonal]
          congr 1
          funext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · by_cases hjl : j ∈ l <;> simp [hja, hjl]
      have hpD : pD (p := p) μ = ((List.finRange n).map fun i => (T p i) ^ (μ i)).prod := by
        apply Units.ext
        rw [coe_pD, hprod (List.finRange n) (List.nodup_finRange n)]
        congr 1
        funext j
        simp [List.mem_finRange]
      rw [hpD]
      exact S.list_prod_mem fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact S.zpow_mem (hT i) (μ i)
  exact hgS F hFc hFb

def innerP (f₁ f₂ : Fun p n) : ℂ :=
  avg (fun k : K p n => f₁ k.val * starRingEnd ℂ (f₂ k.val))

theorem innerP_R {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1)
    {f₁ f₂ : Fun p n} (h₁ : f₁ ∈ cyclic (vector (normChar (fun _ => α) p)))
    (h₂ : f₂ ∈ cyclic (vector (normChar (fun _ => α) p))) (g : G p n) :
    innerP (R g f₁) (R g f₂) = innerP f₁ f₂ := by
  have ha : ∀ i, normChar (fun _ => α) p i ≠ 0 := fun i =>
    mul_ne_zero (norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero))
      (zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
        (Fact.out : p.Prime).pos)).ne'))
  have hc1 := eval_cont ha h₁
  have hc2 := eval_cont ha h₂
  have ht1 := transforms_cyclic (vector_left ha) h₁
  have ht2 := transforms_cyclic (vector_left ha) h₂
  apply iwasawa_avg g (fun x => f₁ x * starRingEnd ℂ (f₂ x)) (hc1.mul (Complex.continuous_conj.comp hc2))
  intro b hb x
  rw [ht1 b hb x, ht2 b hb x, map_mul]
  have hnorm : value (normChar (fun _ => α) p) b *
      starRingEnd ℂ (value (normChar (fun _ => α) p) b) = (modChar p n b : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
    exact congrArg ((↑) : ℝ → ℂ) (norm_sq_value hα b)
  calc value (normChar (fun _ => α) p) b * f₁ x *
        (starRingEnd ℂ (value (normChar (fun _ => α) p) b) * starRingEnd ℂ (f₂ x))
      = (value (normChar (fun _ => α) p) b *
        starRingEnd ℂ (value (normChar (fun _ => α) p) b)) *
        (f₁ x * starRingEnd ℂ (f₂ x)) := by ring
    _ = (modChar p n b : ℂ) * (f₁ x * starRingEnd ℂ (f₂ x)) := by rw [hnorm]

theorem open_subgroup_tiles.{u} {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (U : Subgroup H) (hU : IsOpen (U : Set H)) :
    ∃ (ι : Type u) (_ : Fintype ι) (r : ι → H), Nonempty ι ∧ Tiles r U.subtype := by
  classical
  let S := Set.range fun x : H => (fun y => x * y) '' (U : Set H)
  have hne : ∀ x : H, ∃ C : S, x ∈ C.val := fun x =>
    ⟨⟨(fun y => x * y) '' (U : Set H), ⟨x, rfl⟩⟩, ⟨1, U.one_mem, mul_one x⟩⟩
  have hrep : ∀ C : S, ∃ x : H, C.val = (fun y => x * y) '' (U : Set H) := fun C => by
    obtain ⟨x, hx⟩ := C.property
    exact ⟨x, hx.symm⟩
  choose r hr using hrep
  have hopen : ∀ C : S, IsOpen C.val := fun C => by
    rw [hr C]
    have he : (fun y => r C * y) '' (U : Set H) = (fun y => (r C)⁻¹ * y) ⁻¹' (U : Set H) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, he⟩ => by simpa [← he] using hu,
        fun hy => ⟨(r C)⁻¹ * y, hy, by group⟩⟩
    rw [he]
    exact hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun C : S => C.val) hopen
    (fun x _ => Set.mem_iUnion.mpr (hne x))
  refine ⟨↥T, inferInstance, fun C => r C.val, ?_, ?_⟩
  · obtain ⟨C, hCT, _⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (1 : H)))
    exact ⟨⟨C, hCT⟩⟩
  · intro x
    obtain ⟨C, hCT, hxC⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    rw [hr C] at hxC
    obtain ⟨u, hu, he⟩ := hxC
    refine ⟨⟨C, hCT⟩, ⟨⟨u, hu⟩, he.symm⟩, ?_⟩
    rintro ⟨D, hDT⟩ ⟨v, hv⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [hr D, hr C]
    ext y
    simp only [Set.mem_image]
    dsimp only at he hv
    simp only [Subgroup.coe_subtype] at hv
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨u * v.val⁻¹ * w, U.mul_mem (U.mul_mem hu (U.inv_mem v.property)) hw, ?_⟩
      have hx : r D = r C * u * v.val⁻¹ := by
        calc r D = r D * v.val * v.val⁻¹ := by group
          _ = x * v.val⁻¹ := by rw [← hv]
          _ = r C * u * v.val⁻¹ := by rw [← he]
      rw [hx]; group
    · rintro ⟨w, hw, rfl⟩
      refine ⟨v.val * u⁻¹ * w, U.mul_mem (U.mul_mem v.property (U.inv_mem hu)) hw, ?_⟩
      have hx : r C = r D * v.val * u⁻¹ := by
        calc r C = r C * u * u⁻¹ := by group
          _ = x * u⁻¹ := by rw [he]
          _ = r D * v.val * u⁻¹ := by rw [hv]
      rw [hx]; group

end Selberg.Induction.PadicModel
