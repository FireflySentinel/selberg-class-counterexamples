module

public import New.ModP.Family.Steps
public import New.ModP.Saturation.PencilFibre

@[expose] public section

open CatZeroCone
open scoped NNReal

noncomputable section

namespace ModP.Indicator

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {r s s' t t' : ℝ}

local notation:max "p^" s:max => (p : ℝ≥0) ^ (s : ℝ)

@[gcongr] theorem rpow_le_rpow (le : s ≤ t) : p^s ≤ p^t :=
  NNReal.rpow_le_rpow_of_exponent_le (mod_cast NeZero.one_le) le

theorem rpow_pos : 0 < p^s := NNReal.rpow_pos (NeZero.pos _)

theorem rpow_add_one : p^(s + 1) = p * p^s := by
  rw [NNReal.rpow_add_one (NeZero.ne _), mul_comm]

variable (s t) in

def keepArc (Y : Indicator G.M.Filtration Γ) : Indicator G.M.Filtration Γ :=
  (leastSaturating (p^(t - 1) • Y.family)).step p^s

local notation "T" => keepArc

variable {Y Z : Indicator G.M.Filtration Γ}

theorem leastSaturating_rpow_le : leastSaturating (p^(t - 1) • Y.family) ≤ p^t • Y.family := by
  grw [leastSaturating_le, smul_smul, ← rpow_add_one, sub_add_cancel]

theorem keepArc_le : T s t Y ≤ Y :=
  step_le_of_le_coneAdd (leastSaturating_rpow_le.coneAdd_right _) rpow_pos

theorem keepArc_eq_self (long : s + 1 ≤ t) : T s t Y = Y :=
  keepArc_le.antisymm <| le_step_iff.2 <| by
    grw [← le_leastSaturating, ← long, add_sub_cancel_right]

theorem keepArc_eq_bot (lt : t < s) : T s t Y = ⊥ :=
  step_eq_bot (by grw [leastSaturating_rpow_le, Y.le_one])
    (NNReal.rpow_lt_rpow_of_exponent_lt (mod_cast (Fact.out : p.Prime).one_lt) lt)

theorem keepArc_add_one : T (s + 1) (t + 1) Y = T s t Y := by
  rw [keepArc, add_sub_right_comm, rpow_add_one, rpow_add_one, mul_smul, ← pow_one (p : ℝ≥0),
    leastSaturating_pow_smul, step_smul (NeZero.ne _), pow_one, keepArc]

@[gcongr] theorem keepArc_le_keepArc (left : s' ≤ s) (right : t ≤ t') (le : Y ≤ Z) :
    T s t Y ≤ T s' t' Z := by
  have weights : p^(t - 1) • Y.family ≤ p^(t' - 1) • Z.family :=
    smul_mono (by gcongr) (family_mono le)
  exact step_le_step weights.leastSaturating (rpow_le_rpow left)

theorem restrict_le_keepArc (kept : Y ≤ T s t Y) (φ : Δ →+ Γ) :
    Y.restrict φ ≤ T s t (Y.restrict φ) := by
  have weights : LeAlong φ (p^(t - 1) • Y.family) (p^(t - 1) • (Y.restrict φ).family) :=
    (restrict_le_iff.1 le_rfl).smul _
  exact (restrict_mono kept).trans (weights.leastSaturating.step _)

local notation "η" t:max => pencilFibre (p^(t - 1) • Y.family)
local notation "L" s:max t:max => step (η t) p^s

theorem step_pencil_mono (left : s' ≤ s) (right : t ≤ t') : L s t ≤ L s' t' :=
  step_le_step (pencilFibre_mono (by grw [right])) (rpow_le_rpow left)

theorem restrict_step_pencil_le : (L (s + 1) (t + 1)).restrict (shearHom (.id _)) ≤ L s t := by
  have frobenius : LeAlong (shearHom (.id _)) (η (t + 1)) ((p : ℝ≥0) • η t) := by
    simpa only [add_sub_right_comm, rpow_add_one, mul_smul] using pencilFibre_smul_leAlong
  grw [frobenius.step, rpow_add_one, step_smul (NeZero.ne _)]

theorem keepArc_le_im_step_pencil : T s t Y ≤ (L (s + 1) t).im :=
  calc T s t Y
    _ = step ((p : ℝ≥0) • leastSaturating (p^(t - 1) • Y.family)) (p * p^s) :=
      (step_smul (NeZero.ne _)).symm
    _ ≤ (η t).im.step p^(s + 1) := step_le_step smul_leastSaturating_le_im rpow_add_one.le
    _ = _ := step_restrict rpow_pos

theorem ker_step_pencil_le : (L s t).ker ≤ T s t Y ⊔ p ⋆ Y := by
  have kernel : (η t).ker ≤
      leastSaturating (p^(t - 1) • Y.family) ∔ (p * (p * p^(t - 1))) • family (p ⋆ Y) := by
    simpa [restrict, smul_joinAlong, mul_smul] using ker_pencilFibre_le (f := p^(t - 1) • Y.family)
  grw [ker_step_le rpow_pos, kernel, step_coneAdd_smul_le rpow_pos, keepArc]

theorem keepArc_inf_keepArc_le_sup :
    T s t Y ⊓ T s' t' Y ≤ T s' t Y ⊔ T (s + 1) t' Y ⊔ p ⋆ Y := by
  obtain le | left := le_total s' s
  · grw [← le_sup_left, ← le_sup_left, inf_le_left, le]
  obtain le | left' := le_total (s + 1) s'
  · grw [← le_sup_left, ← le_sup_right, inf_le_right, le]
  obtain le | right := le_total t' t
  · grw [← le_sup_left, ← le_sup_left, inf_le_right, le]
  obtain le | right' := le_total (t + 1) t'
  · grw [← le_sup_left, ← le_sup_right, inf_le_left, ← le, keepArc_add_one]
  have frobenius : (L (s' + 1) t').restrict (shearHom (.id _)) ≤ L s' t :=
    (restrict_mono (step_pencil_mono le_rfl right')).trans restrict_step_pencil_le
  calc T s t Y ⊓ T s' t' Y
    _ ≤ (L (s + 1) t).im ⊓ (L (s' + 1) t').im :=
      inf_le_inf keepArc_le_im_step_pencil keepArc_le_im_step_pencil
    _ ≤ (L s' t).ker ⊔ (L (s + 1) t').ker :=
      im_inf_im_le_ker_sup_ker (step_pencil_mono left' le_rfl) (step_pencil_mono le_rfl right)
        frobenius (step_pencil_mono (by grw [left]) le_rfl)
    _ ≤ (T s' t Y ⊔ p ⋆ Y) ⊔ (T (s + 1) t' Y ⊔ p ⋆ Y) :=
      sup_le_sup ker_step_pencil_le ker_step_pencil_le
    _ = _ := (sup_sup_distrib_right ..).symm

theorem keepArc_le_sup (s) : T r t Y ≤ T r s Y ⊔ T s t Y ⊔ p ⋆ Y := by
  have meet : T (s - 1) s Y ⊓ T r t Y ≤ T r s Y ⊔ T (s - 1 + 1) t Y ⊔ p ⋆ Y :=
    keepArc_inf_keepArc_le_sup
  simpa [keepArc_eq_self, keepArc_le] using meet

theorem keepArc_inf_keepArc_le (left : t < s') (right : t' < s + 1) :
    T s t Y ⊓ T s' t' Y ≤ p ⋆ Y := by
  grw [keepArc_inf_keepArc_le_sup, keepArc_eq_bot left, keepArc_eq_bot right, sup_idem, bot_sup_eq]

end ModP.Indicator
