module

public import New.Foundations.RankModule.Continuity

@[expose] public section

open Filter Topology Set ValuedModule MetricLattice

namespace ValuedModule.Sub

variable {R ι κ ρ : Type} [CommRing R] [Fintype ι] [Fintype κ] [Fintype ρ] {M : ValuedModule R}
  (X : M.Sub κ) (u : Matrix ρ κ R) (D : M.Sub ρ)

noncomputable def conditions : ℝ := val (X.mapSup u D) - val D

theorem conditions_eq : X.conditions u D = val X - val (X.infComap u D) := by
  rw [conditions, sub_eq_sub_iff_add_eq_add, val_mapSup_add_val_infComap]

theorem infComap_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.infComap (p.fromRows u) (E.directSum D) = (X.infComap p E).infComap u D := by
  simp [Sub.ext_iff, Matrix.onTuples_fromRows, and_assoc]

theorem conditions_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.conditions (p.fromRows u) (E.directSum D) =
      X.conditions p E + (X.infComap p E).conditions u D := by
  simp only [conditions_eq, infComap_fromRows, sub_add_sub_cancel]

variable {X u D}

theorem mapSup_mapSup {B} (maps : u ∈ B.hom D) (Y : M.Sub ι) (t) :
    (Y.mapSup t B).mapSup u D = Y.mapSup (u * t) D := by
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [mapSup_le_iff]
  exact and_congr_left fun le => M.mem_mapSup.trans (and_iff_left (hom_mono le_rfl le maps))

theorem conditions_sub_mem_Icc {X'} (le : X ≤ X') :
    X'.conditions u D - X.conditions u D ∈ Icc 0 (val X' - val X) := by
  have images : val (X.mapSup u D) ≤ val (X'.mapSup u D) := val_mono (mapSup_mono le le_rfl)
  have solutions : val (X.infComap u D) ≤ val (X'.infComap u D) :=
    val_mono (infComap_mono le le_rfl)
  exact ⟨by simpa [conditions], by linarith [X.conditions_eq u D, X'.conditions_eq u D]⟩

end ValuedModule.Sub

structure PlaceModule (O : Type) [CommRing O] extends ValuedModule O where
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  base : toValuedModule.Sub Unit
  twist : AddChar ℤ (toValuedModule.Hom toValuedModule)
  twist_base_le : (twist 1).app base ≤ base
  val_base_pow : ∀ (s : ℤ) ι [Fintype ι],
    val (((twist s).app base).pow ι) = -(s * Fintype.card ι)

attribute [instance] PlaceModule.completeSpace

namespace PlaceModule

variable {O : Type} [CommRing O] (P : PlaceModule O) {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def ball (φ : ℤ) (ι : Type) [Fintype ι] : P.Sub ι := ((P.twist φ).app P.base).pow ι

variable {P} {φ : ℤ}

theorem twist_add (s t : ℤ) (S : P.Sub ι) :
    (P.twist (s + t)).app S = (P.twist s).app ((P.twist t).app S) := by
  rw [AddChar.map_add_eq_mul, Hom.mul_app]

theorem val_ball (φ : ℤ) : val (P.ball φ ι) = -(φ * Fintype.card ι) := P.val_base_pow φ ι

theorem twist_ball (s φ : ℤ) : (P.twist s).app (P.ball φ ι) = P.ball (s + φ) ι := by
  rw [ball, Reduction.app_pow, ← twist_add, ball]

theorem val_twist (s : ℤ) (S : P.Sub ι) : val ((P.twist s).app S) = val S - s * Fintype.card ι := by
  have shift : val ((P.twist s).app S) - val (P.ball s ι) = val S - val (P.ball 0 ι) := by
    simpa [twist_ball] using (P.twist s).val_sub S (P.ball 0 ι)
  simpa [val_ball, eq_sub_iff_add_eq] using shift

theorem ball_antitone : Antitone fun φ => P.ball φ ι := antitone_int_of_succ_le fun φ => by
  rw [ball, twist_add]
  exact Sub.box_mono fun _ => (P.twist φ).isLax.monotone P.twist_base_le

theorem ball_eq_box (φ : ℤ) : P.ball φ ι = Sub.box fun _ => P.ball φ Unit := by
  rw [ball, ball, Sub.pow_unit]

theorem ball_le_box {n : ℕ} {d : ι → ℕ} (le : ∀ i, d i ≤ n) :
    P.ball n ι ≤ .box fun i => P.ball (d i) Unit :=
  (ball_eq_box _).trans_le (Sub.box_mono fun i => ball_antitone (Nat.cast_le.2 (le i)))

theorem mem_hom_of_le_ball {X Y} (hX : X ≤ P.ball φ ι) (hY : P.ball φ κ ≤ Y) (g : Matrix κ ι O) :
    g ∈ X.hom Y :=
  Sub.hom_mono hX hY (Sub.mem_pow_hom_pow g _)

theorem sup_ball_mapSup (S : P.Sub ι) (g : Matrix κ ι O) {T : P.Sub κ} (le : P.ball φ κ ≤ T) :
    (S ⊔ P.ball φ ι).mapSup g T = S.mapSup g T := by
  classical simpa using Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl le g) S 1

theorem ball_inf_infComap (X : P.Sub ι) (g : Matrix κ ι O) (Y : P.Sub κ) (φ : ℤ) :
    (P.ball φ ι ⊓ X).infComap g (P.ball φ κ ⊓ Y) = P.ball φ ι ⊓ X.infComap g Y := by
  simp +contextual [Sub.ext_iff, iff_def, Sub.mem_hom.1 (mem_hom_of_le_ball le_rfl le_rfl g)]

theorem ball_le_infComap (t : Matrix κ ι O) {X Y} (hX : P.ball φ ι ≤ X) (hY : P.ball φ κ ≤ Y) :
    P.ball φ ι ≤ X.infComap t Y :=
  Sub.le_infComap_iff.2 ⟨hX, mem_hom_of_le_ball le_rfl hY t⟩

theorem val_ball_inf_twist (X : P.Sub ι) (s : ℤ) :
    val (P.ball 0 ι ⊓ (P.twist (-s)).app X) = val X - val (X ⊔ P.ball s ι) := by
  have meet : P.ball 0 ι ⊓ (P.twist (-s)).app X = (P.twist (-s)).app (X ⊓ P.ball s ι) := by
    rw [Hom.app_inf, twist_ball, neg_add_cancel, inf_comm]
  have modular := val_sup_add_val_inf X (P.ball s ι)
  rw [val_ball] at modular
  rw [meet, val_twist, Int.cast_neg]
  linarith

section Layer

variable (s n : ℕ) (X : P.Sub ι)

noncomputable def layer : P.Sub ι := P.ball 0 ι ⊓ (P.twist (-s)).app X ⊔ P.ball n ι

theorem layer_eq : layer s n X = P.ball 0 ι ⊓ (P.twist (-s)).app (X ⊔ P.ball (s + n : ℕ) ι) := by
  simp [layer, Hom.app_sup, twist_ball, inf_sup_assoc_of_le _ (ball_antitone n.cast_nonneg)]

theorem layer_ball (φ : ℤ) : layer s n (P.ball φ ι) = P.ball (min (max 0 (-s + φ)) n) ι := by
  simp [layer, twist_ball, ← ball_antitone.map_inf, ← ball_antitone.map_sup]

theorem layer_mem_Icc : layer s n X ∈ Icc (P.ball n ι) (P.ball 0 ι) :=
  ⟨le_sup_right, (layer_eq ..).trans_le inf_le_left⟩

theorem isLax_layer : IsLax (.id O) (layer (P := P) s n) := .of_le_infComap fun X t Y => by
  rw [layer, Hom.app_infComap, ← ball_inf_infComap]
  exact sup_le (Sub.infComap_mono le_sup_left le_sup_left)
    (ball_le_infComap _ le_sup_right le_sup_right)

@[fun_prop] theorem continuous_layer : Continuous (layer s n : P.Sub ι → _) :=
  (continuous_const.inf (P.twist _).continuous_app).sup continuous_const

theorem val_layer : val (layer s n X) = val (X ⊔ P.ball (s + n : ℕ) ι) - val (X ⊔ P.ball s ι) := by
  rw [layer_eq, val_ball_inf_twist, sup_assoc, sup_of_le_right (ball_antitone (by simp))]

variable {X} in

theorem sum_val_layer (mem : X ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∑ j ∈ .range n, val (layer j 1 X) = val X := by
  simp only [val_layer, Finset.sum_range_sub fun j : ℕ => val (X ⊔ P.ball j ι)]
  simp [sup_of_le_left mem.1, sup_of_le_right mem.2, val_ball]

variable {s n} in

theorem layer_layer {m} (le : s + n ≤ m) (k : ℕ) : layer s n (layer k m X) = layer (k + s) n X :=
  calc _ = P.ball 0 ι ⊓ (P.twist (-s)).app (layer k (s + n) X) := by
        rw [layer_eq, layer, sup_assoc, sup_of_le_right (ball_antitone (by omega)), layer]
    _ = P.ball 0 ι ⊓ P.ball (-s) ι ⊓
          (P.twist (-(k + s : ℕ))).app (X ⊔ P.ball (k + s + n : ℕ) ι) := by
        simp [layer_eq, Hom.app_inf, twist_ball, ← twist_add, inf_assoc, add_assoc]
    _ = _ := by rw [inf_of_le_left (ball_antitone (by simp)), layer_eq]

end Layer

variable (P) in

def symmetries : Submonoid (P.toValuedModule.Hom P.toValuedModule) where
  carrier := {g | g.app P.base = P.base ∧ ∀ s, Commute g (P.twist s)}
  one_mem' := ⟨rfl, fun _ => .one_left _⟩
  mul_mem' hg hg' := ⟨by rw [Hom.mul_app, hg'.1, hg.1], fun s => (hg.2 s).mul_left (hg'.2 s)⟩

variable (g : P.symmetries)

theorem app_twist (s : ℤ) (S : P.Sub ι) :
    g.1.app ((P.twist s).app S) = (P.twist s).app (g.1.app S) :=
  have ⟨_, commutes⟩ := g.2
  congr($(commutes s).app S)

theorem app_ball (φ : ℤ) : g.1.app (P.ball φ ι) = P.ball φ ι := by
  have ⟨fixes, _⟩ := g.2
  rw [ball, Reduction.app_pow, app_twist, fixes]

theorem app_layer (s n : ℕ) (S : P.Sub ι) : g.1.app (layer s n S) = layer s n (g.1.app S) := by
  simp only [layer, Hom.app_sup, Hom.app_inf, app_ball, app_twist]

theorem val_app (S : P.Sub ι) : val (g.1.app S) = val S := by
  simpa [app_ball] using g.1.val_sub S (P.ball 0 ι)

end PlaceModule
