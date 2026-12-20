module

public import Lib.LinearAlgebra.Rank.Sylvester
public import New.Foundations.RankModule.Completion

@[expose] public section

open Matrix MetricLattice

variable {R T : Type} [CommRing R] {ι κ μ : Type}

theorem Matrix.mulVec_surjective_fromBlocks_zero₂₁ {κ' ι'} [Fintype ι] [Fintype ι']
    {v : Matrix κ ι R} {u}
    {v' : Matrix κ' ι' R} (h : v.mulVec.Surjective) (h' : v'.mulVec.Surjective) :
    (fromBlocks v u 0 v').mulVec.Surjective := by
  refine Sum.forall_fun_iff_forall_elim.2 fun y y' => ?_
  obtain ⟨x', rfl⟩ := h' y'
  obtain ⟨x, eq⟩ := h (y - u *ᵥ x')
  exact ⟨Sum.elim x x', by simp [fromBlocks_mulVec, eq]⟩

theorem Matrix.mulVec_surjective_map {R' : Type} [CommRing R'] (τ : R →+* R') [Fintype ι]
    [Fintype κ] {v : Matrix κ ι R} (onto : v.mulVec.Surjective) : (v.map τ).mulVec.Surjective := by
  classical
  simp only [mulVec_surjective_iff_exists_right_inverse] at *
  exact onto.imp' (·.map τ) fun _ eq => by simp [← Matrix.map_mul, eq]

attribute [-simp] mulVec_mulVec
attribute [local simp ←] mulVec_mulVec
attribute [local simp] fromBlocks_mulVec Sum.elim_eq_zero_iff

namespace ValuedModule

namespace PPFormula

variable {w : PPFormula R T ι} {w' : PPFormula R T κ} {w'' : PPFormula R T μ}

variable [Fintype ι] [Preorder T] [Fintype κ]

def hom (w : PPFormula R T ι) (w' : PPFormula R T κ) : Submodule R (Matrix κ ι R) where
  carrier := {t | ∃ θ : Matrix w'.Var w.Var R, θ.RespectsLabels w.label w'.label ∧
    ∀ x, w.eqn *ᵥ x = 0 → w'.eqn *ᵥ θ *ᵥ x = 0 ∧ w'.out *ᵥ θ *ᵥ x = t *ᵥ w.out *ᵥ x}
  zero_mem' := ⟨0, by simp [RespectsLabels]⟩
  add_mem' := fun ⟨θ, hθ, h⟩ ⟨θ', hθ', h'⟩ =>
    ⟨θ + θ', by grind [RespectsLabels, Matrix.add_apply],
      by simp +contextual [add_mulVec, mulVec_add, h, h']⟩
  smul_mem' c _ := fun ⟨θ, hθ, h⟩ => ⟨c • θ, fun k i ne => hθ k i (right_ne_zero_of_mul ne),
    by simp +contextual [smul_mulVec, mulVec_smul, h]⟩

theorem mul_mem_hom {s : Matrix μ κ R} {t} : s ∈ w'.hom w'' → t ∈ w.hom w' → s * t ∈ w.hom w'' := by
  intro ⟨θ', hθ', h'⟩ ⟨θ, hθ, h⟩
  exact ⟨θ' * θ, hθ'.mul hθ, by simp +contextual [*]⟩

theorem mem_mapSup_hom {s : Matrix μ κ R} {t} :
    s ∈ (w.mapSup t w').hom w'' ↔ s * t ∈ w.hom w'' ∧ s ∈ w'.hom w'' := by
  constructor
  · intro ⟨Θ, hΘ, solves⟩
    obtain ⟨θ, θ', rfl⟩ : ∃ θ θ', fromCols θ θ' = Θ := ⟨_, _, fromCols_toCols Θ⟩
    exact ⟨⟨θ, (hΘ · <| .inl ·), fun x => by simpa using solves (Sum.elim x 0)⟩,
      ⟨θ', (hΘ · <| .inr ·), fun x' => by simpa using solves (Sum.elim 0 x')⟩⟩
  · intro ⟨⟨θ, hθ, left⟩, ⟨θ', hθ', right⟩⟩
    refine ⟨fromCols θ θ', fun j => Sum.rec (hθ j) (hθ' j), ?_⟩
    suffices ∀ x x', w.eqn *ᵥ x = 0 → w'.eqn *ᵥ x' = 0 → w''.eqn *ᵥ (θ *ᵥ x + θ' *ᵥ x') = 0 ∧
        w''.out *ᵥ (θ *ᵥ x + θ' *ᵥ x') = s *ᵥ (t *ᵥ w.out *ᵥ x + w'.out *ᵥ x') by
      simpa [Sum.forall_fun_iff_forall_elim]
    simp +contextual [mulVec_add, left, right]

theorem mem_hom_infComap [Fintype μ] {s : Matrix ι μ R} {t} :
    s ∈ w''.hom (w.infComap t w') ↔ s ∈ w''.hom w ∧ t * s ∈ w''.hom w' := by
  classical
  constructor
  ·
    have left : 1 ∈ (w.infComap t w').hom w :=
      ⟨fromCols 1 0, by simp +contextual [RespectsLabels, Matrix.one_apply], by simp +contextual⟩
    have right : -t ∈ (w.infComap t w').hom w' :=
      ⟨fromCols 0 1, by simp +contextual [RespectsLabels, Matrix.one_apply],
        by simp +contextual [neg_mulVec, add_eq_zero_iff_eq_neg']⟩
    exact fun hs => ⟨by simpa using mul_mem_hom left hs, by simpa using mul_mem_hom right hs⟩
  ·
    intro ⟨⟨θ, hθ, left⟩, hts⟩
    obtain ⟨θ', hθ', right⟩ : -(t * s) ∈ w''.hom w' := neg_mem hts
    exact ⟨fromRows θ θ', Sum.rec hθ hθ', by simp +contextual [neg_mulVec, left, right]⟩

end PPFormula

open PPFormula

variable [Preorder T]

variable (R T) in

structure LogVolume where
  vol : ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ
  mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] (l : Matrix κ' κ R)
    {v : Matrix κ ι R} (θ : Matrix ι ι' R) {a a'}, θ.RespectsLabels a' a →
    Fintype.card κ' = Fintype.card κ → v.mulVec.Surjective → (l * v * θ).mulVec.Surjective →
    vol (l * v * θ) a' ≤ vol v a
  add_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R} u
    {v' : Matrix κ' ι' R} a a', v.mulVec.Surjective → v'.mulVec.Surjective →
    vol v a + vol v' a' ≤ vol (fromBlocks v u 0 v') (Sum.elim a a')
  fromBlocks_eq : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} a a', vol (fromBlocks v 0 0 v') (Sum.elim a a') = vol v a + vol v' a'

instance : CoeFun (LogVolume R T) fun _ =>
    ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ := ⟨LogVolume.vol⟩

def PPFormula.logVolume (vol : LogVolume R T) [Fintype ι] (w : PPFormula R T ι) : ℝ :=
  vol w.rows w.label - vol w.eqn w.label

namespace LogVolume

variable [Fintype ι] [Fintype κ] (vol : LogVolume R T)

theorem vol_le_of_ker_mul_le_ker {κ' ι'} [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} (θ : Matrix ι ι' R) {a a'} (respects : θ.RespectsLabels a' a)
    (hv : (v * θ).mulVec.Surjective) (hv' : v'.mulVec.Surjective)
    (ker : ∀ x, v *ᵥ θ *ᵥ x = 0 → v' *ᵥ x = 0)
    (card : Fintype.card κ' = Fintype.card κ := by simp; ring) :
    vol v' a' ≤ vol v a := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have factor : v' * u * v * θ = v' := ext_iff_mulVec.2 fun x => by
    have inverse (y) : v *ᵥ θ *ᵥ u *ᵥ y = y := by simpa using congr($hu *ᵥ y)
    simpa [mulVec_sub, sub_eq_zero, inverse] using ker (u *ᵥ v *ᵥ θ *ᵥ x - x)
  have onto : v.mulVec.Surjective := fun y => (hv y).imp' θ.mulVec (by simp)
  simpa only [factor] using vol.mul_mul_le (v' * u) θ respects card onto (by rwa [factor])

theorem eq_of_ker {κ'} [Fintype κ'] {v : Matrix κ ι R} {v' : Matrix κ' ι R} (a)
    (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) (ker : ∀ x, v *ᵥ x = 0 ↔ v' *ᵥ x = 0)
    (card : Fintype.card κ = Fintype.card κ' := by simp; ring) : vol v a = vol v' a := by
  classical
  exact (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv (by simp [ker]) card).antisymm
    (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv' (by simp [ker]) card.symm)

theorem of_isEmpty {_ : Fintype μ} [IsEmpty μ] (v : Matrix μ ι R) (a) : vol v a = 0 := by
  have same : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a := by
    apply le_antisymm <;> exact vol.vol_le_of_ker_mul_le_ker (θ := 0)
      (respects := by simp [RespectsLabels]) (Function.surjective_to_subsingleton _)
      (Function.surjective_to_subsingleton _) (ker := by simp [funext_iff]) (card := by simp)
  have double : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a + vol v a := vol.fromBlocks_eq a a
  linarith

theorem logVolume_of_isEmpty (w : PPFormula R T ι) [IsEmpty w.Eqn] :
    w.logVolume vol = vol w.out w.label := by
  rw [logVolume, vol.of_isEmpty w.eqn, sub_zero]
  exact vol.eq_of_ker _ w.onto (Sum.inr_injective.surjective_comp_right.comp w.onto)
    (by simp [funext_iff]) (by simp)

theorem logVolume_le_logVolume_of_one_mem_hom [DecidableEq ι] {w w' : PPFormula R T ι}
    (le : 1 ∈ w.hom w') : w.logVolume vol ≤ w'.logVolume vol := by
  classical
  obtain ⟨θ, hθ, solves⟩ := le
  let labels := Sum.elim w.label w'.label
  let triangular := fromBlocks w.rows (fromRows 0 w'.out) 0 w'.eqn
  let diagonal := fromBlocks w.eqn 0 0 w'.rows
  let Q : Matrix (w.Var ⊕ w'.Var) (w.Var ⊕ w'.Var) R := fromBlocks 1 0 θ 1
  have respects : Q.RespectsLabels labels labels := by
    simpa +contextual [Q, labels, RespectsLabels, Matrix.one_apply] using hθ
  have onto : (diagonal * Q).mulVec.Surjective := by
    simpa only [Function.comp_def, mulVec_mulVec] using
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_eqn w'.onto).comp
        (mulVec_surjective_iff_isUnit.2 (by simp [Q] : IsUnit Q))
  have ker : ∀ x, diagonal *ᵥ Q *ᵥ x = 0 → triangular *ᵥ x = 0 := by
    simp +contextual [diagonal, Q, triangular, mulVec_add, solves, ← Sum.elim_add_add]
  refine sub_le_sub_iff.2 ?_
  calc vol w.rows w.label + vol w'.eqn w'.label ≤ vol triangular labels :=
        vol.add_le _ _ _ w.onto surjective_eqn
    _ ≤ vol diagonal labels := vol.vol_le_of_ker_mul_le_ker Q respects onto
      (mulVec_surjective_fromBlocks_zero₂₁ w.onto surjective_eqn) ker
    _ = vol w'.rows w'.label + vol w.eqn w.label := (vol.fromBlocks_eq ..).trans (add_comm ..)

theorem logVolume_mapSup_add_logVolume_infComap (w : PPFormula R T ι) (t : Matrix κ ι R)
    (w' : PPFormula R T κ) : (w.mapSup t w').logVolume vol + (w.infComap t w').logVolume vol =
      w.logVolume vol + w'.logVolume vol := by
  have same_rows (a) : vol (w.infComap t w').rows a = vol (fromBlocks w.rows 0 0 w'.rows) a :=
    vol.eq_of_ker a (onto _) (mulVec_surjective_fromBlocks_zero₂₁ w.onto w'.onto)
      (by simp +contextual [fromCols_mulVec, and_comm, iff_def])
  simp only [logVolume, same_rows, vol.fromBlocks_eq]
  ring

variable [Nonempty T]

abbrev premodule : Premodule R where
  Obj ι _ := PPFormula R T ι
  hom := hom
  mapSup w t w' := w.mapSup t w'
  infComap w t w' := w.infComap t w'
  val := logVolume vol
  nonempty ι _ := by classical exact ⟨box (Classical.arbitrary _)⟩
  one_mem _ := by classical exact ⟨1, .one fun _ => le_rfl, by simp⟩
  mul_mem := mul_mem_hom
  mem_mapSup := mem_mapSup_hom
  mem_infComap := mem_hom_infComap
  val_mono := vol.logVolume_le_logVolume_of_one_mem_hom
  modular := vol.logVolume_mapSup_add_logVolume_infComap

open Premodule (toSub mem_toSub_hom toSub_mapSup toSub_infComap val_toSub)

local notation "φ" => toSub (premodule vol)

noncomputable def lattice (a : T) : vol.premodule.completion.Sub Unit := φ (box fun _ => a)

theorem mem_toSub_box_hom [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {a b}
    (ht : t.RespectsLabels a b) : t ∈ (φ (box a)).hom (φ (box b)) :=
  mem_toSub_hom ⟨t, ht, by simp⟩

theorem lattice_mono : Monotone vol.lattice := fun _ _ le =>
  Sub.one_mem_hom_iff_le.1 (vol.mem_toSub_box_hom (.one fun _ => le))

variable [DecidableEq κ] (b : κ → T)

theorem toSub_box : φ (box b) = Sub.box fun j => vol.lattice (b j) :=
  Sub.eq_pi_iff.2 fun j =>
    ⟨vol.mem_toSub_box_hom fun k _ => RespectsLabels.one le_rfl k j,
      vol.mem_toSub_box_hom (by simp +contextual [RespectsLabels, selectionMatrix])⟩

theorem val_box : val (Sub.box fun j => vol.lattice (b j)) = vol (1 : Matrix κ κ R) b := by
  rw [← toSub_box, val_toSub]
  exact vol.logVolume_of_isEmpty (box b)

theorem val_mapSup_box (v : Matrix κ ι R) (a : ι → T) :
    val ((Sub.box fun i => vol.lattice (a i)).mapSup v (.box fun j => vol.lattice (b j))) =
      vol (v.fromCols 1) (Sum.elim a b) := by
  classical
  rw [← toSub_box, ← toSub_box, ← toSub_mapSup, val_toSub]
  simpa using! vol.logVolume_of_isEmpty ((box a).mapSup v (box b))

theorem exists_action {G : Type} [Monoid G] [MulAction G T] (d : G → ℝ)
    (invariant : ∀ (g : G) {κ ι} [Fintype κ] [Fintype ι] {v : Matrix κ ι R}, v.mulVec.Surjective →
      ∀ a, vol v ((g • ·) ∘ a) = vol v a + Fintype.card κ * d g) :
    ∃ c : G →* Hom _ _, ∀ g a, (c g).app (vol.lattice a) = vol.lattice (g • a) := by
  classical
  let ψ (g : G) {ι : Type} [Fintype ι] (w : PPFormula R T ι) := φ (w.relabel (g • ·))
  have shift (g) {ι : Type} [Fintype ι] (w : PPFormula R T ι) :
      val (ψ g w) = val (φ w) + Fintype.card ι * d g := by
    rw [val_toSub, val_toSub]
    show vol w.rows ((g • ·) ∘ w.label) - vol w.eqn ((g • ·) ∘ w.label) = w.logVolume vol + _
    rw [invariant g w.onto, invariant g surjective_eqn, logVolume, Fintype.card_sum,
      Nat.cast_add]
    ring
  have commutes (g) {ι κ : Type} [Fintype ι] [Fintype κ] (w : PPFormula R T ι) (t w') :
      ψ g (w.infComap (κ := κ) t w') = (ψ g w).infComap t (ψ g w') := by
    simp only [ψ, ← toSub_infComap, relabel, Sum.comp_elim]
  have dense (ι) [Fintype ι] := vol.premodule.denseRange_toSub ι
  choose r exact agree using fun g => exists_extension_of_denseRange (ψ := ψ g) (.id R) dense
    (fun _ _ _ => toSub_infComap ..) (commutes g) (by simp [shift])
  let M := vol.premodule.completion
  have ext {c c' : M.Hom M} (eq : ∀ ι [Fintype ι] w, c.app (φ w : M.Sub ι) = c'.app (φ w)) :
      c = c' :=
    Hom.ext fun ι _ S => (dense ι).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) (eq ι)
  let c : G →* M.Hom M :=
    { toFun g := ⟨r g, exact g⟩
      map_one' := ext fun _ _ w => by simpa only [ψ, one_smul] using! agree 1 w
      map_mul' g g' := ext fun _ _ w => by
        simp only [Hom.mul_app, agree, ψ, mul_smul]
        rfl }
  exact ⟨c, fun g a => agree g _⟩

end LogVolume

end ValuedModule
