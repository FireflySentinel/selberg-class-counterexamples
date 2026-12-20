module

public import Lib.ValuedLattice.RealFiltration.Rescale
public import New.Foundations.Place.IntegralStructure
public import New.Foundations.RankModule.Subquotient

@[expose] public section

open Filter Topology ValuedModule RankModule MetricLattice RealFiltration
open Subquotient (coe_le_coe coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlaceModule

variable {O K R k : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ]

section Level

variable {P : PlaceModule R} (n : ℕ) [NeZero n]

variable (P) in

noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨mem_hom_of_le_ball hX.2 le_rfl t, hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]

variable (O P) in

noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)

variable {n}

variable (P) in

noncomputable def quotientAction (ℓ : k →+* _) : P.symmetries →*
    ((P.ballInterval n).rankModule ℓ).Hom ((P.ballInterval n).rankModule ℓ) :=
  (P.ballInterval n).action ℓ P.symmetries.subtype fun g ι _ A mem => by
    simpa only [app_ball] using! g.1.isLax.monotone.mapsTo_Icc mem

variable (O P n ι) in

noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  .ofInt (m := -n) (n := 1)
    (s := fun k => ⟨P.ball (n - (-k).toNat : ℕ) ι,
      ball_antitone (by omega), ball_antitone (by omega)⟩)
    (fun _ _ _ => coe_le_coe.1 (ball_antitone (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))

theorem coe_step_adicFiltration (a : ℝ) :
    ((P.adicFiltration O ι n).step a).1 = P.ball (n - (-⌈a⌉).toNat : ℕ) ι := rfl

noncomputable def meanAdicJump (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, (j - n : ℝ)

theorem adicFiltration_eq_pow : P.adicFiltration O ι n =
    Filtration.pow (P.adicFiltration O Unit n) ι := by
  have lax : IsLax (M := (P.adicQuotient O n).toValuedModule) (algebraMap O R) (·.1) :=
    ⟨fun _ _ _ => (mem_hom_iff rfl).1⟩
  refine RealFiltration.ext fun a => Subtype.ext ?_
  calc _ = Sub.box fun _ : ι => ((P.adicFiltration O Unit n).step a).1 := by
        rw [coe_step_adicFiltration, ball_eq_box, coe_step_adicFiltration]
    _ = _ := (lax.map_box _).symm

variable (n) in

theorem map_step_adicFiltration_le {c : O} {e : ℕ}
    (mem : algebraMap O R c ∈ (P.ballInterval e).annihilator) [DecidableEq ι] (a : ℝ) :
    ((P.adicFiltration O ι n).step a).map (c • 1) ≤ (P.adicFiltration O ι n).step (a + e) := by
  let t := (c • 1 : Matrix ι ι O).mapAlgebraMap R
  have divisible : t ∈ (P.ball 0 ι).hom (P.ball e ι) := by
    refine (P.ballInterval e).mem_hom_of_map_eq_zero (A := ⊤) (B := ⊥) ?_
    simp [t, Matrix.smul_one_eq_diagonal, Ideal.Quotient.eq_zero_iff_mem.2 mem]
  have maps (s : ℤ) : t ∈ (P.ball (s + 0) ι).hom (P.ball (s + e) ι) := by
    rw [← twist_ball, ← twist_ball]
    exact (P.twist s).isLax.mem_hom t divisible
  let s : ℕ := n - (-⌈a⌉).toNat
  have deeper : P.ball (s + e) ι ≤ ((P.adicFiltration O ι n).step (a + e)).1 := by
    rw [coe_step_adicFiltration, Int.ceil_add_natCast]
    exact ball_antitone (by omega)
  exact Sub.map_le_iff_mem_hom.2 ((mem_hom_iff rfl).2 (Sub.hom_mono le_rfl deeper (maps s)))

theorem inner_indicator_adicFiltration (X : (P.adicQuotient O n).Sub ι) :
    ⟪indicator X, P.adicFiltration O ι n⟫ =
      -((n : ℝ)⁻¹ * ∑ k ∈ .range n, relVal X.1 (P.ball (n - k : ℕ) ι)) := by
  set Ξ := P.adicFiltration O ι n
  have ceil (a : ℝ) : Ξ.step ⌈a⌉ = Ξ.step a := Subtype.ext (by simp [Ξ, coe_step_adicFiltration])
  have bounds : Ξ ∈ Set.Icc (const (-n)) (const (0 : ℕ)) := ofInt_mem_Icc ..
  have step (k : ℕ) : (Ξ.step (-k)).1 = P.ball (n - k : ℕ) ι := by
    simp [Ξ, coe_step_adicFiltration, Int.ceil_neg]
  have total : ⟪indicator X, Ξ⟫ = -∑ k ∈ .range n, relVal X (Ξ.step (-k)) := by
    simp [inner_indicator_eq_sum ceil bounds, relVal]
  have length (k : ℕ) : relVal X.1 (P.ball (n - k : ℕ) ι) = n * relVal X (Ξ.step (-k)) :=
    step k ▸ Subquotient.relVal_coe X _
  simp [total, length, ← Finset.mul_sum, NeZero.ne]

theorem antitone_inner_indicator_adicFiltration :
    Antitone fun X : (P.adicQuotient O n).Sub ι => ⟪indicator X, P.adicFiltration O ι n⟫ :=
  fun X Y le => by
    simp only [inner_indicator_adicFiltration]
    gcongr
    exact relVal_mono (coe_le_coe.2 le) le_rfl

end Level

section Graded

variable {P : PlaceModule R} (ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator) (j : ℕ) (X : P.Sub ι)

noncomputable def leadingTerms : ((P.ballInterval 1).rankModule ℓ).Sub ι :=
  ⟨layer j 1 X, layer_mem_Icc ..⟩

variable (O ι) (n : ℕ+)

noncomputable def graded : MetricLatticeHom ((P.adicQuotient O n).Sub ι)
    (Rescaled (((P.ballInterval 1).rankModule ℓ).Sub (Σ _ : Fin n, ι)) n) :=
  let gr (A : (P.adicQuotient O n).Sub ι) := Sub.pi (.refl _) fun j : Fin n => leadingTerms ℓ j A.1
  have length (A) : dim (gr A) = n * dim A := by
    have term (j : ℕ) : val (layer j 1 A.1) =
        (1 : ℕ) * dim (leadingTerms ℓ j A.1) + val (P.ball (1 : ℕ) ι) :=
      Subquotient.val_coe (leadingTerms ℓ j A.1)
    have degree : val A.1 = n * dim A + val (P.ball n ι) := Subquotient.val_coe A
    simpa [gr, dim_pi, Finset.sum_range, Finset.sum_add_distrib, term, degree, val_ball] using
      sum_val_layer n A.2
  { toFun := gr
    monotone' _ _ le := Sub.pi_mono fun j =>
      coe_le_coe.1 ((isLax_layer j 1).monotone (coe_le_coe.2 le))
    val_map A := (div_eq_iff (by simp)).2 ((length A).trans (mul_comm ..))
    map_top' := show gr ⊤ = ⊤ from eq_of_le_of_val_le le_top (by simp [length, dim_top]) }

theorem map_graded_adicFiltration : (P.adicFiltration O ι n).map (graded O ι ℓ n) =
    rescale n (Filtration.pi (.refl _) fun j : Fin n => const (j - n)) := by
  refine RealFiltration.ext fun a => congrArg (Sub.pi _) (funext fun j => Subtype.ext ?_)
  let m : ℕ := n - (-⌈a⌉).toNat
  have jump : a ≤ j - n ↔ m ≤ j := by
    rw [← Int.cast_natCast j, ← Int.cast_natCast n, ← Int.cast_sub, ← Int.ceil_le]
    omega
  calc layer j 1 (P.ball m ι) = P.ball (min (max 0 (-j.1 + m)) 1) ι := layer_ball ..
    _ = P.ball (if m ≤ j then 0 else 1) ι := congrArg (P.ball · ι) (by omega)
    _ = _ := by
      simp only [step_const, jump]
      split_ifs <;> rfl

end Graded

namespace IntegralStructure

variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}

variable (n : ℕ) [NeZero n]

section Scalars

variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)

noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne] }

variable {L} in

theorem isEquivariant_reductionAlong {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) :
    (L.reductionAlong n above).IsEquivariant φ (P.quotientAction ℓ g) :=
  fun S => Subtype.ext (lattice_app equivariant S n)

variable (t : Matrix κ ι O) (S : M.Sub ι)

theorem coe_map_reductionAlong : (((L.reductionAlong n above).app S).map (t.map σ)).1 =
    (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) := coe_mapSup congr(t.map $above)

theorem mul_dist_map_eq_truncatedIndex : letI r := L.reductionAlong n above
    n * dist (r.app (S.map (t.mapAlgebraMap K))) ((r.app S).map (t.map σ)) =
      L.truncatedIndex t S n := by
  have lax := coe_le_coe.2 ((L.reductionAlong n above).map_app_le t S)
  rw [truncatedIndex, ← L.coe_map_reductionAlong n above, dist_comm]
  exact (Subquotient.dist_coe ..).symm.trans (dist_of_le lax)

end Scalars

noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl

theorem inner_indicator_map_reduction (t : Matrix κ ι O) (S : M.Sub ι) :
    ⟪indicator (((L.reduction n).app S).map t), P.adicFiltration O κ n⟫ =
      meanAdicJump n * dim (S.map (t.mapAlgebraMap K)) +
        (n : ℝ)⁻¹ * ∑ k ∈ .range n, L.truncatedIndex t S (n - k) := by
  let X := (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ)
  have image : (((L.reduction n).app S).map t).1 = X :=
    L.coe_map_reductionAlong (σ := .id O) n rfl ..
  have length (j : Fin n) : relVal X (P.ball (n - j : ℕ) κ) =
      -((j - n) * dim (S.map (t.mapAlgebraMap K)) + L.truncatedIndex t S (n - j)) := by
    rw [relVal_eq_val_sup_sub, (L.isRay S).mapSup_sup_ball _ isRay_ball (Nat.sub_le ..),
      ← Sub.conditions, conditions_lattice]
    push_cast [j.2.le]
    ring
  calc
    _ = -((n : ℝ)⁻¹ * ∑ j : Fin n, relVal X (P.ball (n - j : ℕ) κ)) := by
        rw [inner_indicator_adicFiltration, image, Finset.sum_range]
    _ = _ := by
        simp only [length, Finset.sum_neg_distrib, mul_neg, neg_neg, Finset.sum_add_distrib,
          ← Finset.sum_mul, mul_add, meanAdicJump, mul_assoc, Finset.sum_range]

theorem inner_map_adicFiltration (y : RealFiltration (M.Sub ι)) :
    ⟪y.map (L.reduction n).subspaceHom, P.adicFiltration O ι n⟫ = meanAdicJump n * y.mean := by
  classical
  have index (S k) : L.truncatedIndex (1 : Matrix ι ι O) S k = 0 := by
    simp [truncatedIndex, ((L.isRay S).mem_Icc k).1]
  have weight (S : M.Sub ι) : ⟪indicator ((L.reduction n).subspaceHom S),
      P.adicFiltration O ι n⟫ = meanAdicJump n * val S := by
    simpa [index] using! L.inner_indicator_map_reduction n (1 : Matrix ι ι O) S
  simp only [inner_eq_lovasz (y.map _), lovasz_map, weight, lovasz_const_mul, mean]

end IntegralStructure

end PlaceModule
