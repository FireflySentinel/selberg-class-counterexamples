module

public import New.ModP.Plane.Inequality
public import Lib.Compat
public import Lib.Polynomial.ProjectiveLine.PrimeFieldPoint

@[expose] public section

open Function ParabolicBundle RankModule RealFiltration CatZeroCone ModP Plane
  Polynomial OnePoint Fintype MetricLattice
open scoped NNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι : Type} [Fintype ι]

local notation "K" => 𝔽̄_[p]

section AtInfinity

variable {J I : Type} [Fintype J] [Fintype I] {μ : J ⊕ I ↪ OnePoint 𝔽̄_[p]} (c : I → 𝔽̄_[p])

private noncomputable abbrev gridLine : J ⊕ Fin 2 × I → Line K :=
  Sum.map (fun _ => ∞) (.map ![0, 1] c)

private noncomputable abbrev gridSlope : Fin 2 ↪ OnePoint K := ⟨![(0 : K), (1 : K)], by simp⟩

variable (J) in

private noncomputable abbrev crossingPencil (a b : I) : Pencil (gridLine (J := J) c) where
  centre := .some (↑(c a - c b), c a)
  line i := .inr (i, ![a, b] i)
  direction := gridSlope
  through_eq := by simp [Point.through, linearFormThrough]

variable {c} (nodes : ∀ v, μ v = v.elim (fun _ => ∞) (c ·))

private noncomputable abbrev parallelPencil (i : Fin 2) : Pencil (gridLine (J := J) c) where
  centre := .some (∞, ![0, 1] i)
  line := Sum.map id (i, ·)
  direction := μ
  through_eq := by simp [Point.through, linearFormThrough, nodes]

private noncomputable abbrev gridCrossings : Crossings (gridLine (J := J) c) where
  pencil := Sum.elim (parallelPencil nodes) (uncurry (crossingPencil J c))
  injective_centre := by
    have injective : Injective c := fun a b eq => Sum.inr.inj (μ.injective (by simp [nodes, eq]))
    simp [Injective, ← injective.eq_iff]
    grind
  meets := by simp +instances [Pairwise]

variable (w : J → M.Filtration) (x x' : I → M.Filtration)

local notation "f" y:max => LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w y)) ∞

private abbrev gridWeight : J ⊕ Fin 2 × I → M.Filtration :=
  Sum.elim w fun l => ![x, x'] l.1 l.2

local notation "z" => gridWeight w x x'

private theorem hnFiltration_parallelPencil (i : Fin 2) :
    (parallelPencil nodes i).hnFiltration z = hnFiltration μ (Sum.elim w (![x, x'] i)) :=
  congrArg (hnFiltration μ) Sum.elim_comp_map

private theorem chernNumber_gridCrossings : (gridCrossings nodes).chernNumber z =
    ‖f x‖ ^ 2 + ‖f x'‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2 := by
  have lines : ∑ l, ‖z l‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 + (∑ a, ‖x a‖ ^ 2 + ∑ a, ‖x' a‖ ^ 2) := by
    simp [sum_prod_type]
  have parallel (i) : (parallelPencil nodes i).excess z =
      ‖f (![x, x'] i)‖ ^ 2 - (∑ j, ‖w j‖ ^ 2 + ∑ a, ‖![x, x'] i a‖ ^ 2) := by
    rw [Pencil.excess, hnFiltration_parallelPencil, norm_fibre_hnFiltration]
    simp
  have crossing (a b) : (crossingPencil J c a b).excess z = 2 * ⟪x a, x' b⟫ := calc
    _ = ‖x a ∔ x' b‖ ^ 2 - (‖x a‖ ^ 2 + ‖x' b‖ ^ 2) := by
      simp [Pencil.excess, Pencil.hnFiltration, hnFiltration_fin_two,
        LimitBundleFiltration.norm_const]
    _ = _ := by rw [norm_coneAdd_sq, add_sub_cancel_left]
  simp [Crossings.chernNumber, lines, parallel, crossing, sum_prod_type, ← Finset.mul_sum]
  ring

include nodes in

private theorem norm_fibre_hnFiltration_sq_superadditive_at_infty :
    letI bound := ‖f x‖ ^ 2 + ‖f x'‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2
    letI x'' (a : I) := x a ∔ x' a
    bound ≤ ‖f x''‖ ^ 2 ∧ (IsEmpty J →
      ‖f x''‖ ^ 2 ≤ bound ∨ ‖f x ∔ f x'‖ ^ 2 ≤ bound → f x'' = f x ∔ f x') := by
  let C := gridCrossings nodes
  rw [← chernNumber_gridCrossings nodes]
  let origin (j : J) : Pencil (gridLine c) :=
    { centre := ∞, line := fun _ => .inl j, direction := .punit ∞, through_eq _ := rfl }
  let L : Transversal (gridLine c) (.some 0) :=
    { height := μ
      pencil := Sum.elim origin fun a => crossingPencil J c a a
      notMem_range := by simp
      centre_eq := by simp [origin, nodes]
      cover := by simp +instances [origin] }
  have sums : L.hnFiltration z = hnFiltration μ (Sum.elim w fun a => x a ∔ x' a) := by
    refine congrArg (hnFiltration μ) (funext ?_)
    rintro (j | a)
    ·
      simp +instances [L, origin, Pencil.hnFiltration, hnFiltration_punit]
    ·
      simp +instances [L, Pencil.hnFiltration, hnFiltration_fin_two]
  refine ⟨by grw [C.chernNumber_le z L, sums, norm_fibre_hnFiltration], fun empty => ?_⟩
  let L' : Transversal (gridLine c) ∞ :=
    { height := gridSlope
      pencil := parallelPencil nodes
      notMem_range := by simp
      centre_eq := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
      cover := by simp +instances }
  have parallels : (L'.hnFiltration z).fibre ∞ = f x ∔ f x' := by
    simp +instances [L', Transversal.hnFiltration, hnFiltration_fin_two,
      hnFiltration_parallelPencil]
  let g := (L.hnFiltration z).fibre ∞
  let g' := (L'.hnFiltration z).fibre ∞
  have off : ∞ ∉ Set.range μ := by simp [nodes]
  have off' : ∞ ∉ Set.range (gridSlope (p := p)) := by simp
  have free : ‖g‖ ^ 2 ≤ C.chernNumber z ∨ ‖g'‖ ^ 2 ≤ C.chernNumber z → g = g' := by
    rintro (on_zero | on_infty)
    · exact C.fibre_hnFiltration_eq_of_norm_sq_le_chernNumber z L L' rfl off off' on_zero
    · exact (C.fibre_hnFiltration_eq_of_norm_sq_le_chernNumber z L' L
        Sym2.eq_swap off' off on_infty).symm
  simpa only [g, g', sums, parallels] using free

end AtInfinity

section Grid

variable {ν : ι ↪ OnePoint 𝔽̄_[p]} {s : OnePoint 𝔽̄_[p]} (x x' : ι → M.Filtration)

local notation "h" z:max t:max => LimitBundleFiltration.fibre (hnFiltration ν z) t

open Classical in
variable (ν s) in

private theorem exists_fibre_hnFiltration_eq_at_infty :
    ∃ (ν' : {v // ν v = s} ⊕ {v // ν v ≠ s} ↪ OnePoint K) (c : _ → K),
      (∀ v, ν' v = v.elim (fun _ => ∞) (c ·)) ∧
      ∀ z : ι → M.Filtration,
        h z s = (hnFiltration ν' (Sum.elim (z ·) (z ·))).fibre ∞ := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 2) K, γ • ∞ = s := ⟨_, (exists_mem_SL2 K s).choose_spec⟩
  let e := Equiv.sumCompl (ν · = γ • ∞)
  let ν' := γ⁻¹ • e.toEmbedding.trans ν
  have infty (v) : ν' v = ∞ ↔ ν (e v) = γ • ∞ := inv_smul_eq_iff (g := γ)
  have finite (a : {v // ν v ≠ γ • ∞}) : ∃ c : K, ↑c = ν' (.inr a) :=
    ne_infty_iff_exists.1 ((infty (.inr a)).not.2 a.2)
  choose c nodes using finite
  refine ⟨ν', c, ?_, fun z => ?_⟩
  · rintro (j | a)
    · exact (infty _).2 j.2
    · exact (nodes a).symm
  ·
    rw [← fibre_hnFiltration_mobius_equiv ν z ∞ γ e (ν' := ν') (by simp [ν'])]
    congr! with (_ | _)

open Classical in

theorem ParabolicBundle.norm_fibre_hnFiltration_sq_superadditive (x'' : ι → M.Filtration)
    (common : ∀ v, ν v = s → x' v = x v ∧ x'' v = x v) (sum : ∀ v, ν v ≠ s → x'' v = x v ∔ x' v) :
    letI bound := ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 +
      2 * ∑ a with ν a ≠ s, ∑ b with ν b ≠ s, ⟪x a, x' b⟫ - ∑ j with ν j = s, ‖x j‖ ^ 2
    bound ≤ ‖h x'' s‖ ^ 2 ∧ (s ∉ Set.range ν →
      ‖h x'' s‖ ^ 2 ≤ bound ∨ ‖h x s ∔ h x' s‖ ^ 2 ≤ bound → h x'' s = h x s ∔ h x' s) := by
  let J := {v // ν v = s}
  let I := {v // ν v ≠ s}
  obtain ⟨μ, c, nodes, moved⟩ := exists_fibre_hnFiltration_eq_at_infty (M := M) ν s
  have at_s (j : J) : x' j = x j ∧ x'' j = x j := common j j.2
  have off_s (a : I) : x'' a = x a ∔ x' a := sum a a.2
  simp only [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, moved, at_s, off_s]
  obtain ⟨le, equality⟩ := norm_fibre_hnFiltration_sq_superadditive_at_infty nodes
    (fun j : J => x j) (fun a : I => x a) fun a : I => x' a
  exact ⟨le, fun unmarked => equality ⟨fun j => unmarked ⟨j, j.2⟩⟩⟩

local notation "x''" => fun a => x a ∔ x' a

theorem ParabolicBundle.norm_fibre_hnFiltration_sq_superadditive_of_notMem (off : s ∉ Set.range ν) :
    letI bound := ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫
    bound ≤ ‖h x'' s‖ ^ 2 ∧
      (‖h x'' s‖ ^ 2 ≤ bound ∨ ⟪h x s, h x' s⟫ ≤ ∑ a, ∑ b, ⟪x a, x' b⟫ →
        h x'' s = h x s ∔ h x' s) := by
  have ne (v) : ν v ≠ s := fun eq => off ⟨v, eq⟩
  simpa [ne, norm_coneAdd_sq] using norm_fibre_hnFiltration_sq_superadditive (ν := ν) (s := s)
    x x' x'' (by simp [ne]) fun _ _ => rfl

theorem ParabolicBundle.fibre_hnFiltration_coneAdd_of_inner_eq_zero
    (weights : ∀ a b, ⟪x a, x' b⟫ = 0) (fibres : ∀ t, ⟪h x t, h x' t⟫ = 0) :
    h x'' s = h x s ∔ h x' s := by
  obtain ⟨t, off⟩ := (Set.finite_range ν).exists_notMem
  have additive : h x'' t = h x t ∔ h x' t :=
    (norm_fibre_hnFiltration_sq_superadditive_of_notMem x x' off).2
      (.inr (by simp [weights, fibres]))
  have pythagoras : ‖h x'' s‖ ^ 2 = ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 := by
    simpa [← additive, norm_fibre_hnFiltration, fibres] using norm_coneAdd_sq (h x t) (h x' t)
  have test (y y' : ι → M.Filtration) :
      ‖h y s‖ ^ 2 + ∑ b, ∑ a, ⟪y a, y' b⟫ ≤ ⟪h (fun a => y a ∔ y' a) s, h y s⟫ := by
    refine .trans ?_ (inner_hnFiltration_le_inner_fibre ..)
    have gradient := isGradientOn_hnFiltration ν y
    grw [norm_fibre_hnFiltration, sum_inner_le_inner_hnFiltration ν, gradient.norm_sq_le,
      parabolicDegree_add_sum_inner_le _ _ gradient.mem, inner_comm]
  have first : ‖h x s‖ ^ 2 ≤ ⟪h x'' s, h x s⟫ := by simpa [weights] using test x x'
  have second : ‖h x' s‖ ^ 2 ≤ ⟪h x'' s, h x' s⟫ := by
    simpa [coneAdd_comm, inner_comm (x' _), weights] using test x' x
  exact eq_coneAdd_of_norm_sq_add_le_inner (by linarith [fibres s])

end Grid

namespace ModP

variable (p) in

theorem exists_pow_eq_add_one : ∃ t : K, t ^ p = t + 1 :=
  (IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (-1) 1 1 dvd_rfl
    (Fact.out : p.Prime).two_le one_ne_zero).imp fun _ root => by linear_combination -root

variable (p) in

noncomputable def artinSchreierRoot : K := (exists_pow_eq_add_one p).choose

local notation "t" => artinSchreierRoot p
local notation "σ" => ZMod.castHom (dvd_refl p) K
local notation "ℙ" => primeFieldPoint p

theorem artinSchreierRoot_pow : t ^ p = t + 1 := (exists_pow_eq_add_one p).choose_spec

theorem sum_through (f : Line (ZMod p) → ℝ) :
    ∑ Q : Point (ZMod p), ∑ s, f (Q.through s) = (p + 1) * ∑ l, f l := by
  simpa [sum_prod_type, OnePoint.card_eq, -sum_sum_type] using
    bijective_position_through.sum_comp (f ·.2)

theorem pow_sub_self (w : ZMod p × ZMod p) :
    (σ w.2 + t * σ w.1) ^ p - (σ w.2 + t * σ w.1) = σ w.1 := by
  simp only [add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, artinSchreierRoot_pow]
  ring

variable (p) in

noncomputable def artinSchreierPoint : OnePoint (ZMod p × ZMod p) ↪ OnePoint K where
  toFun := OnePoint.map fun w => σ w.2 + t * σ w.1
  inj' := Option.map_injective fun w w' eq => by
    have first : w.1 = w'.1 := (σ).injective (by rw [← pow_sub_self w, ← pow_sub_self w', eq])
    exact Prod.ext first ((σ).injective (by simpa only [first, add_left_inj] using eq))

theorem sum_norm_hnFiltration_sq_le (z : Line (ZMod p) → M.Filtration) :
    ∑ Q : Point (ZMod p), ‖hnFiltration ℙ (z ∘ Q.through)‖ ^ 2 ≤
      ‖hnFiltration (artinSchreierPoint p)
      (·.elim ((hnFiltration ℙ (z ∘ .inl)).fibre t) (z ∘ .inr))‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := by
  let ℓ : Line (ZMod p) → Line K := Sum.map (.map σ) (.map σ σ)
  have rational : ∀ (Q : Point (ZMod p)) (s : OnePoint (ZMod p)),
      Point.through (Q.map (.map (.map σ) σ)) (s.map σ) = ℓ (Q.through s) := by
    simp [OnePoint.forall, ℓ, Point.through, linearFormThrough, -ZMod.castHom_apply]
  let P (Q : Point (ZMod p)) : Pencil ℓ :=
    { centre := Q.map (.map (.map σ) σ), line := Q.through, direction := ℙ
      through_eq := rational Q }
  let C : Crossings ℓ :=
    { pencil := P
      injective_centre := Option.map_injective ((ℙ).injective.prodMap (σ).injective)
      meets l l' _ := Point.exists_through_eq l l' }
  have irrational (s) (eq : ℙ s = t) : False := by
    have fixed : t ^ p = t := by simpa [eq] using map_pow_primeFieldPoint 1 s
    simp [artinSchreierRoot_pow] at fixed
  let onGraph (w : ZMod p × ZMod p) : Pencil ℓ :=
    { centre := .some (t, σ w.2 + t * σ w.1)
      line := fun _ => .inr w
      direction := .punit (σ w.1)
      through_eq _ := by
        show .inr (σ w.1, σ w.2 + t * σ w.1 - t * σ w.1) = (.inr (σ w.1, σ w.2) : Line K)
        rw [add_sub_cancel_right] }
  let L : Transversal ℓ t :=
    { height := artinSchreierPoint p
      pencil := (·.elim (P ∞) onGraph)
      notMem_range := by simpa [ℓ] using! irrational
      centre_eq := by rintro (_ | w) <;> rfl
      cover := by
        rintro (s | w)
        · exact ⟨∞, s, rfl⟩
        · exact ⟨w, (), rfl⟩ }
  have restricted : L.hnFiltration z = hnFiltration (artinSchreierPoint p)
      (·.elim ((hnFiltration ℙ (z ∘ .inl)).fibre t) (z ∘ .inr)) := by
    refine congrArg (hnFiltration _) (funext (OnePoint.rec rfl fun w => ?_))
    simp +instances [L, onGraph, Pencil.hnFiltration, hnFiltration_punit]
  let T (Q : Point (ZMod p)) := ‖hnFiltration ℙ (z ∘ Q.through)‖ ^ 2
  calc ∑ Q, T Q
    _ = ∑ l, ‖z l‖ ^ 2 + ∑ Q, (T Q - ∑ s, ‖z (Q.through s)‖ ^ 2) + p * ∑ l, ‖z l‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, sum_through (‖z ·‖ ^ 2)]
        ring
    _ = C.chernNumber z + p * ∑ l, ‖z l‖ ^ 2 := rfl
    _ ≤ _ := by grw [C.chernNumber_le z L, restricted]

theorem exists_hasFibres_artinSchreierPoint :
    ∃ φ : RationalMap K, φ.HasFibres (artinSchreierPoint p) ℙ (OnePoint.map Prod.fst)
    (·.elim p fun _ => 1) := by
  have one_lt := (Fact.out : p.Prime).one_lt
  let f : K[X] := X ^ p - X
  have natDegree_eq : f.natDegree = p := natDegree_X_pow_sub_X one_lt
  obtain ⟨φ, degree_eq, ramified, maps, -⟩ := RationalMap.exists_of_eval_ne_zero
    (N := f) (D := 1) (by simp) one_lt.pos (by simp [natDegree_eq])
  have value (c : K) : φ c = ↑(f.eval c) := (maps ..).2 (by simp)
  refine ⟨φ, { eventually_notMem := ?finite, le_multiplicity := ?le, sum_fibre v := ?sum }⟩
  case finite =>
    have := f.tendstoCofinite_of_natDegree_ne_zero (by omega)
    have roots : {c | ↑(f.eval c) ∈ Set.range ℙ}.Finite :=
      Filter.TendstoCofinite.finite_preimage (f.eval ·)
        ((Set.finite_range ℙ).preimage coe_injective.injOn)
    exact ((roots.image (↑)).insert ∞).subset (OnePoint.rec (by simp) fun c => by simp [value])
  case le =>
    rintro (_ | ⟨a, b⟩)
    · show p ≤ φ.multiplicity ∞ ∞
      exact ramified
    · show 1 ≤ φ.multiplicity ↑(σ b + t * σ a) ↑(σ a)
      rw [← RationalMap.apply_eq_iff_one_le_multiplicity, value]
      simp only [f, eval_sub, eval_pow, eval_X, pow_sub_self (a, b)]
  case sum =>
    rw [degree_eq, natDegree_eq, Finset.sum_filter, sum_eq_apply_infty_add_sum,
      Fintype.sum_prod_type]
    cases v with
    | infty => simp
    | coe a => simp

end ModP
