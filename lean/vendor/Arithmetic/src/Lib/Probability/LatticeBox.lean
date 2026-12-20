module

public import Lib.Entropy.Basic

@[expose] public section

open Function Discrete Module Filter

noncomputable section

namespace LatticeBox

variable {Λ δ α β : Type} [AddCommGroup Λ] [Fintype δ] (ω : Basis δ ℤ Λ)

def coordMod (q : ℕ) : Λ →+ δ → ZMod q :=
  ((Int.castAddHom _).compLeft δ).comp ω.equivFun.toAddMonoidHom

def boxRep {q : ℕ} (y : δ → ZMod q) : Λ := ω.equivFun.symm fun i => (y i).cast

def boxDiv (q : ℕ) (x : Λ) : Λ := ω.equivFun.symm fun i => ω.repr x i / q

structure UniformMod (m : ℕ) (V : SampleSpace → Λ) (Z : SampleSpace → β := by exact fun _ => ()) :
    Prop where
  dependsOnFinite : DependsOnFinite V
  uniform_comp {G : Type} [AddCommGroup G] (π : Λ →+ G) (onto : Surjective π)
    (kills : ∀ x, π (m • x) = 0) : Uniform (π ∘ V) ∧ Independent (π ∘ V) Z

section Arithmetic

variable (q : ℕ) (x y : Λ)

@[simp] theorem repr_boxRep (y : δ → ZMod q) (i : δ) : ω.repr (boxRep ω y) i = (y i).cast :=
  ω.coord_equivFun_symm i _

@[simp] theorem repr_boxDiv (i : δ) : ω.repr (boxDiv ω q x) i = ω.repr x i / q :=
  ω.coord_equivFun_symm i _

theorem boxRep_add_smul_boxDiv : boxRep ω (coordMod ω q x) + q • boxDiv ω q x = x :=
  ω.ext_elem fun i => by simp [coordMod, ZMod.coe_intCast, Int.emod_add_mul_ediv]

theorem boxRep_add_smul_boxDiv_comp (V : α → Λ) :
    boxRep ω ∘ coordMod ω q ∘ V + q • (boxDiv ω q ∘ V) = V :=
  funext fun o => boxRep_add_smul_boxDiv ω q (V o)

@[simp] theorem coordMod_boxRep (y : δ → ZMod q) : coordMod ω q (boxRep ω y) = y :=
  funext fun i => by simp [coordMod]

theorem coordMod_surjective : Surjective (coordMod ω q) :=
  RightInverse.surjective (coordMod_boxRep ω q)

theorem boxRep_injective : Injective (boxRep ω (q := q)) :=
  LeftInverse.injective (coordMod_boxRep ω q)

theorem coordMod_smul_self : coordMod ω q (q • x) = 0 := funext fun i => by simp [coordMod]

theorem coordMod_add_smul : coordMod ω q (x + q • y) = coordMod ω q x := by
  rw [map_add, coordMod_smul_self, add_zero]

variable {q}

theorem repr_boxRep_mem [NeZero q] (y : δ → ZMod q) (i : δ) :
    ω.repr (boxRep ω y) i ∈ Set.Ico (0 : ℤ) q := by
  simpa [← ZMod.natCast_val] using (y i).val_lt

theorem exists_bijective_boxRep_eq {n q' : ℕ} [NeZero q] [NeZero q'] (eq : n = q * q') :
    ∃ high : (δ → ZMod n) → δ → ZMod q', Bijective (fun y => (coordMod ω q (boxRep ω y), high y)) ∧
      ∀ y, boxRep ω (coordMod ω q (boxRep ω y)) + q • boxRep ω (high y) = boxRep ω y := by
  subst eq
  let high (y : δ → ZMod (q * q')) := coordMod ω q' (boxDiv ω q (boxRep ω y))
  have quotient (y) : boxRep ω (high y) = boxDiv ω q (boxRep ω y) := ω.ext_elem fun i => by
    have lt : (y i).val / q < q' := Nat.div_lt_of_lt_mul (y i).val_lt
    simpa [high, coordMod, ZMod.coe_intCast] using congrArg Int.ofNat (Nat.mod_eq_of_lt lt)
  have digits (y) : boxRep ω (coordMod ω q (boxRep ω y)) + q • boxRep ω (high y) = boxRep ω y := by
    rw [quotient, boxRep_add_smul_boxDiv]
  refine ⟨high, Injective.bijective_of_nat_card_le (fun y y' eq => boxRep_injective ω _ ?_)
    (by simp [Nat.card_fun, mul_pow]), digits⟩
  rw [← digits, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2, digits]

variable {ω x} in

theorem coordMod_eq_zero_iff : coordMod ω q x = 0 ↔ ∃ y, x = q • y :=
  ⟨fun zero => ⟨_, by simpa [zero, boxRep] using (boxRep_add_smul_boxDiv ω q x).symm⟩,
    fun ⟨_, eq⟩ => eq ▸ coordMod_smul_self ..⟩

end Arithmetic

variable {ω} {m q q' : ℕ} {U V T : SampleSpace → Λ} {Z : SampleSpace → β} {Z' : SampleSpace → α}

namespace UniformMod

variable {Λ' G : Type} [AddCommGroup Λ'] [AddCommGroup G]

section

variable (h : UniformMod m V Z)
include h

theorem uniform : Uniform (coordMod ω m ∘ V) :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).1

theorem independent : Independent (coordMod ω m ∘ V) Z :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).2

theorem dependsOnFinite_right : DependsOnFinite Z :=
  (h.uniform_comp (G := Unit) 0 (surjective_to_subsingleton _) fun _ => rfl).2.right

theorem of_independent (indep : Independent V Z') : UniformMod m V Z' :=
  ⟨h.dependsOnFinite, fun π onto kills => ⟨(h.uniform_comp π onto kills).1, indep.comp_left π⟩⟩

theorem exists_copy : ∃ σ : LocalPerm, Independent (σ • V) V ∧ σ • σ • V = V ∧
    UniformMod m (σ • V) V ∧ UniformMod m V (σ • V) :=
  let ⟨σ, fresh, twice⟩ := h.dependsOnFinite.exists_smul_smul_eq
  have copy : UniformMod m (σ • V) V := ⟨fresh.left, fun π onto kills =>
    ⟨(h.uniform_comp π onto kills).1.smul σ, fresh.comp_left π⟩⟩
  ⟨σ, fresh, twice, copy, h.of_independent fresh.symm⟩

theorem unconditional : UniformMod m V := h.of_independent h.dependsOnFinite.independent_unit

theorem uniform_comp_pair {U : SampleSpace → Λ'} (hU : UniformMod q U V) {π : Λ × Λ' →+ G}
    (onto : Surjective π) (left : ∀ x, ∃ y, (m • x, y) ∈ π.ker) (right : ∀ y, (0, q • y) ∈ π.ker) :
    Uniform (π ∘ pair V U) := by
  obtain ⟨f, g, rfl⟩ : ∃ f g, π = .coprod f g := ⟨_, _, π.coprod_unique.symm⟩
  let φ := QuotientAddGroup.mk' g.range
  have same (x y) : φ (f x) = φ (f.coprod g (x, y)) := by simp [φ]
  obtain ⟨second, indep⟩ : Uniform (g.rangeRestrict ∘ U) ∧ Independent (g.rangeRestrict ∘ U) V :=
    hU.uniform_comp _ g.rangeRestrict_surjective fun y => Subtype.ext (by simpa using right y)
  have covers : Surjective (φ.comp f) :=
    ((QuotientAddGroup.mk'_surjective _).comp onto).forall.2 fun x => ⟨x.1, same ..⟩
  have kills (x) : φ (f (m • x)) = 0 := by
    obtain ⟨y, mem⟩ := left x
    rw [same _ y, AddMonoidHom.mem_ker.1 mem, map_zero]
  have first : Uniform (φ ∘ f ∘ V) := (h.uniform_comp _ covers kills).1
  exact second.add_of_uniform_mk (indep.comp id f) first

theorem mono (hq : q ∣ m) : UniformMod q V Z := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨h.dependsOnFinite, fun π onto kills =>
    h.uniform_comp π onto fun x => by simp [mul_smul, kills]⟩

omit h in

theorem pow_mono {k n : ℕ} (h : UniformMod (q ^ n) V Z) (le : k ≤ n) : UniformMod (q ^ k) V Z :=
  h.mono (pow_dvd_pow q le)

theorem map (f : Λ →+ Λ') (onto : Surjective f) : UniformMod m (f ∘ V) Z :=
  ⟨h.dependsOnFinite.comp f, fun π covers kills =>
    h.uniform_comp (π.comp f) (covers.comp onto) fun x => by simpa using kills (f x)⟩

theorem add (hT : T.FactorsThrough Z) : UniformMod m (V + T) Z := by
  obtain ⟨t, rfl⟩ := (factorsThrough_iff T).1 hT
  refine ⟨h.dependsOnFinite.add (h.dependsOnFinite_right.comp t), fun π onto kills => ?_⟩
  obtain ⟨uniform, indep⟩ := h.uniform_comp π onto kills
  simpa only [map_comp_add] using! uniform.add_comp_and_independent indep (π ∘ t)

theorem add_smul_self (hT : DependsOnFinite T) : UniformMod m (V + m • T) Z :=
  ⟨h.dependsOnFinite.add (hT.comp (m • ·)), fun π onto kills => by
    simpa [comp_def, kills, -map_nsmul] using h.uniform_comp π onto kills⟩

theorem sub (hT : T.FactorsThrough Z) : UniformMod m (V - T) Z := by
  simpa only [sub_eq_add_neg] using! h.add (hT.comp_left Neg.neg)

theorem sub_left (hT : T.FactorsThrough Z) : UniformMod m (T - V) Z := by
  simpa only [sub_eq_neg_add] using! (h.map negAddMonoidHom neg_surjective).add hT

theorem prodMk {U : SampleSpace → Λ'} (hU : UniformMod m U Z') (hV : V.FactorsThrough Z') :
    UniformMod m (pair V U) := by
  have given : UniformMod m U V :=
    ⟨hU.dependsOnFinite,
      fun π onto kills => (hU.uniform_comp π onto kills).imp_right (·.mono .rfl hV)⟩
  refine ⟨h.dependsOnFinite.prodMk hU.dependsOnFinite, fun π onto kills => ?_⟩
  have uniform : Uniform (π ∘ pair V U) := h.uniform_comp_pair given onto
    (fun x => ⟨0, by simpa using kills (x, 0)⟩) fun y => by simpa using kills (0, y)
  exact ⟨uniform, uniform.dependsOnFinite.independent_unit⟩

end

theorem pair_add_smul [DistribSMul Λ Λ] (h : UniformMod m (pair V U) Z) (u : Λ) :
    UniformMod m (pair (V + u • U) U) Z :=
  h.map (.mk' (fun x => (x.1 + u • x.2, x.2)) fun x y => by simp [add_add_add_comm])
    fun x => ⟨(x.1 - u • x.2, x.2), by simp⟩

theorem uniform_pair (h : UniformMod m (pair V U) Z) :
    Uniform (pair (coordMod ω m ∘ V) (coordMod ω m ∘ U)) :=
  have onto := coordMod_surjective ω m
  (h.uniform_comp ((coordMod ω m).prodMap (coordMod ω m)) (onto.prodMap onto) fun _ =>
    Prod.ext (coordMod_smul_self ..) (coordMod_smul_self ..)).1

variable {U : SampleSpace → Λ'} (h : UniformMod m (pair V U) Z)
include h

theorem fst : UniformMod m V Z := h.map (.fst Λ Λ') Prod.fst_surjective

theorem snd : UniformMod m U Z := h.map (.snd Λ Λ') Prod.snd_surjective

theorem swap : UniformMod m (pair U V) Z :=
  h.map (.mk' Prod.swap fun _ _ => rfl) Prod.swap_surjective

end UniformMod

variable (ω) in

theorem uniformMod_boxRep {E : SampleSpace → δ → ZMod q} (hE : Uniform E)
    (indep : Independent E Z) : UniformMod q (boxRep ω ∘ E) Z := by
  refine ⟨hE.dependsOnFinite.comp _, fun π onto kills => ⟨?_, indep.comp_left (π ∘ boxRep ω)⟩⟩
  have ker : (coordMod ω q).ker ≤ π.ker := fun _ zero =>
    have ⟨y, eq⟩ := coordMod_eq_zero_iff.1 zero
    eq ▸ kills y
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →+ _, φ.comp (coordMod ω q) = π :=
    ⟨(coordMod ω q).liftOfSurjective (coordMod_surjective ω q) ⟨π, ker⟩, by simp⟩
  simpa [comp_def] using
    hE.comp (.of_surjective_addMonoidHom φ (.of_comp (g := coordMod ω q) onto))

variable (m) in

theorem _root_.Discrete.DependsOnFinite.exists_uniformMod [NeZero m] (hZ : DependsOnFinite Z)
    (ω : Basis δ ℤ Λ) :
    ∃ U : SampleSpace → Λ, UniformMod m U Z ∧ Independent U Z :=
  have ⟨_, hE, fresh⟩ := hZ.exists_uniform_independent (δ → ZMod m)
  ⟨_, uniformMod_boxRep ω hE fresh, fresh.comp_left _⟩

section Norm

variable (ω) in

def CoordLE (V : α → Λ) (B : ℕ) : Prop := ∀ o i, |ω.repr (V o) i| ≤ B

variable {D : α → Λ} {B B' : ℕ}

omit [Fintype δ] in
theorem CoordLE.mono (h : CoordLE ω D B) (le : B ≤ B') : CoordLE ω D B' :=
  fun o i => by grw [h o i, le]

omit [Fintype δ] in
theorem CoordLE.nsmul (h : CoordLE ω D B) (q : ℕ) : CoordLE ω (q • D) (q * B) :=
  fun o i => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (h o i) q.cast_nonneg

variable (ω)

theorem exists_coordLE (finite : (Set.range D).Finite) : ∃ B, CoordLE ω D B := by
  obtain ⟨B, le⟩ := (finite.image2 (fun x i => (ω.repr x i).natAbs) Set.finite_univ).bddAbove
  exact ⟨B, fun o i => by simpa [← Int.ofNat_le] using le ⟨_, ⟨o, rfl⟩, i, trivial, rfl⟩⟩

theorem exists_coordLE_comp (f : Λ →+ Λ) :
    ∃ C, ∀ {D : α → Λ} {B}, CoordLE ω D B → CoordLE ω (f ∘ D) (C * B) := by
  obtain ⟨C, bounded⟩ := exists_coordLE ω (Set.finite_range (f <| ω ·))
  refine ⟨Fintype.card δ * C, fun {D B} h o i => ?_⟩
  calc |ω.repr (f (D o)) i| = |∑ j, ω.repr (D o) j * ω.repr (f (ω j)) i| := by
        conv_lhs => rw [← ω.sum_repr (D o)]
        simp [-Basis.sum_repr]
    _ ≤ ∑ _ : δ, (B * C : ℤ) := by grw [Finset.abs_sum_le_sum_abs, (abs_mul ..).le, bounded _, h o]
    _ = _ := by simp [mul_assoc, mul_comm (B : ℤ)]

theorem coordLE_boxRep [NeZero q] : CoordLE ω (boxRep ω (q := q)) q :=
  fun y i => by grind [repr_boxRep_mem ω y i]

structure FillsBox (q B : ℕ) (V : SampleSpace → Λ) : Prop extends UniformMod q V where
  near : ∀ o i, ω.repr (V o) i ∈ Set.Ico (-B : ℤ) (q + B)

theorem fillsBox_boxRep [NeZero q] {E : SampleSpace → δ → ZMod q} (hE : Uniform E) :
    FillsBox ω q 0 (boxRep ω ∘ E) where
  toUniformMod := uniformMod_boxRep ω hE hE.dependsOnFinite.independent_unit
  near o := by simpa using repr_boxRep_mem ω (E o)

variable {ω}

section

omit [Fintype δ]

theorem FillsBox.add (h : FillsBox ω q B V) (indep : Independent V T) (short : CoordLE ω T B') :
    FillsBox ω q (B' + B) (V + T) where
  toUniformMod := ((h.of_independent indep).add .rfl).unconditional
  near o i := by simpa using by grind [h.near o i, short o i]

theorem FillsBox.mono (h : FillsBox ω q B V) (le : B ≤ B') : FillsBox ω q B' V :=
  { h with near o i := by grind [h.near o i] }

theorem FillsBox.coordLE (h : FillsBox ω q B V) : CoordLE ω V (q + B) :=
  fun o i => by grind [h.near o i]

end

open Finset in
open scoped BigOperators in

theorem expect_abs_ediv_le [NeZero q] [Fintype α] [Nonempty α] {s : α → ℤ}
    (balanced : IsBalanced fun w => (s w : ZMod q)) (near : ∀ w, s w ∈ Set.Ico (-B : ℤ) (q + B))
    (le : B ≤ q) : 𝔼 w, |((s w / q : ℤ) : ℝ)| ≤ 2 * B / q := by
  let edge : Finset (ZMod q) := (Ico (-B : ℤ) B).image Int.cast
  have values (w) : |s w / q| ≤ if (s w : ZMod q) ∈ edge then 1 else 0 := by
    have pos : (0 : ℤ) < q := mod_cast NeZero.pos _
    have lower : s w ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge := mem_image_of_mem _
    have upper : s w - q ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge :=
      fun mem => mem_image.2 ⟨_, mem, by simp⟩
    rw [abs_le, Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
    grind [near w]
  calc _ ≤ univ.prob (· ∈ edge) := by
        rw [← balanced.prob_comp, prob_eq_expect]
        exact expect_le_expect fun w _ => mod_cast values w
    _ = #edge / q := by simp [prob]
    _ ≤ 2 * B / q := by
        grw [card_image_le, show #(Ico (-B : ℤ) B) = 2 * B by grind [Int.card_Ico], Nat.cast_mul]
        rfl

open Real in
open scoped BigOperators in

theorem FillsBox.sqrt_entropy_sub_boxRep_le [NeZero q] (h : FillsBox ω q B V) {K : ℝ} (hK : 1 ≤ K)
    (le : K ^ 4 * B ≤ q) :
    √(entropy (V - boxRep ω ∘ coordMod ω q ∘ V)) ≤ 2 * √(Fintype.card δ) / K := by
  obtain ⟨I, v, rfl⟩ := h.dependsOnFinite.exists_eq_comp_pattern
  let c (w i) : ℤ := ω.repr (v w) i / q
  have B_le : B ≤ q := mod_cast (le_mul_of_one_le_left B.cast_nonneg (one_le_pow₀ hK)).trans le
  have rare (i) : 𝔼 w, |(c w i : ℝ)| ≤ 2 / K ^ 4 := by
    have balanced : IsBalanced fun w => (ω.repr (v w) i : ZMod q) :=
      (uniform_pattern I).isBalanced_of_comp (h.uniform.apply i)
    grw [expect_abs_ediv_le balanced ((pattern_surjective I).forall.2 (h.near · i)) B_le]
    rw [div_le_div_iff₀ (mod_cast NeZero.pos q) (by positivity)]
    linarith
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ = entropy ((q • boxDiv ω q ∘ v) ∘ pattern I) :=
        congrArg _ (sub_eq_of_eq_add' (boxRep_add_smul_boxDiv_comp ..).symm)
    _ = Finset.univ.entropy (q • boxDiv ω q ∘ v) := (uniform_pattern I).entropy_comp _
    _ ≤ Finset.univ.entropy c :=
        Finset.entropy_le_of_factorsThrough fun _ _ => congrArg (q • ω.equivFun.symm ·)
    _ ≤ Fintype.card δ * (log (1 + 2 / K ^ 2) + K ^ 2 * (2 / K ^ 4)) :=
        entropy_le_of_expect_abs_le (by positivity) rare
    _ ≤ _ := by
        grw [log_le_sub_one_of_pos (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
        exact le_of_eq (by field)

end Norm

end LatticeBox
