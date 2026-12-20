module

public import Lib.AsymptoticSpectrum.Tensor.Image

@[expose] public section

open Finset

namespace Tensor

open Partitions

variable {K K' : Type} [CommRing K] [CommRing K'] {V V' W A B Ω Θ ι : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
  {μ : Ω → K} {ν : Θ → K}

structure WeightedSamples (K V : Type) [CommRing K] : Type 1 where
  {Ω : Type}
  [fintype : Fintype Ω]
  partitions : Partitions V Ω
  [finite : partitions.HasFiniteSupport]
  weight : Ω → K

attribute [instance] WeightedSamples.fintype WeightedSamples.finite

abbrev WeightedSamples.kron (S T : WeightedSamples K V) : WeightedSamples K V :=
  ⟨S.partitions.prod T.partitions, S.weight ⊠ T.weight⟩

variable (K V) in

def TensorClass : Type 1 := Quot fun S T : WeightedSamples K V => ∃ e : S.Ω ≃ T.Ω,
  (∀ s, S.weight s = T.weight (e s)) ∧ ∀ v s t, T.partitions v (e s) (e t) ↔ S.partitions v s t

variable (κ μ) in

def classOf : TensorClass K V := Quot.mk _ ⟨κ, μ⟩

theorem TensorClass.exists_classOf_eq (a : TensorClass K V) :
    ∃ T : WeightedSamples K V, classOf T.partitions T.weight = a := a.exists_rep

theorem classOf_congr (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (iff : ∀ v s t, κ' v (e s) (e t) ↔ κ v s t) : classOf κ μ = classOf κ' ν :=
  Quot.sound ⟨e, eq, iff⟩

abbrev TensorClass.scalar (γ : K) : TensorClass K V := classOf ⊤ fun _ : Unit => γ

instance : Zero (TensorClass K V) := ⟨.scalar 1⟩

instance : Add (TensorClass K V) where
  add := Quot.map₂ .kron
    (fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr (.refl _) e, by simp [eq], by simp [iff]⟩)
    fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr e (.refl _), by simp [eq], by simp [iff]⟩

instance : AddCommMonoid (TensorClass K V) where
  add_assoc a b c := Quot.induction_on₃ a b c fun _ _ _ =>
    classOf_congr (.prodAssoc ..) (fun _ => mul_assoc ..) fun _ _ _ => and_assoc.symm
  add_comm a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.prodComm ..) (fun _ => mul_comm ..) fun _ _ _ => and_comm
  zero_add := Quot.ind fun _ => classOf_congr (.punitProd _) (by simp) (by simp)
  add_zero := Quot.ind fun _ => classOf_congr (.prodPUnit _) (by simp) (by simp)
  nsmul := nsmulRec

theorem classOf_prod : classOf (κ.prod κ') (μ ⊠ ν) = classOf κ μ + classOf κ' ν := rfl

theorem classOf_smul (γ : K) : classOf κ (γ • μ) = .scalar γ + classOf κ μ :=
  classOf_congr (Equiv.punitProd _).symm (by simp) (by simp)

@[simp] theorem classOf_one [Unique Ω] : classOf κ (1 : Ω → K) = 0 :=
  classOf_congr (.ofUnique ..) (by simp) fun v s t => by simp [Subsingleton.elim s t]

theorem classOf_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (κ : ∀ i, Partitions V (Ω i)) [∀ i, (κ i).HasFiniteSupport] (μ : ∀ i, Ω i → K) :
    classOf (.pi κ) (fun s => ∏ i, μ i (s i)) = ∑ i, classOf (κ i) (μ i) := by
  induction card_eq : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 card_eq
    simp [← Pi.one_def]
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ _ (by simp [card_eq]), ← classOf_prod]
    exact classOf_congr (.piSplitAt i Ω) (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
      (by simp [← and_forall_ne (p := fun j => κ j _ _ _) i])

theorem classOf_pow (n : ℕ) :
    classOf (.pi fun _ : Fin n => κ) (fun s => ∏ l, μ (s l)) = n • classOf κ μ := by
  simp [classOf_pi _ fun _ => μ]

namespace TensorClass

def push (h : V → V') : TensorClass K V →+ TensorClass K V' where
  toFun := Quot.map (fun T => ⟨T.partitions.push h, T.weight⟩)
    fun _ _ => .imp fun _ => .imp_right (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.refl _) (by simp) (by simp [forall_and])

variable (κ μ) in
theorem push_classOf_eq (h : V → V') : push h (classOf κ μ) = classOf (κ.push h) μ := rfl

@[simp] theorem push_id (a : TensorClass K V) : push id a = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

theorem push_push (f : V → V') (g : V' → W) (a : TensorClass K V) :
    push g (push f a) = push (g ∘ f) a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

theorem exists_finset_push_classOf_eq (a : TensorClass K V) :
    ∃ (Q : Finset V) (T : WeightedSamples K Q), push (↑) (classOf T.partitions T.weight) = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨Q, eq⟩ := T.partitions.exists_restrict_eq
  exact ⟨Q, ⟨(T.partitions ·), T.weight⟩, by simp [push_classOf_eq, eq]⟩

noncomputable def images (a : TensorClass K V) (τ : Partitions V A) : Set (A → K) :=
  a.liftOn (fun T => Tensor.images T.partitions T.weight τ) fun _ _ ⟨e, eq, iff⟩ => by
    have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective e.injective (by simp) eq
      fun v s t _ _ => iff v s t
    simpa using (le id τ).antisymm (ge id τ)

instance : Preorder (TensorClass K V) where
  le a b := ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), (push g a).images τ ⊆ (push g b).images τ
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ g τ := (h g τ).trans (h' g τ)

variable {a b : TensorClass K V} {τ : Partitions V A}

theorem images_classOf : (classOf κ μ).images τ = Tensor.images κ μ τ := rfl

theorem images_subset (h : V → W) : a.images τ ⊆ (push h a).images (τ.push h) :=
  Quot.inductionOn a fun _ => Set.image_mono fun _ box =>
    box.preimage h id fun v _ _ => .imp (push_apply.1 · v rfl) (push_apply.1 · v rfl)

theorem images_add : (a + classOf κ μ).images τ =
    (fun R x => ∑ u, μ u * R (x, u)) '' a.images (τ.prod κ) := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  let e := Equiv.prodAssoc A Ω T.Ω
  let B := {E | (τ.prod (κ.prod T.partitions)).IsBox E}
  let B' := {E | ((τ.prod κ).prod T.partitions).IsBox E}
  have boxes : (e ⁻¹' ·) '' B = B' := by
    refine subset_antisymm ?_ fun E box =>
      ⟨_, box.preimage id e.symm (by simp +contextual [e]), by simp⟩
    rintro _ ⟨E, box, rfl⟩
    exact box.preimage id e (by simp +contextual [e])
  let Φ (R : A × Ω → K) (x) := ∑ u, μ u * R (x, u)
  have sums (E) : fibreSum E (μ ⊠ T.weight) = Φ (fibreSum (e ⁻¹' E) T.weight) := by
    simp only [Φ, funext_iff, fibreSum_apply, sum_filter, Fintype.sum_prod_type, mul_sum,
      mul_ite, mul_zero]
    exact fun _ => rfl
  rw [add_comm, ← classOf_prod]
  calc (fibreSum · (μ ⊠ T.weight)) '' B
    _ = Φ '' ((fibreSum · T.weight) '' ((e ⁻¹' ·) '' B)) := by simp only [Set.image_image, sums]
    _ = Φ '' ((fibreSum · T.weight) '' B') := by rw [boxes]

instance : IsOrderedAddMonoid (TensorClass K V) where
  add_le_add_left a b h c W A g τ := by
    obtain ⟨T, rfl⟩ := c.exists_classOf_eq
    simp only [map_add, push_classOf_eq]
    grw [images_add, images_add, h g _]

theorem _root_.Tensor.IsSimulatedBy.classOf_le (h : IsSimulatedBy κ μ κ' ν) :
    classOf κ μ ≤ classOf κ' ν := h

def map (f : K →+* K') : TensorClass K V →+ TensorClass K' V where
  toFun := Quot.map (fun T => ⟨T.partitions, f ∘ T.weight⟩)
    fun _ _ => .imp fun _ => .imp_left (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ => classOf_congr (.refl _) (by simp) (by simp)

variable {f : K →+* K'}

theorem map_classOf : map f (classOf κ μ) = classOf κ (f ∘ μ) := rfl

@[simp] theorem map_push (h : V → W) : map f (push h a) = push h (map f a) :=
  Quot.inductionOn a fun _ => rfl

theorem images_push_map (g : V → W) {τ : Partitions W A} :
    (push g (map f a)).images τ = (f ∘ ·) '' (push g a).images τ := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [map_classOf, push_classOf_eq, images_classOf, Tensor.images, Set.image_image,
    Function.comp_def, fibreSum]

theorem map_mono (le : a ≤ b) : map f a ≤ map f b :=
  fun _ _ g τ => by grw [images_push_map, images_push_map, le g τ]

variable [Fintype A] [Fintype B] [Finite V]

variable (A) in

def ghz : TensorClass K V := classOf ⊥ (1 : A → K)

@[simp] theorem map_ghz : map f (ghz A : TensorClass K V) = ghz A := by
  simp [ghz, map_classOf, Function.comp_def, Pi.one_def]

theorem nsmul_ghz (n : ℕ) : (n • ghz A : TensorClass K V) = ghz (Fin n → A) :=
  (classOf_pow n).symm.trans (classOf_congr (.refl _) (by simp) (by simp [funext_iff]))

theorem ghz_mono [Nonempty V] (h : Fintype.card A ≤ Fintype.card B) :
    (ghz A : TensorClass K V) ≤ ghz B := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact IsSimulatedBy.of_injective e.injective (by simp) (by simp +contextual [eq_comm]) (by simp)

theorem push_ghz_le_nsmul [Nonempty V] (f : V → W) {l : ℕ} (h : Fintype.card A ≤ 2 ^ l) :
    push f (ghz A : TensorClass K V) ≤ l • push f (ghz Bool) := by
  rw [← map_nsmul, nsmul_ghz]
  exact IsSimulatedBy.push (ghz_mono (by simpa)) f

theorem push_ghz_le [Finite V'] (f : V' → V) : push f (ghz A) ≤ (ghz A : TensorClass K V) :=
  IsSimulatedBy.of_le bot_le

variable (K) in

def wire (p q : W) (A : Type := Bool) [Fintype A] : TensorClass K W :=
  push ![p, q] (ghz A)

@[simp] theorem push_wire (y : W → V') (p q : W) :
    push y (wire K p q A) = wire K (y p) (y q) A :=
  (push_push ..).trans (congrArg (push · _) (FinVec.map_eq y ![p, q]).symm)

theorem wire_comm (p q : W) : wire K p q A = wire K q p A :=
  classOf_congr (.refl _) (fun _ => rfl) (by simp [Fin.forall_fin_two, and_comm])

theorem classOf_le_add_wire {κ κ' : Partitions W Ω} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
    {p q : W} (i : Ω → A) (knows : κ p ≤ .ker i)
    (learns : ∀ w s t, κ w s t → (q = w → i s = i t) → κ' w s t) :
    classOf κ' μ ≤ classOf κ μ + wire K p q A := by
  refine IsSimulatedBy.of_injective (h := fun s => (s, i s)) (fun _ _ => congrArg Prod.fst)
    (by simp) ?onto ?known
  case onto =>
    refine fun (t, a) _ near => ⟨t, Prod.ext rfl ?_⟩
    obtain ⟨_, ⟨s, -, rfl⟩, part, index⟩ := near p
    calc i t = i s := knows part
      _ = a := (push_apply.1 index 0 rfl).symm
  case known =>
    exact fun w s _ t _ ⟨part, index⟩ => learns w s t part (push_apply.1 index 1)

variable (K) in

theorem wire_le_add_wire (p q r : W) : wire K p r ≤ wire K p q + wire K q r :=
  classOf_le_add_wire id (fun _ _ same => push_apply.1 same 1 rfl)
    (by simp +contextual [Fin.forall_fin_two])

theorem exists_push_le_push_add_sum_wire (a : TensorClass K V') : ∃ (Q : Finset V') (n : ℕ),
    ∀ {W} (y y' : V' → W), push y' a ≤ push y a + ∑ v : Q, n • wire K (y v) (y' v) := by
  classical
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  refine ⟨Q, Fintype.card T.Ω, fun {W} y y' => ?_⟩
  let moved (S : Finset Q) :=
    classOf (T.partitions.push fun v => if v ∈ S then y' v else y v) T.weight
  suffices ∀ S, moved S ≤ moved ∅ + ∑ v ∈ S, Fintype.card T.Ω • wire K (y v) (y' v) by
    simpa [moved, push_push, push_classOf_eq, Function.comp_def] using this univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert v S new ih =>
    have sent : moved (insert v S) ≤ moved S + wire K (y v) (y' v) (Quotient (T.partitions v)) := by
      refine classOf_le_add_wire (⟦·⟧) (fun s t same => ?knows) fun w s t same part => ?learns
      case knows => exact Quotient.sound (push_apply.1 same v (ite_eq_right new))
      refine push_apply.2 fun u placed => ?_
      obtain rfl | ne := eq_or_ne u v
      · exact Quotient.exact (part (by simpa using placed))
      · exact push_apply.1 same u (by simpa [ne] using placed)
    have bits : wire K (y v) (y' v) (Quotient (T.partitions v)) ≤
        Fintype.card T.Ω • wire K (y v) (y' v) :=
      push_ghz_le_nsmul _ ((Fintype.card_quotient_le _).trans Nat.lt_two_pow_self.le)
    grw [sent, bits, ih, sum_insert new, add_assoc, add_comm (∑ _ ∈ S, _)]

end TensorClass

end Tensor
