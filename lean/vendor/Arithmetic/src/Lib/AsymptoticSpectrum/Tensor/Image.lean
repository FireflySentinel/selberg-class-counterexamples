module

public import Lib.Combinatorics.Setoid

@[expose] public section

open Finset

namespace Tensor

abbrev Partitions (V Ω : Type) : Type := V → Setoid Ω

namespace Partitions

variable {V W Ω Θ ι : Type} {Ξ : ι → Type} (κ : Partitions V Ω) (κ' : Partitions V Θ)

@[instance_reducible]
def push (g : V → W) : Partitions W Ω := fun w => ⨅ (v) (_ : g v = w), κ v

@[instance_reducible]
def prod : Partitions V (Ω × Θ) := fun v => (κ v).prod (κ' v)

@[instance_reducible]
def pi (κ : ∀ i, Partitions V (Ξ i)) : Partitions V (∀ i, Ξ i) := fun v => @piSetoid _ _ (κ · v)

abbrev single (Ω : Type) (v : V) : Partitions V Ω := push ⊥ fun _ : Unit => v

abbrev restrict (Q : Finset V) : Partitions V Ω := push (fun v : Q => κ v) (↑)

def boxHull (E : Set Ω) : Set Ω := {s | ∀ v, ∃ t ∈ E, κ v s t}

def IsBox (E : Set Ω) : Prop := ∀ s ∈ κ.boxHull E, s ∈ E

class HasFiniteSupport : Prop where
  eventually_rel : ∀ᶠ v in .cofinite, ∀ s t, κ v s t

variable {κ κ'}

@[simp] theorem mem_boxHull {E s} : s ∈ κ.boxHull E ↔ ∀ v, ∃ t ∈ E, κ v s t := .rfl

@[simp] theorem push_apply {g : V → W} {w s t} : κ.push g w s t ↔ ∀ v, g v = w → κ v s t :=
  Setoid.iInf_iff.trans (forall_congr' fun _ => Setoid.iInf_iff)

theorem le_push_iff {g : V → W} {κ' : Partitions W Ω} : κ' ≤ κ.push g ↔ ∀ v, κ' (g v) ≤ κ v :=
  ⟨fun le v _ _ known => push_apply.1 (le _ known) v rfl, fun h _ => le_iInf₂ fun | v, rfl => h v⟩

theorem le_restrict {Q : Finset V} : κ ≤ κ.restrict Q := le_push_iff.2 fun _ => le_rfl

theorem push_val_apply {S : V → Prop} {κ : Partitions (Subtype S) Ω} {v s t} :
    κ.push Subtype.val v s t ↔ ∀ h : S v, κ ⟨v, h⟩ s t :=
  push_apply.trans ⟨fun known mem => known ⟨v, mem⟩ rfl, fun | known, ⟨_, mem⟩, rfl => known mem⟩

@[simp high] theorem restrict_apply {Q : Finset V} {v s t} :
    κ.restrict Q v s t ↔ (v ∈ Q → κ v s t) := push_val_apply

@[simp] theorem prod_apply {v s t} : κ.prod κ' v s t ↔ κ v s.1 t.1 ∧ κ' v s.2 t.2 := .rfl

@[simp] theorem pi_apply {κ : ∀ i, Partitions V (Ξ i)} {v s t} :
    pi κ v s t ↔ ∀ i, κ i v (s i) (t i) := .rfl

@[ext] theorem ext {κ' : Partitions V Ω} (h : ∀ v s t, κ v s t ↔ κ' v s t) : κ = κ' :=
  funext fun v => Setoid.ext (h v)

theorem eq_push_val {S : V → Prop} {κ' : Partitions (Subtype S) Ω}
    (outside : ∀ v, ¬S v → ∀ s t, κ v s t)
    (inside : ∀ v (h : S v) s t, κ v s t ↔ κ' ⟨v, h⟩ s t) : κ = κ'.push Subtype.val := by
  ext v s t
  rw [push_val_apply]
  by_cases h : S v
  · simp [h, inside]
  · simp [h, outside]

@[simp] theorem push_id : κ.push id = κ := ext (by simp)

@[simp] theorem push_push {W' : Type} (f : V → W) (g : W → W') :
    (κ.push f).push g = κ.push (g ∘ f) :=
  eq_of_forall_le_iff fun κ' => by
    rw [le_push_iff, le_push_iff, ← Pi.le_def, le_push_iff]
    rfl

theorem subset_boxHull {E} : E ⊆ κ.boxHull E := fun s mem _ => ⟨s, mem, Setoid.refl' ..⟩

theorem isBox_boxHull {E} : κ.IsBox (κ.boxHull E) := fun _ near v =>
  have ⟨_, mem, rel⟩ := near v
  (mem v).imp fun _ => .imp_right ((κ v).trans' rel)

theorem IsBox.preimage {E} (hE : κ.IsBox E) {κ' : Partitions W Θ} (g : V → W) (e : Θ → Ω)
    (known : ∀ v s t, κ' (g v) s t → κ v (e s) (e t)) : κ'.IsBox (e ⁻¹' E) :=
  fun _ near => hE _ fun v => (near (g v)).elim fun t ht => ⟨e t, ht.1, known _ _ _ ht.2⟩

variable (κ) in

theorem exists_restrict_eq [h : κ.HasFiniteSupport] : ∃ Q, κ.restrict Q = κ := by
  obtain ⟨Q, hQ⟩ := (Filter.eventually_cofinite.1 h.1).exists_finset
  have outside (v) (hv : v ∉ Q) : ∀ s t, κ v s t := not_not.1 ((hQ v).not.1 hv)
  exact ⟨Q, (eq_push_val outside fun _ _ _ _ => .rfl).symm⟩

instance [Finite V] : κ.HasFiniteSupport := ⟨Set.toFinite _⟩

instance [Subsingleton Ω] : κ.HasFiniteSupport :=
  ⟨.of_forall fun v s t => Subsingleton.elim s t ▸ (κ v).refl' s⟩

instance [h : κ.HasFiniteSupport] (g : V → W) : (κ.push g).HasFiniteSupport := by
  have fibres : ∀ᶠ w in .cofinite, ∀ v, g v = w → ∀ s t, κ v s t :=
    Filter.eventually_comap.1 (h.1.filter_mono (Filter.comap_cofinite_le g))
  exact ⟨fibres.mono (by simp +contextual)⟩

instance [h : κ.HasFiniteSupport] [h' : κ'.HasFiniteSupport] : (κ.prod κ').HasFiniteSupport :=
  ⟨(h.1.and h'.1).mono fun _ h _ _ => ⟨h.1 .., h.2 ..⟩⟩

instance [Finite ι] {κ : ∀ i, Partitions V (Ξ i)} [h : ∀ i, (κ i).HasFiniteSupport] :
    (pi κ).HasFiniteSupport :=
  ⟨(Filter.eventually_all.2 (h · |>.1)).mono fun _ h _ _ _ => h ..⟩

end Partitions

open Partitions

variable {K : Type} [CommRing K] {V W A Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} {τ : Partitions V A} {μ : Ω → K} {ν : Θ → K}

@[simp] def kron (μ : Ω → K) (ν : Θ → K) (s : Ω × Θ) : K := μ s.1 * ν s.2

@[inherit_doc] scoped infixl:70 " ⊠ " => Tensor.kron

omit [Fintype Ω] [Fintype Θ] in
theorem kron_one (μ : Ω → K) : μ ⊠ (1 : Θ → K) = (μ ·.1) := funext fun _ => mul_one _

open Classical in

@[simps] noncomputable def fibreSum (E : Set (A × Ω)) : (Ω → K) →ₗ[K] A → K where
  toFun μ a := ∑ s with (a, s) ∈ E, μ s
  map_add' := by simp [funext_iff, sum_add_distrib]
  map_smul' := by simp [funext_iff, mul_sum]

noncomputable def images (κ : Partitions V Ω) (μ : Ω → K) (τ : Partitions V A) : Set (A → K) :=
  (fibreSum · μ) '' {E | (τ.prod κ).IsBox E}

def IsSimulatedBy (κ : Partitions V Ω) (μ : Ω → K) (κ' : Partitions V Θ) (ν : Θ → K) : Prop :=
  ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), images (κ.push g) μ τ ⊆ images (κ'.push g) ν τ

namespace IsSimulatedBy

theorem of_injective {h : Ω → Θ} (injective : h.Injective)
    (eq : ∀ s, h s ∈ κ'.boxHull (h '' μ.support) → μ s = ν (h s))
    (onto : ∀ t ∈ ν.support, t ∈ κ'.boxHull (h '' μ.support) → t ∈ Set.range h)
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v (h s) (h s') → κ v s s') :
    IsSimulatedBy κ μ κ' ν := by
  classical
  rintro W A g τ _ ⟨E, box, rfl⟩
  let E' := (τ.prod (κ'.push g)).boxHull (Prod.map id h '' {y ∈ E | μ y.2 ≠ 0})
  have hull {a t} (mem : (a, t) ∈ E') (w) :
      ∃ y ∈ E, μ y.2 ≠ 0 ∧ τ w a y.1 ∧ ∀ v, g v = w → κ' v t (h y.2) := by
    simpa [and_assoc, -Prod.exists] using mem w
  have mem_iff {a s} (ne : μ s ≠ 0) : (a, h s) ∈ E' ↔ (a, s) ∈ E := by
    refine ⟨fun mem => box _ fun w => ?_, fun mem => subset_boxHull ⟨_, ⟨mem, ne⟩, rfl⟩⟩
    obtain ⟨y, hy, ne', row, part⟩ := hull mem w
    exact ⟨y, hy, row, push_apply.2 fun v eq => known v s ne _ ne' (part v eq)⟩
  have near {a t} (mem : (a, t) ∈ E') : t ∈ κ'.boxHull (h '' μ.support) := fun v => by
    obtain ⟨y, -, ne, -, part⟩ := hull mem (g v)
    exact ⟨h y.2, ⟨y.2, ne, rfl⟩, part v rfl⟩
  refine ⟨E', isBox_boxHull, funext fun a => ?_⟩
  calc ∑ t with (a, t) ∈ E', ν t
    _ = ∑ s with (a, h s) ∈ E', ν (h s) := by
      simp only [sum_filter]
      refine (Fintype.sum_of_injective h injective _ _ (fun t outside => ?_) fun _ => rfl).symm
      exact ite_eq_right_iff.2 fun mem => of_not_not fun ne => outside (onto t ne (near mem))
    _ = ∑ s with (a, h s) ∈ E', μ s :=
      sum_congr rfl fun s mem => (eq s (near (mem_filter.1 mem).2)).symm
    _ = ∑ s with (a, s) ∈ E, μ s := sum_congr_of_eq_on_inter (by grind) (by grind) (by simp)

theorem of_eq {ν : Ω → K} (eq : ∀ t ∈ κ.boxHull μ.support, ν t = μ t) : IsSimulatedBy κ μ κ ν :=
  of_injective Function.injective_id (by simpa [eq_comm] using eq) (by simp) fun _ _ _ _ _ => id

theorem of_le_on_support {κ' : Partitions V Ω}
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v s s' → κ v s s') :
    IsSimulatedBy κ μ κ' μ :=
  of_injective Function.injective_id (fun _ _ => rfl) (by simp) known

theorem of_le {κ' : Partitions V Ω} (finer : κ' ≤ κ) : IsSimulatedBy κ μ κ' μ :=
  of_le_on_support fun v _ _ _ _ known => finer v known

theorem of_sum_fiber [DecidableEq Ω] (f : Θ → Ω) (eq : ∀ s, μ s = ∑ t with f t = s, ν t)
    (known : ∀ v, ∀ t ∈ ν.support, ∀ t' ∈ ν.support, κ' v t t' → κ v (f t) (f t')) :
    IsSimulatedBy κ μ κ' ν := by
  classical
  have refined : IsSimulatedBy (fun v => (κ v).comap f) ν κ' ν := of_le_on_support known
  rintro W A g τ _ ⟨E, box, rfl⟩
  refine refined g τ ⟨Prod.map id f ⁻¹' E, box.preimage id _ ?_, funext fun a => ?_⟩
  · simp +contextual [Setoid.comap_rel]
  · simp [eq, sum_fiberwise_eq_sum_filter]

protected theorem sum (μ : Θ → Ω → K) (κ' : Partitions V Θ) :
    IsSimulatedBy κ (∑ i, μ i) (κ.prod κ') fun s => μ s.2 s.1 := by
  classical
  exact of_sum_fiber Prod.fst (by simp [sum_filter, Fintype.sum_prod_type_right])
    fun _ _ _ _ _ => And.left

protected theorem ite {E : Ω → Prop} [DecidablePred E] {v : V} (knows : κ v ≤ .ker E) :
    IsSimulatedBy κ (fun s => if E s then μ s else 0) κ μ := by
  refine of_eq fun t near => ?_
  obtain ⟨s, support, same⟩ := near v
  have kept : E t := (knows same).mpr (ite_ne_right_iff.1 support).1
  simp [kept]

theorem single [DecidableEq Ω] (s : Ω) (γ : K) :
    IsSimulatedBy κ (Pi.single s γ) ⊤ fun _ : Unit => γ :=
  of_sum_fiber (fun _ => s)
    (by simp +contextual [Pi.single_apply, filter_const, apply_ite, eq_comm]) (by simp)

theorem and_of_injective {f : Ω → Θ} (hf : f.Injective) (support : ∀ t, ν t ≠ 0 → t ∈ Set.range f)
    (eq : ∀ s, μ s = ν (f s)) (iff : ∀ v s t, μ s ≠ 0 → μ t ≠ 0 → (κ' v (f s) (f t) ↔ κ v s t)) :
    IsSimulatedBy κ μ κ' ν ∧ IsSimulatedBy κ' ν κ μ := by
  classical
  have extended (t) : ν t = ∑ s with f s = t, μ s := by
    obtain ⟨s, rfl⟩ | outside := em (t ∈ Set.range f)
    · simp [hf.eq_iff, sum_filter, eq]
    · rw [not_not.1 (mt (support t) outside), sum_eq_zero (by grind)]
  exact ⟨of_injective hf (fun s _ => eq s) (fun t ne _ => support t ne)
      fun v s hs t ht => (iff v s t hs ht).1,
    of_sum_fiber f extended fun v s hs t ht => (iff v s t hs ht).2⟩

theorem of_equiv (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (known : ∀ v s s', κ' v (e s) (e s') → κ v s s') : IsSimulatedBy κ μ κ' ν :=
  of_injective e.injective (fun s _ => eq s) (by simp) fun v s _ s' _ => known v s s'

theorem of_forall_exists_sum_eq {κ : Partitions Unit Ω}
    (h : ∀ F : Finset Ω, ∃ G : Finset Θ, ∑ t ∈ G, ν t = ∑ s ∈ F, μ s) : IsSimulatedBy κ μ ⊥ ν := by
  classical
  choose G sum_eq using h
  rintro W A g τ _ ⟨E, box, rfl⟩
  let H := τ.boxHull (Prod.fst '' E)
  let F (c : Quotient (τ (g ()))) : Finset Ω := {s | ∃ b : A, ⟦b⟧ = c ∧ (b, s) ∈ E}
  have slice {a s} : (a, s) ∈ E ↔ a ∈ H ∧ s ∈ F ⟦a⟧ := by
    refine ⟨fun mem => ⟨subset_boxHull ⟨_, mem, rfl⟩, mem_filter.2 ⟨mem_univ s, a, rfl, mem⟩⟩,
      fun ⟨ha, hs⟩ => box (a, s) fun w => ?_⟩
    change ∃ z ∈ E, τ w a z.1 ∧ κ.push g w s z.2
    obtain rfl | ne := eq_or_ne (g ()) w
    · obtain ⟨-, b, same, mem⟩ := mem_filter.1 hs
      exact ⟨(b, s), mem, Quotient.exact same.symm, Setoid.refl' ..⟩
    · obtain ⟨_, ⟨z, mem, rfl⟩, same⟩ := ha w
      exact ⟨z, mem, same, by simp [ne]⟩
  let E' := {z : A × Θ | z.1 ∈ H ∧ z.2 ∈ G (F ⟦z.1⟧)}
  refine ⟨E', fun (a, t) near => ⟨?row, ?entry⟩, funext fun a => ?sum⟩
  case row =>
    refine isBox_boxHull a fun w => ?_
    obtain ⟨⟨b, _⟩, ⟨hb, -⟩, same, -⟩ := near w
    exact ⟨b, hb, same⟩
  case entry =>
    obtain ⟨⟨b, t'⟩, ⟨-, mem : t' ∈ G (F ⟦b⟧)⟩, same, known⟩ := near (g ())
    have part : (⟦a⟧ : Quotient (τ (g ()))) = ⟦b⟧ := Quotient.sound same
    have sample : t = t' := push_apply.1 known () rfl
    exact show t ∈ G (F ⟦a⟧) by rwa [part, sample]
  case sum =>
    by_cases ha : a ∈ H
    ·
      simpa [E', slice, ha] using sum_eq (F ⟦a⟧)
    ·
      simp [E', slice, ha]

theorem trans {Ξ : Type} [Fintype Ξ] {κ'' : Partitions V Ξ} {ξ : Ξ → K}
    (h : IsSimulatedBy κ μ κ' ν) (h' : IsSimulatedBy κ' ν κ'' ξ) : IsSimulatedBy κ μ κ'' ξ :=
  fun _ _ g τ => (h g τ).trans (h' g τ)

protected theorem push (h : IsSimulatedBy κ μ κ' ν) (f : V → W) :
    IsSimulatedBy (κ.push f) μ (κ'.push f) ν :=
  fun _ _ g τ => by simpa only [push_push] using h (g ∘ f) τ

end IsSimulatedBy

end Tensor
