module

public import New.Model.Gaussian.Layout.GHZRate
public import Lib.Compat

@[expose] public section

open Finset Tensor Partitions Filter Topology TopologicalSpace Real
open Fintype (card)

noncomputable section

namespace Gaussian

structure Layout (Ω : Type) : Type where
  support : NonemptyCompacts Plane
  partitionAt : Partitions Plane Ω
  partitionAt_of_notMem {p : Plane} (hp : p ∉ support) (s t : Ω) : partitionAt p s t

namespace Layout

variable {Ω Θ W : Type} (L : Layout Ω) (S : NonemptyCompacts Plane)

@[simps] def on (Y : Plane → Setoid Ω) : Layout Ω where
  support := S
  partitionAt p :=
    ⟨fun s t => p ∈ S → Y p s t, fun _ _ => (Y p).refl' _, fun h hp => (Y p).symm' (h hp),
    fun h h' hp => (Y p).trans' (h hp) (h' hp)⟩
  partitionAt_of_notMem hp _ _ := (absurd · hp)

abbrev discreteOn (Ω : Type) : Layout Ω := on S fun _ => ⊥

@[simps support] def commonRefinement (L L' : Layout Ω) : Layout Ω where
  support := L.support ⊔ L'.support
  partitionAt := L.partitionAt ⊓ L'.partitionAt
  partitionAt_of_notMem hp s t :=
    ⟨L.partitionAt_of_notMem (hp <| .inl ·) s t, L'.partitionAt_of_notMem (hp <| .inr ·) s t⟩

@[simps support] def comap (f : Θ → Ω) : Layout Θ :=
  { L with
    partitionAt p := (L.partitionAt p).comap f
    partitionAt_of_notMem hp _ _ := L.partitionAt_of_notMem hp _ _ }

abbrev refineByFibres (c : Ω → Θ) (S : NonemptyCompacts Plane) : Layout Ω :=
  L.commonRefinement ((discreteOn S Θ).comap c)

abbrev prod (L' : Layout Θ) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (L'.comap Prod.snd)

@[simps support] def pow (n : ℕ) : Layout (Fin n → Ω) :=
  { L with
    partitionAt := .pi fun _ => L.partitionAt
    partitionAt_of_notMem hp _ _ _ := L.partitionAt_of_notMem hp _ _ }

section Knowledge

variable {L} {p : Plane}

@[simp] theorem partitionAt_commonRefinement {L' : Layout Ω} {s t} :
    (L.commonRefinement L').partitionAt p s t ↔ L.partitionAt p s t ∧ L'.partitionAt p s t := .rfl

@[simp] theorem partitionAt_comap {f : Θ → Ω} {s t} :
    (L.comap f).partitionAt p s t ↔ L.partitionAt p (f s) (f t) := .rfl

@[simp] theorem partitionAt_pow {n s t} :
    (L.pow n).partitionAt p s t ↔ ∀ l, L.partitionAt p (s l) (t l) := .rfl

theorem refineByFibres_le_ker {c : Ω → Θ} {S} (hp : p ∈ S) :
    (L.refineByFibres c S).partitionAt p ≤ .ker c :=
  fun _ _ known => known.2 hp

theorem partitionAt_of_mem_imp {s t} (h : p ∈ L.support → L.partitionAt p s t) :
    L.partitionAt p s t :=
  (em _).elim h (L.partitionAt_of_notMem · s t)

end Knowledge

variable {K : Type} [ValuedSeminormedRing K] [Fintype Ω] [Fintype Θ]

abbrev tensorOn (μ : Ω → K) (P : Finset Plane) : TensorClass K Plane :=
  classOf (L.partitionAt.restrict P) μ

def size (F : GeodesicFunctional K) (μ : Ω → K) : ℝ := ⨆ P, F (L.tensorOn μ P)

variable {L S} {L' L'' : Layout Ω} {X : Layout Θ} (F : GeodesicFunctional K) {μ : Ω → K} {ν : Θ → K}
  {P : Finset Plane} {b : ℝ}

@[bound] theorem size_nonneg (L : Layout Ω) (μ : Ω → K) : 0 ≤ L.size F μ :=
  iSup_nonneg fun _ => F.nonneg _

theorem apply_tensorOn_mono {Q : Finset Plane} (h : ∀ p ∈ P, p ∈ L.support → p ∈ Q) :
    F (L.tensorOn μ P) ≤ F (L.tensorOn μ Q) :=
  F.isAsympMonotone.monotone <| IsSimulatedBy.of_le fun p _ _ known => restrict_apply.2 fun hp =>
    partitionAt_of_mem_imp fun mem => restrict_apply.1 known (h p hp mem)

theorem apply_tensorOn_sum_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ Q, F (L.tensorOn (μ i) Q) ≤ b) (P : Finset Plane) :
    F (L.tensorOn (∑ i ∈ s, μ i) P) ≤ b * exp (F.ghzRateOn L.support * log #s) := by
  classical
  obtain ⟨o, ho : o ∈ L.support⟩ := L.support.nonempty
  let Q := insert o {p ∈ P | p ∈ L.support}
  have : Nonempty Q := (insert_nonempty ..).to_subtype
  have inside : ∀ p ∈ Q, p ∈ L.support := by simp [Q, ho]
  calc _ ≤ F (L.tensorOn (∑ i ∈ s, μ i) Q) := apply_tensorOn_mono F (by simp +contextual [Q])
    _ ≤ b * exp (F.ghzRate ((↑) : Q → Plane) * log #s) := F.apply_sum_le _ s hb (h · · Q)
    _ ≤ _ := by grw [F.ghzRate_le_ghzRateOn fun p : Q => inside p p.2]

theorem apply_tensorOn_le_mul_exp (L : Layout Ω) {b : NNReal} (le : ∀ s, abv K (μ s) ≤ b) (P) :
    F (L.tensorOn μ P) ≤ b * exp (F.ghzRateOn L.support * log (card Ω)) := by
  classical
  rw [← univ_sum_single μ]
  refine apply_tensorOn_sum_le F univ _ b.coe_nonneg (fun s _ Q => ?_) P
  grw [F.isAsympMonotone.monotone (IsSimulatedBy.single ..).classOf_le, F.apply_scalar_le, le]

theorem size_le_exp (L : Layout Ω) (integral : ∀ s, abv K (μ s) ≤ 1) :
    L.size F μ ≤ exp (F.ghzRateOn L.support * log (card Ω)) :=
  ciSup_le (by simpa using apply_tensorOn_le_mul_exp F L integral)

theorem apply_tensorOn_le_size (P : Finset Plane) : F (L.tensorOn μ P) ≤ L.size F μ :=
  have ⟨_, le⟩ := Finite.exists_le (abv K ∘ μ)
  le_ciSup ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_mul_exp F L le)⟩ P

theorem size_smul_le (L : Layout Ω) (c : K) (μ : Ω → K) :
    L.size F (c • μ) ≤ abv K c * L.size F μ := ciSup_le fun P => by
  grw [tensorOn, classOf_smul, F.apply_add, F.apply_scalar_le, apply_tensorOn_le_size]
  bound

theorem tendsto_size (L : Layout Ω) (μ : Ω → K) :
    Tendsto (fun P => F (L.tensorOn μ P)) atTop (𝓝 (L.size F μ)) :=
  tendsto_atTop_ciSup (fun _ _ le => apply_tensorOn_mono F fun _ hp _ => le hp)
    ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_size F)⟩

instance : Finite (Setoid Ω) := .of_injective (fun Y => Y.r) fun _ _ => Setoid.eq_iff_rel_eq.2

theorem le_size_of_isSimulatedBy {κ : Partitions Plane Θ} [κ.HasFiniteSupport]
    (h : IsSimulatedBy κ ν L.partitionAt μ) : F (classOf κ ν) ≤ L.size F μ := by
  classical
  obtain ⟨P, support⟩ := κ.exists_restrict_eq
  let Q := P ∪ (Set.finite_range L.partitionAt.invFun).toFinset
  let r (p : Plane) := if p ∈ Q then p else L.partitionAt.invFun (L.partitionAt p)
  have same (p) : r p ∈ Q ∧ L.partitionAt (r p) = L.partitionAt p := by
    unfold r
    split <;> simp_all [Q, Function.apply_invFun_apply]
  have fixed : κ.push r ≤ κ.restrict P :=
    le_push_iff.2 fun p _ _ known => push_apply.1 known p (by simp [r, Q])
  have restricted : L.partitionAt.restrict Q ≤ L.partitionAt.push r :=
    le_push_iff.2 fun p _ _ known => (same p).2.le (restrict_apply.1 known (same p).1)
  have simulated : IsSimulatedBy κ ν (L.partitionAt.restrict Q) μ :=
    .trans (.of_le (fixed.trans_eq support)) (.trans (h.push r) (.of_le restricted))
  exact (F.isAsympMonotone.monotone simulated.classOf_le).trans (apply_tensorOn_le_size F Q)

theorem size_le_of_isSimulatedBy (h : IsSimulatedBy X.partitionAt ν L.partitionAt μ) :
    X.size F ν ≤ L.size F μ :=
  ciSup_le fun _ => le_size_of_isSimulatedBy F (.trans (.of_le le_restrict) h)

theorem comap_le_size {κ : Partitions W Ω} [κ.HasFiniteSupport] {y : W → Plane}
    (h : ∀ v, L.partitionAt (y v) ≤ κ v) : F.comap y (classOf κ μ) ≤ L.size F μ :=
  le_size_of_isSimulatedBy F (.of_le (le_push_iff.2 h))

theorem size_le_of_partitionAt (h : ∀ p s t, L.partitionAt p s t → L'.partitionAt p s t) :
    L'.size F μ ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.of_le h)

theorem size_eq_of_injective {f : Θ → Ω} (hf : f.Injective)
    (support : ∀ s, μ s ≠ 0 → s ∈ Set.range f) (coeff : ∀ t, ν t = μ (f t))
    (known : ∀ p s t, ν s ≠ 0 → ν t ≠ 0 → (L.partitionAt p (f s) (f t) ↔ X.partitionAt p s t)) :
    L.size F μ = X.size F ν :=
  have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective hf support coeff known
  (size_le_of_isSimulatedBy F ge).antisymm (size_le_of_isSimulatedBy F le)

theorem size_ite_le_of_le_ker {E : Ω → Prop} [DecidablePred E] {p : Plane}
    (hE : L.partitionAt p ≤ .ker E) :
    L.size F (fun s => if E s then μ s else 0) ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.ite hE)

theorem size_prod (L : Layout Ω) (X : Layout Θ) (μ : Ω → K) (ν : Θ → K) :
    (L.prod X).size F (μ ⊠ ν) = L.size F μ * X.size F ν := by
  have product (P) : (L.prod X).tensorOn (μ ⊠ ν) P = L.tensorOn μ P + X.tensorOn ν P :=
    classOf_congr (.refl _) (by simp) (by simp [imp_and])
  refine tendsto_nhds_unique (tendsto_size F _ (μ ⊠ ν)) ?_
  simpa [product] using (tendsto_size F L μ).mul (tendsto_size F X ν)

theorem size_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (L : ∀ i, Layout (Ω i)) (μ : ∀ i, Ω i → K) (e : Θ ≃ ∀ i, Ω i)
    (known : ∀ p s t, X.partitionAt p s t ↔ ∀ i, (L i).partitionAt p (e s i) (e t i)) :
    X.size F (fun s => ∏ i, μ i (e s i)) = ∏ i, (L i).size F (μ i) := by
  have product (P) : X.tensorOn (fun s => ∏ i, μ i (e s i)) P = ∑ i, (L i).tensorOn (μ i) P :=
    (classOf_congr e (by simp) (by simp [known, forall_comm (α := ι)])).trans (classOf_pi ..)
  refine tendsto_nhds_unique (tendsto_size ..) ?_
  simpa [product] using tendsto_finsetProd _ fun i _ => tendsto_size F (L i) (μ i)

theorem size_pow (L : Layout Ω) (μ : Ω → K) (n : ℕ) :
    (L.pow n).size F (fun s => ∏ l, μ (s l)) = L.size F μ ^ n :=
  (size_eq_prod F (fun _ : Fin n => L) (fun _ => μ) (.refl _) fun _ _ _ => .rfl).trans (by simp)

section Mean

omit [Fintype Ω] [Fintype Θ]
variable {θ θ' : ℝ} {M M' : Layout Θ}

variable (θ θ' L L') in

@[instance_reducible]
def mean : Partitions Plane Ω :=
  push (fun v : Plane × Plane => L.partitionAt v.1 ⊔ L'.partitionAt v.2) fun v => θ • v.1 + θ' • v.2

theorem mean_le {a b p Y} (eq : θ • a + θ' • b = p) (ha : L.partitionAt a ≤ Y)
    (hb : L'.partitionAt b ≤ Y) : L.mean L' θ θ' p ≤ Y :=
  fun _ _ known => sup_le ha hb (push_apply.1 known (a, b) eq)

theorem mean_le_comap (h : L.mean L' θ θ' ≤ L''.partitionAt) (f : Θ → Ω)
    (left : M.partitionAt ≤ (L.comap f).partitionAt)
    (right : M'.partitionAt ≤ (L'.comap f).partitionAt) :
    M.mean M' θ θ' ≤ (L''.comap f).partitionAt := by
  refine fun p _ _ known => h p (push_apply.2 fun (a, b) eq => ?_)
  exact mean_le eq ((left a).trans (Setoid.comap_monotone f le_sup_left))
    ((right b).trans (Setoid.comap_monotone f le_sup_right)) known

end Mean

theorem size_le_rpow_mul_rpow {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (h : L.mean L' θ θ' ≤ L''.partitionAt) : L''.size F μ ≤ L.size F μ ^ θ * L'.size F μ ^ θ' := by
  refine ciSup_le fun P => ?_
  let Leg := {v : P × Setoid Ω //
    ∃ a b, θ • a + θ' • b = (v.1 : Plane) ∧ L.partitionAt a ≤ v.2 ∧ L'.partitionAt b ≤ v.2}
  choose a b centre left right using fun v : Leg => v.2
  let T := classOf (fun v : Leg => v.1.2) μ
  have sees : L''.tensorOn μ P ≤ T.push (θ • a + θ' • b) := by
    refine IsSimulatedBy.of_le fun p s t same => ?_
    refine restrict_apply.2 fun hp => h p (push_apply.2 fun (x, y) eq => ?_)
    let join : Leg :=
      ⟨(⟨p, hp⟩, L.partitionAt x ⊔ L'.partitionAt y), x, y, eq, le_sup_left, le_sup_right⟩
    exact push_apply.1 same join (centre join)
  calc _ ≤ F.comap (θ • a + θ' • b) T := F.isAsympMonotone.monotone sees
    _ ≤ F.comap a T ^ θ * F.comap b T ^ θ' := F.comap_le_rpow_mul_rpow T a b hθ hθ' add_eq
    _ ≤ _ := by grw [comap_le_size F left, comap_le_size F right] <;> bound

theorem size_sum_le_mul_exp_rate_of_size_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, L.size F (μ i) ≤ b) :
    L.size F (∑ i ∈ s, μ i) ≤ b * exp (F.ghzRateOn L.support * log #s) :=
  ciSup_le <| apply_tensorOn_sum_le F s μ hb fun i hi Q =>
    (apply_tensorOn_le_size F Q).trans (h i hi)

theorem exp_le_size [Nonempty Ω] (discrete : ∀ p ∈ S, L.partitionAt p ≤ ⊥) :
    exp (F.ghzRateOn S * log (card Ω)) ≤ L.size F (1 : Ω → K) := by
  have carried (y : Σ n, Fin (n + 1) → S) :
      exp (F.ghzRate (y.2 · : _ → Plane) * log (card Ω)) ≤ L.size F 1 :=
    (F.comap_ghz ..).ge.trans (comap_le_size F fun i => discrete _ (y.2 i).2)
  have pos : 0 < L.size F 1 := (exp_pos _).trans_le (carried (Classical.arbitrary _))
  rw [← le_log_iff_exp_le pos, GeodesicFunctional.ghzRateOn, iSup_mul_of_nonneg (by positivity)]
  exact ciSup_le fun y => (le_log_iff_exp_le pos).2 (carried y)

theorem size_discreteOn [Nonempty Ω] (S) :
    (discreteOn S Ω).size F 1 = exp (F.ghzRateOn S * log (card Ω)) :=
  (size_le_exp F _ (by simp)).antisymm (exp_le_size F fun _ hp _ _ known => known hp)

theorem size_prod_discreteOn [Nonempty Θ] (L : Layout Ω) (μ : Ω → K) (S) :
    (L.prod (discreteOn S Θ)).size F (fun s => μ s.1) =
      L.size F μ * exp (F.ghzRateOn S * log (card Θ)) := by
  rw [← size_discreteOn, ← size_prod, kron_one]

end Layout

end Gaussian
