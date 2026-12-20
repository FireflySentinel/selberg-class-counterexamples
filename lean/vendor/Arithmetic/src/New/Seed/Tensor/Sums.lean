module

public import Lib.Entropy.MethodOfTypes
public import New.Seed.Tensor.AsymptoticRestriction

@[expose] public section

open Finset Real Discrete MulAction NumberField
open scoped Pointwise

namespace Tensor

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {κ : Partitions V Ω}

theorem scalar_isAsympRestriction {γ : K} {x} (small : abv K γ ≤ exp x) :
    ((scalar γ : TensorClass K V), x) ≼ {0} := by
  refine .of_polynomial (by simp) 0 fun k => ?_
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, ← classOf_pow]
  refine .singleton_zero_of_card_le (by simp) fun _ => ?_
  simpa [exp_nat_mul] using pow_le_pow_left₀ (by simp) small k

section Words

variable {ι : Type} [Fintype ι] [Finite V] {μ : ι → Ω → K}

omit [Finite V] in
open Classical in

theorem isSimulatedBy_pow_ite_rearrangements {k} (v : Fin k → ι) :
    let ν (z : (Fin k → Ω) × rearrangements v) := ∏ l, μ (v l) (z.1 l)
    let ν' (s : Fin k → Ω × ι) :=
      if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
    IsSimulatedBy ((pi fun _ => κ).prod ⊥) ν (pi fun _ => κ.prod ⊥) ν' ∧
      IsSimulatedBy (pi fun _ => κ.prod ⊥) ν' ((pi fun _ => κ).prod ⊥) ν := by
  intro ν ν'
  choose σ (hσ : ∀ w, σ w • v = w.1) using fun w : rearrangements v => w.2
  let f : (Fin k → Ω) × rearrangements v → Fin k → Ω × ι := fun (x, w) l => ((σ w • x) l, w.1 l)
  have related (r : Ω → Ω → Prop) (x x' : Fin k → Ω) (w w' : rearrangements v) :
      (∀ l, r ((σ w • x) l) ((σ w' • x') l) ∧ w.1 l = w'.1 l) ↔ (∀ l, r (x l) (x' l)) ∧ w = w' := by
    rw [forall_and, ← funext_iff, Subtype.val_inj, and_congr_left_iff]
    rintro rfl
    exact (σ w)⁻¹.forall_congr_right (q := fun l => r (x l) (x' l))
  have injective : f.Injective := fun (x, w) (x', w') eq => by
    simpa [f, funext_iff, related Eq] using eq
  have support (s) (ne : ν' s ≠ 0) : s ∈ Set.range f := by
    let w : rearrangements v := ⟨Prod.snd ∘ s, orbit_eq_iff.1 (ite_ne_right_iff.1 ne).1⟩
    exact ⟨((σ w)⁻¹ • Prod.fst ∘ s, w), by simp [f, w]⟩
  have weight (x w) := calc ν (x, w)
    _ = ∏ l, μ ((σ w • v) l) ((σ w • x) l) :=
        (Equiv.prod_comp (σ w)⁻¹ fun l => μ (v l) (x l)).symm
    _ = ν' (f (x, w)) := by simp [ν', f, hσ, Function.comp_def, orbit_eq_iff.2 w.2]
  exact IsSimulatedBy.and_of_injective injective support (Prod.forall.2 weight)
    fun p (x, w) (x', w') _ _ => related (κ p) x x' w w'

theorem classOf_sum_isAsympRestriction [Nonempty V] (x : ℝ) :
    (classOf κ (∑ i, μ i), x) ≼ Set.range fun i => (classOf κ (μ i) + ghz ι, x) := by
  classical
  let ν (s : Ω × ι) := μ s.2 s.1
  set B := Set.range fun i => (classOf κ (μ i) + ghz ι, x)
  suffices rel : (classOf (κ.prod ⊥) ν, x) ≼ B from
    isAsympRestriction_mono rel (IsSimulatedBy.sum μ ⊥) le_rfl
  refine .of_polynomial (Set.toFinite _) (Fintype.card ι) fun k => ?_
  let part (n) (s : Fin k → Ω × ι) := if rearrangements (Prod.snd ∘ s) = n then ∏ l, ν (s l) else 0
  let types := univ.image (rearrangements : (Fin k → ι) → _)
  have sum_eq : (fun s => ∏ l, ν (s l)) = ∑ n ∈ types, (1 : K) • part n :=
    funext fun s => by simp [part, types]
  have few : #types ≤ (k + 1) ^ Fintype.card ι := card_image_le_of_smul orbit_smul
  let b (ω : Fin k → ι) (l) := classOf κ (μ (ω l))
  have below (ω) := calc classOf (pi fun _ => κ.prod ⊥) (part (rearrangements ω))
    _ ≤ ∑ l, b ω l + ghz (rearrangements ω) := by
        rw [← classOf_pi, ghz, ← classOf_prod, kron_one]
        exact (isSimulatedBy_pow_ite_rearrangements ω).2.classOf_le
    _ ≤ ∑ l, b ω l + ghz (Fin k → ι) := by
        gcongr
        exact ghz_mono (set_fintype_card_le_univ _)
    _ = ∑ l, (b ω l + ghz ι) := by simp [sum_add_distrib, nsmul_ghz]
  have product (ω) : (∑ l, (b ω l + ghz ι), k • x) ∈ k • B :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨ω l, rfl⟩, by simp [b, ← prod_mk_sum]⟩
  rw [Prod.smul_mk, ← classOf_pow, sum_eq]
  exact .sum_smul (by grw [few, ← le_exp_log]) (forall_mem_image.2 fun ω _ =>
    ⟨_, product ω, below ω, by simpa using log_natCast_nonneg ((k + 1) ^ Fintype.card ι)⟩)

end Words

variable {μ : Ω → K}

theorem ghz_unit_le_two_pow {N : ℕ} (short : Fintype.card Ω < 2 ^ N) :
    ghz Ω ≤ classOf (⊥ : Partitions Unit (Fin N)) fun i => (2 ^ i.1 : K) := by
  rw [ghz]
  refine IsSimulatedBy.of_forall_exists_sum_eq fun F => ?_
  obtain ⟨digit, eq⟩ := finFunctionFinEquiv.surjective ⟨#F, (card_le_univ F).trans_lt short⟩
  have expansion : ∑ i, (digit i).1 * 2 ^ i.1 = #F := congrArg Fin.val eq
  refine ⟨univ.filter (digit · = 1), ?_⟩
  have term (d : Fin 2) (a : K) : (if d = 1 then a else 0) = d.1 * a := by fin_cases d <;> simp
  simp [sum_filter, term, ← expansion]

theorem ghz_unit_isAsympRestriction_scalar_one : ((ghz Ω : TensorClass K Unit), 0) ≼ {0} := by
  let d := Fintype.card Ω
  refine .of_polynomial (by simp) d fun k => ?_
  set e := log ((k + 1) ^ d : ℕ)
  have short : Fintype.card (Fin k → Ω) < 2 ^ (d * k + 1) := by
    grw [← Nat.pow_lt_pow_succ one_lt_two, pow_mul, ← d.lt_two_pow_self, Fintype.card_pi_const]
  have few : Fintype.card (Fin (d * k + 1)) ≤ exp e := by
    grw [← le_exp_log]
    simpa [add_comm] using one_add_mul_le_pow (a := (k : ℝ)) (by linarith) d
  have integral (i : Fin (d * k + 1)) : abv K (2 ^ i.1) ≤ exp (0 + e) :=
    le_trans (mod_cast abv_intCast_le_one (K := K) (2 ^ i.1)) (one_le_exp (by positivity))
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, nsmul_ghz, nsmul_zero]
  exact (ImagesInHull.singleton_zero_of_card_le few integral).mono_left (ghz_unit_le_two_pow short)

theorem single_isAsympRestriction_scalar_one [κ.HasFiniteSupport] {ρ : ℝ}
    (small : ∀ s, abv K (μ s) ≤ exp ρ) (w : W) : (classOf (κ.push fun _ => w) μ, ρ) ≼ {0} := by
  classical
  let κ' := κ.push fun _ => ()
  let term (s) := classOf κ' (Pi.single s (μ s))
  have entry (s) : (term s, ρ) ≼ {0} :=
    isAsympRestriction_mono (scalar_isAsympRestriction (small s)) (IsSimulatedBy.single ..) le_rfl
  have labelled (s) : (term s + ghz Ω, ρ) ≼ {0} := by
    simpa using (entry s).add (ghz_unit_isAsympRestriction_scalar_one (Ω := Ω))
  have vector : (classOf κ' μ, ρ) ≼ {0} := by
    rw [← univ_sum_single μ]
    exact (classOf_sum_isAsympRestriction ρ).trans (Set.forall_mem_range.2 labelled)
  simpa [κ', push_classOf_eq] using! isAsympRestriction_push (ρ := fun _ => w)
    (C := {0}) vector (by simp)

theorem TensorClass.exists_push_const_rel_scalar_one (a : TensorClass K V) (w : W) :
    ∃ ρ, (push (fun _ => w) a, ρ) ≼ {0} := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨b, bound⟩ := Finite.exists_le fun s => (abv K (T.weight s) : ℝ)
  exact ⟨log b, single_isAsympRestriction_scalar_one (fun s => (bound s).trans (le_exp_log b)) w⟩

theorem TensorClass.push_const_isAsympRestriction_scalar_one {K : Type} [Field K] [NumberField K]
    (a : TensorClass (𝓞 K) V) (w : W) : (push (fun _ => w) a, 0) ≼ {0} := by
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  exact single_isAsympRestriction_scalar_one
    (fun _ => by simpa using! Valuation.one_apply_le_one _) w

end Tensor
