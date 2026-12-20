module

public import Lib.Convex.SecondOrder
public import New.Model.Geodesic.ValuedPoints.AdelicLogBounds
public import New.Model.Geodesic.ValuedPoints.ExactMetric
public import New.Model.Geodesic.ValuedPoints.Weave

@[expose] public section

open Finset Filter Function Real BigOperators NumberField
open Fintype (card)
open scoped Pointwise

namespace Tensor

open TensorClass AddSubmonoid

variable {K P A : Type} [Field K] [NumberField K] [Fintype A] {𝒱 : WeightedValuedPoints K}
  {C : Set (TensorClass (𝓞 K) P × ℝ)} {s : TensorClass (𝓞 K) P} {x δ : ℝ}

def positionwiseLogBounds (D : A → Set (TensorClass (𝓞 K) P × ℝ)) :
    Set (TensorClass (𝓞 K) (A → P) × ℝ) :=
  {q | ∃ x : A → ℝ, (∀ a, (.push (· a) q.1, x a) ≼ D a) ∧ ∑ a, x a = q.2}

theorem positionwiseLogBounds_add_subset {D D' : A → Set (TensorClass (𝓞 K) P × ℝ)} :
    positionwiseLogBounds D + positionwiseLogBounds D' ⊆ positionwiseLogBounds (D + D') := by
  rintro _ ⟨_, ⟨x, costs, eq⟩, _, ⟨x', costs', eq'⟩, rfl⟩
  exact ⟨x + x', fun a => by simpa using (costs a).add (costs' a),
    by simp [sum_add_distrib, eq, eq']⟩

variable (𝒱 P A) in

noncomputable def wordBounds :
    AddSubmonoid (TensorClass (𝓞 K) (A → P) × ℝ × (A → Set (TensorClass (𝓞 K) P × ℝ))) where
  carrier := {(S, x, D) | (S, x) ≼ 𝒱.adelicLogBounds (positionwiseLogBounds D)}
  zero_mem' := isAsympRestriction_of_mem
    (𝒱.zero_mem_adelicLogBounds ⟨0, fun _ => isAsympRestriction_of_mem (by simp), by simp⟩)
  add_mem' := fun {_ _} hp hq => (IsAsympRestriction.add hp hq).mono <| Set.add_subset_iff.2
    fun _ hu _ hv => 𝒱.add_mem_adelicLogBounds hu hv positionwiseLogBounds_add_subset

open MeasureTheory ProbabilityTheory in

theorem isAsympRestriction_of_mem_wordBounds [Nonempty A]
    (h : (.push (const A) s, card A * x, const A C) ∈ wordBounds P A 𝒱)
    (small : 𝒱.massCoeff ≤ card A * δ) : IsAsympRestriction δ {(s, x)} C := by
  suffices below : IsAsympRestriction δ {(s, x)} {r | r ≼ C} from below.trans fun _ => id
  let t := (card A : ℝ)⁻¹
  have exponent : t * 𝒱.massCoeff ≤ δ := (inv_mul_le_iff₀ (by positivity)).2 small
  have scaled : IsAsympRestriction δ {(.push (const A) s, x)}
      (scaleLogBound (𝓞 K) _ t '' positionwiseLogBounds (const A C)) := by
    simpa [t] using (𝒱.isAsympRestriction_massCoeff_of_adelicLogBounds h).scale
      (by positivity) exponent
  let : MeasurableSpace A := ⊤
  refine scaled.of_outcomes (uniformOn .univ) (ev := fun a => (· a)) (fun _ => rfl) ?_
  rintro _ ⟨q, ⟨y, costs, eq⟩, rfl⟩
  have mean : ∫ a, y a ∂uniformOn .univ = t * q.2 := by
    simp [integral_fintype, measureReal_def, uniformOn_univ, ← eq, mul_sum, t]
  exact ⟨y, .of_finite, mean, costs, Set.toFinite _⟩

theorem Functional.le_exp_of_forall_mem_wordBounds (F : Functional (𝓞 K) P) (hC : C.Finite)
    (valued : C ⊆ F.logBounds) (c : ℝ)
    (h : ∀ (A : Type) [Fintype A], c ≤ card A → ∃ T > (0 : ℕ),
      (.push (const A) (T • s), card A * (T • x), const A (T • C)) ∈ wordBounds P A 𝒱) :
    F s ≤ exp x := by
  suffices rel : (s, x) ≼ insert 0 C from
    (F.isAsympMonotone.le_exp rel (Set.insert_subset (zero_mem F.logBounds) valued) :)
  refine .of_forall_pos (hC.insert 0) fun δ hδ => ?_
  obtain ⟨n, large⟩ := exists_nat_ge (max (𝒱.massCoeff / δ) c)
  let A := Fin (n + 1)
  obtain ⟨small, long⟩ : 𝒱.massCoeff ≤ card A * δ ∧ c ≤ card A := by
    simpa only [max_le_iff, div_le_iff₀ hδ] using large.trans (by simp [A])
  obtain ⟨T, pos, power⟩ := h A long
  exact .of_nsmul_of_finite (isAsympRestriction_of_mem_wordBounds power small) pos hC

theorem sum_push_update_mem_wordBounds [DecidableEq A] (cheap : (s, x) ≼ 𝒱.adelicLogBounds C) (u) :
    (∑ a, .push (update u a) s, card A * x, const A C) ∈ wordBounds P A 𝒱 := by
  have moved (a q) (hq : q ∈ C) :
      (.push (update u a) q.1, q.2) ∈ positionwiseLogBounds (Pi.single a C) := by
    refine ⟨Pi.single a q.2, fun a' => ?_, by simp⟩
    obtain rfl | ne := eq_or_ne a' a
    ·
      simpa [push_push, comp_def, ← Function.id_def] using isAsympRestriction_of_mem hq
    ·
      simpa [push_push, comp_def, ne] using! push_const_isAsympRestriction_scalar_one ..
  have copy (a) : (.push (update u a) s, x, Pi.single a C) ∈ wordBounds P A 𝒱 :=
    isAsympRestriction_push cheap fun _ priced => 𝒱.push_mem_adelicLogBounds priced (moved a)
  simpa [← prod_mk_sum, univ_sum_single fun _ => C] using! sum_mem fun a (_ : a ∈ univ) => copy a

theorem mem_wordBounds_of_forall_mem {S : TensorClass (𝓞 K) (A → P)} {h} {y : A → ℝ}
    (mass_le : S.mass ≤ exp h) (shown : ∀ a, (.push (· a) S, y a) ∈ C) :
    (S, ∑ a, y a + 𝒱.massCoeff * h, const A C) ∈ wordBounds P A 𝒱 :=
  isAsympRestriction_of_mem (𝒱.add_massCoeff_mul_mem_adelicLogBounds
    ⟨y, (isAsympRestriction_of_mem <| shown ·), rfl⟩ mass_le)

section Weaving

variable (F : Functional (𝓞 K) P) {B : Type} [Fintype B] {p q start stop : B → P}
  {ℓ : B → ℝ}
  (through : ∀ b, ∀ x ∈ Set.range p ∪ .range q, F.dist (start b) x + F.dist x (stop b) ≤ ℓ b)
  (along : ∀ b, F.dist (start b) (p b) + F.dist (p b) (q b) + F.dist (q b) (stop b) ≤ ℓ b)
include through along

theorem Functional.exists_finite_logBounds_wires [DecidableEq B] :
    let bound (c x) := (∑ b, (wire (𝓞 K) (start b) (if c = b then p b else x) +
      wire (𝓞 K) (if c = b then q b else x) (stop b)), (∑ b, ℓ b - F.dist (p c) (q c)) * log 2)
    ∃ C ⊆ ↑F.logBounds, Set.Finite C ∧ ∀ c, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ C := by
  intro bound
  suffices valid : ∀ c ∈ Set.univ, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ F.logBounds from
    ⟨_, Set.image2_subset_iff.2 valid, .image2 bound Set.finite_univ (Set.toFinite _),
      fun _ _ => Set.mem_image2_of_mem trivial⟩
  intro c _ x hx
  have pair (b) : F.dist (start b) (if c = b then p b else x) +
      F.dist (if c = b then q b else x) (stop b) ≤
        ℓ b - if c = b then F.dist (p b) (q b) else 0 := by
    split_ifs
    · linarith [along b]
    · linarith [through b x hx]
  simpa [bound, ← exp_add, ← exp_sum, ← add_mul, ← sum_mul, log_pos] using
    sum_le_sum fun b (_ : b ∈ univ) => pair b

open Weave Arrangement

variable
  (cheap : (∑ b, wire (𝓞 K) (p b) (q b),
    (∑ b, F.dist (p b) (q b) - 2 * card B) * log 2) ≼ F.adelicLogBounds 𝒱)
include cheap

theorem Functional.exists_finite_jumps_add_moves_mem [DecidableEq B] :
    ∃ D ⊆ ↑F.logBounds, Set.Finite D ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A], 2 * card B * 𝒱.massCoeff ≤ card A →
      ∀ ω : Arrangement A B,
      let jumps := ∑ b, (wire (𝓞 K) (const A (start b)) (ω.pathEnd p q b (p b)) +
        wire (𝓞 K) (ω.pathEnd p q b (q b)) (const A (stop b)))
      let moves := ∑ a, .push (update (ω.word p q) a) (∑ b, wire (𝓞 K) (p b) (q b))
      let len (b) := F.dist (p b) (q b)
      let surplus := card A * ∑ b, len b - card B * ∑ a, len (ω.colour a)
      (card B • jumps + moves, (card A * (card B * (∑ b, ℓ b - 1)) + surplus) * log 2, const A D) ∈
        wordBounds P A 𝒱 := by
  obtain ⟨goods, valued, finite, enough⟩ := 𝒱.exists_finite_of_isAsympRestriction cheap
  obtain ⟨C, short, hC, shown⟩ := F.exists_finite_logBounds_wires through along
  refine ⟨card B • C + goods, add_subset (nsmul_subset short) valued, (hC.nsmul _).add finite, ?_⟩
  intro A _ _ large ω jumps moves len surplus
  set L := ∑ b, ℓ b
  let x := ∑ a, (L - len (ω.colour a)) * log 2 + 𝒱.massCoeff * ∑ _ : B, (log 2 + log 2)
  have jumped : (jumps, x, const A C) ∈ wordBounds P A 𝒱 := by
    refine mem_wordBounds_of_forall_mem ?mass fun a => ?projection
    case mass => exact mass_sum_le_exp fun _ => mass_add_le_exp (mass_wire_le ..) (mass_wire_le ..)
    have ends : ω.word p q a ∈ Set.range p ∪ .range q := by
      unfold word
      split_ifs <;> simp
    simpa [jumps, pathEnd] using shown (ω.colour a) _ ends
  let y := card A * ((∑ b, len b - 2 * card B) * log 2)
  have moved : (moves, y, const A goods) ∈ wordBounds P A 𝒱 :=
    sum_push_update_mem_wordBounds enough _
  have both : (card B • jumps + moves, card B • x + y, const A (card B • C + goods)) ∈
      wordBounds P A 𝒱 := (add_mem (nsmul_mem jumped (card B)) moved :)
  refine isAsympRestriction_mono both le_rfl ?_
  calc card B • x + y
    _ = (card B * (card A * (L - 2) + 2 * card B * 𝒱.massCoeff) + surplus) * log 2 := by
        simp [x, y, surplus, ← sum_mul]
        ring
    _ ≤ (card B * (card A * (L - 2) + card A) + surplus) * log 2 := by gcongr
    _ = _ := by ring

theorem Functional.sum_dist_le_sum_sub_one [Nonempty B] :
    ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
  classical
  suffices woven : F (card B • ∑ b, wire (𝓞 K) (start b) (stop b)) ≤
      exp (card B * (∑ b, ℓ b - 1) * log 2) by
    simpa [← exp_sum, ← exp_nat_mul, ← sum_mul, log_pos, mul_assoc, Fintype.card_pos] using woven
  obtain ⟨D, bounds, hD, each⟩ := F.exists_finite_jumps_add_moves_mem through along cheap
  refine F.le_exp_of_forall_mem_wordBounds (𝒱 := 𝒱) hD bounds (2 * card B * 𝒱.massCoeff)
    fun A _ large => ?_
  let Ω := Arrangement A B
  have product := sum_mem fun (ω : Ω) (_ : ω ∈ univ) => each A large ω
  simp only [← prod_mk_sum, sum_const] at product
  refine ⟨card Ω, Fintype.card_pos, isAsympRestriction_mono product ?joined (le_of_eq ?balanced)⟩
  case joined =>
    rw [sum_add_distrib, ← smul_sum]
    simpa [smul_comm (card Ω)] using card_nsmul_sum_le_sum_jumps_add_moves p q
      (wire_le_add_wire (𝓞 K)) (fun b => const A (start b)) fun b => const A (stop b)
  case balanced =>
    let len (b) := F.dist (p b) (q b)
    have colours : card B * ∑ ω : Ω, ∑ a, len (ω.colour a) = card Ω * (card A * ∑ b, len b) := by
      simpa using card_nsmul_sum_colour (A := A) len
    simp [← sum_mul, sum_add_distrib, ← mul_sum, len, colours]
    ring

end Weaving

namespace GeodesicFunctional

variable {F : GeodesicFunctional (𝓞 K)}

theorem push_add_mem_adelicLogBounds (q) (hq : q ∈ F.adelicLogBounds 𝒱) (a) :
    (.push (· + a) q.1, q.2) ∈ F.adelicLogBounds 𝒱 :=
  𝒱.push_mem_adelicLogBounds hq fun z hz => by simpa [F.comap_add_const] using hz

theorem wire_mem_adelicLogBounds (v) :
    Functional.lengthBound (𝓞 K) (F.norm v + 𝒱.massCoeff) v ∈ F.adelicLogBounds 𝒱 := by
  rw [Functional.lengthBound, add_mul]
  exact 𝒱.add_massCoeff_mul_mem_adelicLogBounds (by simp [F.dist_eq_norm_sub]) (mass_wire_le ..)

theorem isLong_adelicLogBounds :
    Functional.IsLong (O := 𝓞 K) F.norm (F.adelicLogBounds 𝒱) 2 := by
  intro B _ p v
  wlog nonempty : Nonempty B generalizing B p v
  ·
    obtain ⟨f, hf, -⟩ := this Unit 0 0 inferInstance
    have : IsEmpty B := not_nonempty_iff.1 nonempty
    exact ⟨f, hf, by simp⟩
  by_contra! contra
  let q := p + v
  let U := F.adelicLogBounds 𝒱
  let L := ∑ b, F.dist (p b) (q b) - 2 * card B
  have short (f : Functional (𝓞 K) Plane) (below : U ≤ f.logBounds) :
      ∑ b, f.dist (p b) (q b) < L := by
    simpa [L, q, F.dist_eq_norm_sub, mul_comm] using
      contra f fun c y hy => below (push_add_mem_adelicLogBounds y hy c)
  have bounded (a) : ∃ x, (a, x) ≼ U := ⟨_, isAsympRestriction_of_mem
    (𝒱.add_massCoeff_mul_mem_adelicLogBounds (le_exp_log (F a) :) (le_exp_log a.mass))⟩
  have cheap : (∑ b, wire (𝓞 K) (p b) (q b), L * log 2) ≼ U := by
    refine rel_of_forall_lt bounded fun f below => ?_
    show f (∑ b, wire (𝓞 K) (p b) (q b)) < exp (L * log 2)
    simpa [← exp_sum, ← sum_mul, log_pos] using short f below
  obtain ⟨η, pos, small⟩ : ∃ η > (0 : ℝ), card B * η < 1 :=
    exists_pos_mul_lt one_pos _
  have far (b) : ∃ s t, ∀ x ∈ Set.range p ∪ .range q,
      F.dist s x + F.dist x (x + v b) + F.dist (x + v b) t ≤ F.dist s t + η := by
    simpa only [F.dist_eq_norm_sub, add_sub_cancel_left] using
      F.norm.exists_nearly_straight_paths (v b) (Set.toFinite _) pos
  choose start stop straight using far
  let ℓ (b) := F.dist (start b) (stop b) + η
  have woven : ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
    refine F.sum_dist_le_sum_sub_one (fun b x hx => ?through) (fun b => ?along) cheap
    case through =>
      grw [F.dist_triangle x (x + v b) (stop b), ← add_assoc, straight b x hx]
    case along => exact straight b (p b) (.inl ⟨b, rfl⟩)
  have large : 1 ≤ card B * η := by simpa [ℓ, sum_add_distrib, add_sub_assoc] using woven
  exact small.not_ge large

end GeodesicFunctional

end Tensor
