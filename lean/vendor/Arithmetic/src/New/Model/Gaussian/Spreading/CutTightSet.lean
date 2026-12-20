module

public import New.Model.Gaussian.Spreading.TightSets

@[expose] public section

open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)

noncomputable section

namespace Gaussian.PointedSpread

open Layout Message Classical

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} {𝒩 : PointedSpread F}

variable {M I : Type} {n : ℕ}

@[simps] def eqOffIndex : Setoid ((I → M) × I) :=
  ⟨fun x y => x.2 = y.2 ∧ ∀ j ≠ x.2, x.1 j = y.1 j, by simp, by grind, by grind⟩

abbrev tableLayout (R B : NonemptyCompacts Plane) : Layout ((I → M) × I) :=
  (on B fun _ => eqOffIndex).refineByFibres Prod.fst R

def insertRow (α : Fin (n + 1)) (u : I → M) (w : Fin n × I → M) : Fin (n + 1) × I → M :=
  Function.uncurry (α.insertNth u w.curry)

section
variable {R B : NonemptyCompacts Plane} {p : Plane} {α α' : Fin (n + 1)} {u u' : I → M}
  {w w' : Fin n × I → M} {i i' : I}

theorem partitionAt_of_insertRow (same : (tableLayout R B).partitionAt p
    (insertRow α u w, α, i) (insertRow α u' w', α, i')) :
    (tableLayout R B).partitionAt p (u, i) (u', i') ∧ (p ∈ R ⊔ B → w = w') := by
  simp [insertRow, funext_iff, Fin.forall_iff_succAbove α] at same ⊢
  tauto

theorem partitionAt_insertRow {γ γ'} (row : p ∈ R ⊔ B → (α, u) = (α', u'))
    (others : (tableLayout R B).partitionAt p (w, γ, i) (w', γ', i')) :
    (tableLayout R B).partitionAt p
      (insertRow α u w, α.succAbove γ, i) (insertRow α' u' w', α'.succAbove γ', i') := by
  refine partitionAt_of_mem_imp fun hp : p ∈ B ⊔ R => ?_
  cases row hp.symm
  simpa [insertRow, funext_iff, Fin.forall_iff_succAbove α] using others

end

variable [Fintype M] [Fintype I]

theorem size_tableLayout_le [F.IsHomogeneous] [DecidableEq I] [Nonempty M]
    {R B : NonemptyCompacts Plane} (convex : Convex ℝ (R ∪ B : Set Plane)) :
    (tableLayout R B).size F (1 : (I → M) × I → 𝓞 K) ≤
      exp (F.ghzRateOn (R ⊔ B) * log (card (I → M)) + F.ghzRateOn B * log (card I) -
        (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) := by
  obtain ⟨C, left, right, sum_le⟩ := NonemptyCompacts.exists_add_le_sup_add convex
  have rates : F.ghzRateOn B - F.ghzRateOn C ≤ F.ghzRateOn (R ⊔ B) - F.ghzRateOn R := by
    linarith [F.ghzRateOn_mono sum_le, F.ghzRateOn_add R B, F.ghzRateOn_add (R ⊔ B) C]
  cases isEmpty_or_nonempty I
  ·
    grw [Subsingleton.elim 1 ((0 : 𝓞 K) • 0), size_smul_le]
    simp [exp_nonneg]
  inhabit I
  let N := (discreteOn R (I → M)).prod (discreteOn B I)
  let J := {j : I // j ≠ default}
  let c : (I → M) × I → J → M := fun (u, i) j => u (Equiv.swap default i j.1)
  have finer (p) : (N.refineByFibres c B).partitionAt p ≤ (tableLayout R B).partitionAt p := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ ⟨⟨table, index : _ → i = i'⟩, others : _ → c (u, i) = c (u', i')⟩
    refine ⟨fun hp => ⟨index hp, fun j (ne : j ≠ i) => show u j = u' j from ?_⟩, table⟩
    simpa [c, ← index hp] using congrFun (others hp) ⟨Equiv.swap default i j, by grind⟩
  calc _ ≤ (N.refineByFibres c B).size F 1 := size_le_of_partitionAt F finer
    _ ≤ N.size F 1 * exp ((F.ghzRateOn B - F.ghzRateOn C) * log (card (J → M))) :=
        size_refineByFibres_le_mul_exp_sub F (le := right) fun _ hp _ _ ⟨table, index⟩ =>
          congrArg c (Prod.ext (table (left hp)) (index (right hp)))
    _ ≤ _ := by
        grw [show N.size F 1 = _ from size_prod_discreteOn F _ 1 B, size_discreteOn, rates]
        simp [J, ← exp_add, Fintype.card_pos]
        linarith

namespace Message

variable (σ : 𝒩.Message (I → M)) (a : 𝒩.Message (Fin (n + 1)))
  (R B : NonemptyCompacts Plane)

abbrev withheld : Layout (σ.Ω × I) :=
  (σ.partitions.spread 𝒩.Q 𝒩.k).twistedProd σ.value (tableLayout R B)

def baseline : ℝ := σ.P + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (card (I → M)) +
  F.ghzRateOn B * log (card I) - (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)

abbrev ExcessLE (x : ℝ) : Prop := (σ.withheld R B).size F (σ.weight ·.1) ≤ exp (σ.baseline R B + x)

variable [Nonempty M]

abbrev hide : 𝒩.Message (Fin (n + 1) × I → M) :=
  ((a.prod σ).prod (bareIndex 𝒩 (Fin n × I → M))).map fun ((α, u), w) => insertRow α u w

variable {R B}

theorem excessLE_of_isTight [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B)) :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) :=
  calc
    _ ≤ ((σ.told (R ⊔ B)).prod (discreteOn B I)).size F (σ.weight ·.1) :=
        size_le_of_partitionAt F (by simp +contextual [or_imp])
    _ ≤ _ := by grw [size_prod_discreteOn, tight _ σ, ← exp_add, baseline, sub_add_cancel]

variable [F.IsHomogeneous]

theorem mul_le_size_ownRow : (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) *
    exp (F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M)))) ≤
      ((σ.hide a).withheld R B).size F fun (s, β, _) =>
        if β = a.value s.1.1 then (σ.hide a).weight s else 0 := by
  let X := (σ.withheld R B).prod (discreteOn (R ⊔ B) (Fin n × I → M))
  let Y := ((σ.partitions.spread 𝒩.Q 𝒩.k).comap fun (_, (ω, _), _) => ω).commonRefinement <|
    (tableLayout R B).comap fun (α, (ω, i), w) => (insertRow (n := n) α (σ.value ω) w, α, i)
  have slice (p α x y) : Y.partitionAt p (α, x) (α, y) → X.partitionAt p x y :=
    fun ⟨old, seen⟩ => (partitionAt_of_insertRow seen).imp_left (⟨old, ·⟩)
  let N := (a.told B).twistedProd a.value Y
  let f : a.Ω × (σ.Ω × I) × (Fin n × I → M) → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (ω₀, (ω, i), w) => (((ω₀, ω), w), a.value ω₀, i)
  calc _ = (a.told B).size F a.weight * X.size F ((σ.weight ·.1) ⊠ 1) := by
        rw [← size_discreteOn, size_prod]
    _ ≤ N.size F (a.weight ⊠ ((σ.weight ·.1) ⊠ 1)) :=
        size_mul_size_le_twisted F (refineByFibres_le_ker B.nonempty.some_mem) slice ..
    _ ≤ (((σ.hide a).withheld R B).comap f).size F (a.weight ⊠ ((σ.weight ·.1) ⊠ 1)) := by
        refine size_le_of_partitionAt F fun p (ω₀, (ω, _), _) (ω₀', (ω', _), _) ⟨old, seen⟩ => ?_
        have legs_a : (a.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω₀ ω₀' :=
          fun q hq => (old q hq).1.1
        have legs_σ : (σ.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω ω' :=
          fun q hq => (old q hq).1.2
        have row : p ∈ B → a.value ω₀ = a.value ω₀' := fun hp => congrArg Prod.fst (seen.1 hp).1
        exact ⟨⟨legs_a, row⟩, legs_σ, seen⟩
    _ = _ := by
        refine (size_eq_of_injective F (f := f) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl).symm
        case inj => exact fun (_, (_, _), _) => by simp +contextual [f]
        case onto => exact fun (((_, _), _), _, _) => by simp +contextual [f, and_assoc]
        case weight => simp [f]

variable [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B))
  (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
include tight convex hR

theorem size_otherRow_le :
    (((σ.hide a).withheld R B).size F fun (s, β, _) =>
      if β = a.value s.1.1 then 0 else (σ.hide a).weight s) ≤
      exp ((σ.hide a).baseline R B + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  let g : (a.Ω × σ.Ω) × (Fin n × I → M) × Fin n × I → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (z, w, γ, i) => ((z, w), (a.value z.1).succAbove γ, i)
  set V := F.ghzRateOn
  set s := V (R ⊔ B) - 𝒩.𝒱.massCoeff
  have rows : log (card (Fin n × I)) ≤ log (card (Fin (n + 1) × I)) :=
    log_natCast_le_log_natCast (by simp [add_mul])
  calc _ = (((σ.hide a).withheld R B).comap g).size F ((a.prod σ).weight ⊠ 1) := by
        refine size_eq_of_injective F (f := g) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl
        case inj => exact fun (_, _, _, _) => by simp +contextual [g]
        case onto =>
          exact fun ((_, _), _, _) => by simp +contextual [g, Fin.exists_succAbove_eq_iff]
        case weight => simp [g]
    _ ≤ ((a.prod σ).told (R ⊔ B)).size F (a.prod σ).weight * (tableLayout R B).size F 1 := by
        refine (size_le_of_partitionAt F ?_).trans_eq (size_prod ..)
        rintro p _ _ ⟨⟨old, value⟩, others⟩
        have copied := partitionAt_spread_bareIndex (others.2 <| hR ·)
        exact ⟨fun q hq => ⟨old q hq, copied q hq⟩, partitionAt_insertRow value others⟩
    _ ≤ exp (a.P + σ.P + s * log (card (Fin (n + 1) × (I → M)))) *
          exp (V (R ⊔ B) * log (card (Fin n × I → M)) + V B * log (card (Fin (n + 1) × I)) -
            (V (R ⊔ B) - V R) * log (card M)) := by
        grw [tight _ (a.prod σ), size_tableLayout_le convex, rows] <;> bound
    _ = _ := by
        simp [s, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring

variable (costly : exp (a.P + F.ghzRateOn B * log (n + 1) +
  (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)) ≤ (a.told B).size F a.weight)
include costly

theorem excessLE_of_hide {x : ℝ} (large : (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1) ≤ x)
    (all : (σ.hide a).ExcessLE R B (x + 1)) : σ.ExcessLE R B x := by
  set E := spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)
  set z := a.P + F.ghzRateOn B * log (n + 1) + (F.ghzRateOn E * log 2 + 1)
  set τ := σ.hide a
  let w := F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M))
  rw [ExcessLE, ← mul_le_mul_iff_left₀ (exp_pos w), ← mul_le_mul_iff_right₀ (exp_pos z)]
  calc exp z * ((σ.withheld R B).size F (σ.weight ·.1) * exp w)
    _ ≤ (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) * exp w) :=
        mul_le_mul_of_nonneg_right costly (by bound)
    _ ≤ (τ.withheld R B).size F fun (s, β, _) => if β = a.value s.1.1 then τ.weight s else 0 :=
        σ.mul_le_size_ownRow a
    _ ≤ exp (τ.baseline R B + (x + 1)) * exp (F.ghzRateOn E * log 2) :=
        size_ite_le_of_compl F all <| (σ.size_otherRow_le a tight convex hR).trans <|
          exp_le_exp.2 (by linarith)
    _ = _ := by
        simp [τ, w, z, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring

theorem excessLE_of_costly :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  set y := (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)
  have lower (j : ℕ) (bound : ∀ (J : Type) [Fintype J] [Nonempty J] (τ : 𝒩.Message (J → M)),
      τ.ExcessLE R B (y + j)) : σ.ExcessLE R B y := by
    induction j with
    | zero => simpa using bound I σ
    | succ j ih =>
      refine ih fun J _ _ τ => τ.excessLE_of_hide a tight convex hR costly (by simp [y]) ?_
      simpa [add_assoc] using bound _ (τ.hide a)
  obtain ⟨j, large⟩ := exists_nat_ge ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M) - y)
  exact lower j fun _ _ _ τ => (τ.excessLE_of_isTight tight).trans (exp_le_exp.2 (by linarith))

end Message

theorem IsTight.hasPrice_of_not_isTight [F.IsHomogeneous] {R B : NonemptyCompacts Plane}
    (tight : 𝒩.IsTight (R ⊔ B)) (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
    (loose : ¬𝒩.IsTight R) : 𝒩.HasPrice B (F.ghzRateOn B) := by
  refine .of_le_add (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)
    fun A _ _ a => le_of_not_ge fun costly => loose ?_
  obtain ⟨n, values⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := A))
  let a' := a.map (Fintype.equivFinOfCardEq values)
  have finer : (a.told B).size F a.weight ≤ (a'.told B).size F a.weight :=
    size_le_of_partitionAt F (by simp +contextual [a'])
  refine .of_le_add ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) fun M _ _ c => ?_
  let σ := c.map (Function.const Unit)
  calc (c.told R).size F c.weight
    _ ≤ (σ.withheld R B).size F (σ.weight ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv (Equiv.prodPUnit _).symm (fun _ => rfl) (by simp +contextual [σ])
    _ ≤ _ := σ.excessLE_of_costly a' tight convex hR (by simpa [values] using costly.trans finer)
    _ = _ := by
        simp [σ, Message.baseline]
        ring

end Gaussian.PointedSpread
