module

public import New.Model.Gaussian.Layout.Comparison

@[expose] public section

open Tensor Real MulAction Partitions TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω M Γ : Type} [Field K] [NumberField K] [Fintype Ω]
  (F : GeodesicFunctional (𝓞 K)) {L : Layout Ω} {μ : Ω → 𝓞 K} {c : Ω → M} {o : Plane}
  {A B : NonemptyCompacts Plane}

@[fun_prop] theorem continuous_size_refineByFibres :
    Continuous fun S => (L.refineByFibres c S).size F μ := by
  refine continuous_of_convexOn (fun _ => size_nonneg ..) (fun S T le => ?monotone)
    (convexOn_size F fun S T a b sum p s t known => ⟨?old, fun hp => ?told⟩)
  case monotone =>
    exact size_le_of_partitionAt F fun _ _ _ known => ⟨known.1, fun hp => known.2 (le hp)⟩
  case old => exact mean_le (Convex.combo_self sum p) inf_le_left inf_le_left known
  case told =>
    obtain ⟨x, hx, y, hy, eq⟩ := mem_smul_add_smul.1 hp
    exact mean_le (Y := .ker c) eq (refineByFibres_le_ker hx) (refineByFibres_le_ker hy) known

variable [F.IsHomogeneous]

omit [Fintype Ω] in
variable (L c) in

abbrev twistedProd {Θ : Type} (Y : Layout (M × Θ)) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (Y.comap (.map c id))

section Twisted

variable (knows : L.partitionAt o ≤ .ker c) {Θ : Type} [Fintype Θ] {X : Layout Θ}
  {Y : Layout (M × Θ)} (slice : ∀ p a x y, Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y)
  (μ : Ω → 𝓞 K) (ν : Θ → 𝓞 K)
include knows slice

theorem size_mul_size_le_twisted_of_shrunk {θ : ℝ} (pos : 0 < θ) (le_one : θ ≤ 1)
    (near : ∀ p ∈ θ • X.support + (1 - θ) • {o}, L.partitionAt p ≤ .ker c) :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F (μ ⊠ ν) := by
  set T := L.twistedProd c Y
  obtain zero | L_pos := (size_nonneg F L μ).eq_or_lt'
  · simp [zero, size_nonneg]
  let shrink (q : Plane) := θ • q + (1 - θ) • o
  let X' := on (θ • X.support + (1 - θ) • {o}) (X.partitionAt.push shrink)
  have dilated : X.size F ν ^ θ ≤ X'.size F ν :=
    rpow_le_size_of_smul_add F pos _ fun q x y known => partitionAt_of_mem_imp fun hq =>
      push_apply.1 (known (mem_smul_add_smul.2 ⟨q, hq, o, rfl, rfl⟩)) q rfl
  let vector := discreteOn {o} Θ
  have free : vector.size F ν ≤ 1 := by
    classical
    simpa [vector] using size_le_exp F vector fun _ => Valuation.one_apply_le_one _
  have at_centre (q) : (L.prod vector).partitionAt o ≤ (Y.comap (.map c id)).partitionAt q :=
    fun _ _ ⟨old, same⟩ => bot_le (a := Y.partitionAt q) (Prod.ext (knows old) (same rfl))
  have refines : (L.prod vector).mean T (1 - θ) θ ≤ (L.prod X').partitionAt := by
    intro p (s, x) (t, y) known
    have first : (L.comap Prod.fst).partitionAt p (s, x) (t, y) :=
      mean_le (by module) inf_le_left inf_le_left known
    have second (q) (eq : shrink q = p) : Y.partitionAt q (c s, x) (c t, y) :=
      mean_le ((add_comm ..).trans eq) (at_centre q) inf_le_right known
    exact ⟨first, fun hp => push_apply.2 fun q eq => slice q _ x y (near p hp first ▸ second q eq)⟩
  have convex := calc L.size F μ ^ (1 - θ) * (L.size F μ * X.size F ν) ^ θ
    _ = L.size F μ * X.size F ν ^ θ := by
        simp [mul_rpow, size_nonneg, ← mul_assoc, ← rpow_add L_pos]
    _ ≤ (L.prod X').size F (μ ⊠ ν) := by grw [size_prod, dilated]
    _ ≤ (L.prod vector).size F (μ ⊠ ν) ^ (1 - θ) * T.size F (μ ⊠ ν) ^ θ :=
        size_le_rpow_mul_rpow F (sub_nonneg.2 le_one) pos.le (sub_add_cancel ..) refines
    _ ≤ L.size F μ ^ (1 - θ) * T.size F (μ ⊠ ν) ^ θ := by
        grw [size_prod, free, mul_one] <;> bound
  rwa [mul_le_mul_iff_right₀ (by positivity), rpow_le_rpow_iff (by bound) (by bound) pos] at convex

theorem size_mul_size_le_twisted :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F (μ ⊠ ν) := by
  let small (θ : ℝ) := θ • X.support + (1 - θ) • {o}
  let told (S) := ((L.twistedProd c Y).refineByFibres (c ·.1) S).size F (μ ⊠ ν)
  have shrunk (θ) (hθ : θ ∈ Set.Ioc 0 1) := calc L.size F μ * X.size F ν
    _ ≤ (L.refineByFibres c (small θ)).size F μ * X.size F ν :=
        mul_le_mul_of_nonneg_right (size_le_of_partitionAt F fun _ _ _ => And.left) (size_nonneg ..)
    _ ≤ ((L.refineByFibres c (small θ)).twistedProd c Y).size F (μ ⊠ ν) :=
        size_mul_size_le_twisted_of_shrunk F (inf_le_left.trans knows) slice μ ν hθ.1 hθ.2
          fun _ => refineByFibres_le_ker
    _ ≤ told (small θ) :=
        size_le_of_partitionAt F fun _ _ _ ⟨⟨old, twist⟩, new⟩ => ⟨⟨old, new⟩, twist⟩
  calc _ ≤ told {o} := by
        simpa [small] using
          ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop) (by fun_prop) shrunk
    _ ≤ _ := size_le_of_partitionAt F fun _ _ _ known => ⟨known, by rintro rfl; exact knows known.1⟩

end Twisted

theorem size_refineByFibres_le_mul_exp_sub [Fintype M] [Nonempty M]
    (knows : ∀ p ∈ A, L.partitionAt p ≤ .ker c) (le : A ≤ B) : (L.refineByFibres c B).size F μ ≤
      L.size F μ * exp ((F.ghzRateOn B - F.ghzRateOn A) * log (card M)) := by
  let := (Fintype.equivFin M).addCommGroup
  let index (S) := discreteOn S M
  let Y := (L.comap Prod.snd).refineByFibres (fun (a, s) => a + c s) B
  have slice (p a s t) : Y.partitionAt p (a, s) (a, t) → (L.refineByFibres c B).partitionAt p s t :=
    .imp_right fun sum hp => add_left_cancel (sum hp)
  let N := (index A).twistedProd id Y
  let add : M × Ω ≃ M × Ω := .prodCongrLeft (.addRight <| c ·)
  have finer (p) : ∀ z z', ((index B).prod L).partitionAt p (add z) (add z') →
      N.partitionAt p z z' := by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨sum : p ∈ B → a + c s = b + c t, old⟩
    exact ⟨fun hp => by simpa [show c s = c t from knows p hp old] using sum (le hp), old, sum⟩
  have sizes := calc (index A).size F 1 * (L.refineByFibres c B).size F μ
    _ ≤ N.size F (1 ⊠ μ) := size_mul_size_le_twisted F (L := index A)
        (fun _ _ known => known A.nonempty.some_mem) slice ..
    _ ≤ ((index B).prod L).size F (1 ⊠ μ) :=
        size_le_of_isSimulatedBy F (.of_equiv add (fun _ => rfl) finer)
    _ = (index B).size F 1 * L.size F μ := size_prod ..
  rwa [size_discreteOn, size_discreteOn, ← le_div_iff₀' (exp_pos _), mul_div_right_comm, ← exp_sub,
    ← sub_mul, mul_comm] at sizes

variable [Group Γ] [MulAction Γ M] [IsPretransitive Γ M]

variable (Γ) in

theorem exists_equiv_smul_eq (a₀ a : M) :
    ∃ e : M × stabilizer Γ a₀ ≃ Γ, ∀ z, e z • a = z.1 := by
  obtain ⟨g, rfl⟩ := exists_smul_eq Γ a a₀
  let all := Equiv.subtypeUnivEquiv (p := (· ∈ orbit Γ (g • a))) (by simp [orbit_eq_univ])
  let e := (orbitProdStabilizerEquivGroup Γ (g • a)).symm.trans (all.prodCongr (.refl _))
  have first (u) : (e u).1 = u • g • a := rfl
  exact ⟨e.symm.trans (.mulRight g), fun z => by simp [mul_smul, ← first]⟩

theorem size_mul_exp_le_size_refineByFibres_of_smul [Fintype M] [Nonempty M] [Fintype Γ]
    [MulAction Γ Ω] {c : Ω →[Γ] M} (knows : L.partitionAt o ≤ .ker c) (places : L.support ≤ B)
    (knownAt_smul : ∀ (g : Γ) p s t, L.partitionAt p s t ↔ L.partitionAt p (g • s) (g • t))
    (coeff_smul : ∀ (g : Γ) s, μ (g • s) = μ s) :
    L.size F μ * exp ((F.ghzRateOn (B ⊔ A) - F.ghzRateOn B) * log (card M)) ≤
      (L.refineByFibres c A).size F μ := by
  classical
  inhabit M
  let H := stabilizer Γ (default : M)
  choose e first using exists_equiv_smul_eq Γ (default : M)
  let key (z : Ω × M × H) := e (c z.1) z.2
  let X := (discreteOn (B ⊔ A) M).prod (discreteOn B H)
  let Y := ((discreteOn A M).comap fun (_, b, _) => b).refineByFibres (fun (a, x) => e a x) B
  have slice (p a x y) : Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y := by
    simp +contextual [X, Y, or_imp]
  let move : Ω × M × H ≃ Ω × Γ :=
    ((Equiv.refl Ω).prodShear (e <| c ·)).trans (.prodCongrLeft toPerm)
  let N := L.twistedProd c Y
  let P := (L.refineByFibres c A).prod (discreteOn B Γ)
  have finer (p z z') : P.partitionAt p (move z) (move z') → N.partitionAt p z z' := by
    rintro ⟨⟨moved : L.partitionAt p (key z • z.1) (key z' • z'.1),
      label : p ∈ A → c (key z • z.1) = c (key z' • z'.1)⟩, same : p ∈ B → key z = key z'⟩
    simp only [key, map_smul, first] at label
    refine ⟨partitionAt_of_mem_imp fun place => ?_, label, same⟩
    rwa [same (places place), ← knownAt_smul] at moved
  have sizes := calc L.size F μ * (exp (F.ghzRateOn (B ⊔ A) * log (card M)) *
        exp (F.ghzRateOn B * log (card H)))
    _ = L.size F μ * X.size F (1 ⊠ 1) := by
        rw [← size_discreteOn, ← size_discreteOn, size_prod]
    _ ≤ N.size F (μ ⊠ (1 ⊠ 1)) := size_mul_size_le_twisted F knows slice ..
    _ ≤ P.size F (μ ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv move (fun z => by simpa using! (coeff_smul (key z) z.1).symm) finer
    _ = (L.refineByFibres c A).size F μ * exp (F.ghzRateOn B * log (card (M × H))) :=
        Fintype.card_congr (e default) ▸ size_prod_discreteOn ..
  rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  simpa [log_mul, mul_add, exp_add, ← mul_assoc, exp_pos] using sizes

end Gaussian.Layout
