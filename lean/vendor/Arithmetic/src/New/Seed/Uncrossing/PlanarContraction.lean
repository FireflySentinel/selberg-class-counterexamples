module

public import New.Seed.PlaneGraphs.Substitution

@[expose] public section

open Finset Classical

namespace PlaneNet

variable {D : Type} [Fintype D] {𝓥 : Set ℤ} {n q i j j' k : ℕ} {F G : List D → ℤ}

noncomputable def PlaneGraph.signature {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → R) (x : Fin q → D) : R :=
  ∑ η : Γ.Edge → D, ∏ v, T v ((Γ.darts v).map (·.1.elim x η))

theorem PlaneGraph.signature_smul {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → ℤ) (c : Γ.Vertex → R) (x) :
    Γ.signature (fun v l => T v l • c v) x = Γ.signature T x • ∏ v, c v := by
  simp [signature, prod_smul, sum_smul, -zsmul_eq_mul]

variable (𝓥 n q) in

def IsPlanarContraction (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (Γ : PlaneGraph q) (T : Γ.Vertex → List D → ℤ),
    Fintype.card Γ.Vertex ≤ n ∧ (∀ v l, T v l ∈ 𝓥) ∧ F = Γ.signature T

namespace PlaneGraph
variable {I : Type}

abbrev joinDart : Dart (Fin (i + j + k) ⊕ I) → Dart (Fin (i + j' + k) ⊕ Fin j ⊕ I) :=
  graft (Fin.append
    (Fin.append (.inl <| .castAdd k <| .castAdd j' ·, false) (.inr <| .inl ·, false))
    (.inl <| .natAdd _ ·, false)) (.inr <| .inr ·)

abbrev addVertex (Γ : PlaneGraph (i + j + k)) (hj : j ≠ 0 ∧ j + j' ≤ 4) :
    PlaneGraph (i + j' + k) where
  Edge := Fin j ⊕ Γ.Edge
  Vertex := Option Γ.Vertex
  darts := Option.elim'
    ((List.ofFn fun a : Fin j => (.inr (.inl a), true)).reverse ++
      List.ofFn fun a : Fin j' => (.inl (.castAdd k (.natAdd i a)), false))
    fun v => (Γ.darts v).map joinDart
  dartsOf_eq := by
    rw [dartsOf_univ, Fintype.sum_option, ← univ_disjSum_univ]
    simp only [Option.elim', Γ.sum_map_graft, List.ofFn_fin_append]
    simp only [legDarts, List.ofFn_add, ← Multiset.coe_add]
    simp [Multiset.disjSum, Function.comp_def, Fin.castAdd, -univ_disjSum_univ, -Multiset.coe_add]
    abel
  connected v w := by
    let a : Fin j := ⟨0, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, (.inl (.castAdd k (.natAdd i a)), false) ∈ Γ.darts u :=
      Γ.exists_mem _
    have edge : (.inr (.inl a), false) ∈ (Γ.darts u).map (joinDart (j' := j')) :=
      List.mem_map.2 ⟨_, hu, by simp [graft]⟩
    suffices old : ∀ v' w', Relation.ReflTransGen _ (some v') (some w') from .trans (b := some u)
      (v.rec (.single ⟨_, true, by simp, edge⟩) (old · u))
      (w.rec (.single ⟨_, false, edge, by simp⟩) (old u))
    refine fun v' w' => .lift some (fun _ _ ⟨c, side, hv, hw⟩ => ?_) v' w' (Γ.connected v' w')
    exact ⟨.inr c, side, List.mem_map_of_mem hv, List.mem_map_of_mem hw⟩
  planar G _ f odd := by
    let word {r} (d : Fin r → _) := ((List.ofFn (d ·, false)).map f).prod
    let x := word (.inl <| .castAdd k <| .castAdd j' ·)
    let m := word (.inl <| .castAdd k <| .natAdd i ·)
    let y := word (.inl <| .natAdd _ ·)
    let w := word (.inr <| .inl ·)
    have old : conjClass (x * w * y) ≤ ∏ v, conjClass ((Γ.darts v).map (f ∘ joinDart)).prod := by
      simpa [List.ofFn_fin_append, ← mul_assoc, -List.map_ofFn] using!
        Γ.planar.map (f := joinDart) (semiconj_graft _ _) odd
    calc _ = conjClass (x * w * (w⁻¹ * m) * y) := by
          simp [legDarts, List.ofFn_add, mul_assoc, -List.map_ofFn]
          rfl
      _ ≤ _ := by
          grw [conjClass_insert_le, old, mul_comm]
          simp [w, m, word, List.prod_inv_reverse, ← odd.eq, Dart.flip, Function.comp_def]
  length_le := by simp [Option.forall, Γ.length_le, hj]

end PlaneGraph

namespace IsPlanarContraction

theorem mono {F : (Fin q → D) → ℤ} (h : IsPlanarContraction 𝓥 n q F) (le : n ≤ k) :
    IsPlanarContraction 𝓥 k q F :=
  h.imp fun _ => .imp fun _ => .imp_left (·.trans le)

theorem const_mul {F : (Fin q → D) → ℤ} (h : IsPlanarContraction .univ n q F) (μ : ℤ) :
    IsPlanarContraction .univ n q (μ * F ·) := by
  obtain ⟨Γ, T, few, -, rfl⟩ := h
  obtain ⟨u⟩ := Γ.nonempty
  refine ⟨Γ, fun v l => T v l • if v = u then μ else 1, few, by simp, funext fun x => ?_⟩
  rw [Γ.signature_smul]
  simp [mul_comm]

theorem single (short : q ≤ 4) (mem : ∀ l, F l ∈ 𝓥) :
    IsPlanarContraction 𝓥 1 q (F ∘ .ofFn) := by
  let Γ : PlaneGraph q :=
    { Edge := Empty, Vertex := Unit, darts _ := legDarts _ q
      dartsOf_eq := by simp
      connected _ _ := .refl
      planar := by simp [GenusLE]
      length_le := by simpa [legDarts] }
  exact ⟨Γ, fun _ => F, by simp [Γ], fun _ => mem,
    by simp [Γ, funext_iff, PlaneGraph.signature, legDarts, Function.comp_def]⟩

theorem step {T : List D → List D → ℤ} (h : IsPlanarContraction 𝓥 n (i + j + k) (F ∘ .ofFn))
    (hj : j ≠ 0 ∧ j + j' ≤ 4) (hT : ∀ m l, T m l ∈ 𝓥)
    (eq : ∀ x m z, x.length = i → m.length = j' → z.length = k →
      G (x ++ m ++ z) = ∑ l : Fin j → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z)) :
    IsPlanarContraction 𝓥 (n + 1) (i + j' + k) (G ∘ .ofFn) := by
  obtain ⟨Γ, T₀, few, mem, value⟩ := h
  replace value (y) : F (.ofFn y) = Γ.signature T₀ y := congrFun value y
  let Γ' : PlaneGraph (i + j' + k) := Γ.addVertex hj
  let T' : Γ'.Vertex → List D → ℤ := Option.elim' (fun s => T (s.drop j) (s.take j).reverse) T₀
  refine ⟨Γ', T', by simpa [Γ'], Option.rec (fun _ => hT _ _) mem, funext fun y => ?_⟩
  obtain ⟨x, m, z, rfl⟩ : ∃ x m z, y = Fin.append (Fin.append x m) z :=
    ⟨_, _, _, by rw [Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd]⟩
  let letter (l : Fin j → D) (η : Γ.Edge → D) (d : Dart (_ ⊕ Fin j ⊕ Γ.Edge)) : D :=
    d.1.elim (Fin.append (Fin.append x m) z) (Sum.elim l η)
  have seen (l η) : ∀ d,
      letter l η (PlaneGraph.joinDart d) = d.1.elim (Fin.append (Fin.append x l) z) η := by
    simp [letter, Fin.forall_fin_add]
  calc G (.ofFn _) = ∑ l, T (.ofFn m) (.ofFn l) * F (.ofFn (Fin.append (Fin.append x l) z)) := by
        simp only [List.ofFn_fin_append]
        exact eq _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn
    _ = ∑ l, ∑ η, ∏ v, T' v ((Γ'.darts v).map (letter l η)) := by
        simp only [value, PlaneGraph.signature, mul_sum, Γ', T', Fintype.prod_option, Option.elim',
          List.map_map, Function.comp_def, seen]
        simp [letter, Function.comp_def, -List.ofFn_succ]
    _ = Γ'.signature T' _ := by
        rw [← Fintype.sum_prod_type']
        exact sum_bijective _ (Equiv.sumArrowEquivProdArrow ..).symm.bijective (by simp)
          fun _ _ => rfl

end IsPlanarContraction

end PlaneNet
