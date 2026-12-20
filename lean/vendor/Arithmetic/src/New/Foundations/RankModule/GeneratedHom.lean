module

public import New.Foundations.RankModule.Completion
public import New.Foundations.RankModule.Filtration

@[expose] public section

open ValuedModule

namespace RankModule

variable {O K S T : Type} [CommRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [CommRing S] {σ : O →+* S} {M : RankModule K} {N : RankModule S}
  {U : T → M.Sub Unit}

theorem exists_reduction {𝒰 : Set (M.Sub Unit)}
    (generated : ∀ ι [Fintype ι], Dense {A : M.Sub ι | IsDefinableFrom 𝒰 A})
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) (V : T → N.Sub Unit)
    (dim_span_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix κ ι O) (a : ι → T),
      dim ((Sub.box fun i => V (a i)).map (v.map σ)) =
        dim ((Sub.box fun i => U (a i)).map (v.mapAlgebraMap K))) :
    ∃ r : M.Reduction σ N, (∀ a, r.app (U a) = V a) ∧
      ∀ (f : T → T) {b : M.Hom M} {c : N.Hom N} (_moves_U : ∀ a, U (f a) = b.app (U a))
        (_moves_V : ∀ a, V (f a) = c.app (V a)), r.IsEquivariant b c := by
  let φ {ι : Type} [Fintype ι] (w : PPFormula O T ι) := w.eval (algebraMap O K) U
  let ψ {ι : Type} [Fintype ι] (w : PPFormula O T ι) := w.eval σ V
  have dim_eq {ι : Type} [Fintype ι] (w : PPFormula O T ι) : dim (ψ w) = dim (φ w) := by
    simp only [φ, ψ, PPFormula.eval, dim_map_infKer, ← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (dim_span_eq w.rows w.label) (dim_span_eq w.eqn w.label)
  have dense ι [Fintype ι] : DenseRange (φ (ι := ι)) :=
    (generated ι).mono fun _ => PPFormula.exists_eval_eq among
  obtain ⟨r, -, agree⟩ := exists_extension_of_denseRange (ψ := ψ) σ dense
    (PPFormula.eval_infComap · · · _ U) (PPFormula.eval_infComap · · · σ V)
    fun w w' => congrArg₂ (· - ·) (dim_eq w) (dim_eq w')
  have generator (a) : r.app (U a) = V a := by
    simpa [φ, ψ, PPFormula.eval_box] using agree (.box fun _ : Unit => a)
  refine ⟨r, generator, fun f b c hU hV ι _ A => ?_⟩
  have moves (w : PPFormula O T ι) :
      b.app (φ w) = φ (w.relabel f) ∧ c.app (ψ w) = ψ (w.relabel f) := by
    simp only [φ, ψ, Hom.app_eval, ← hU, ← hV]
    exact ⟨rfl, rfl⟩
  refine (dense ι).induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  simp only [moves w, agree]

end RankModule
