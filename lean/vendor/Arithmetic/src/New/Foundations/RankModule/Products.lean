module

public import New.Foundations.RankModule.Operations

@[expose] public section

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ ν J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype J]
  {B : M.Sub κ}

attribute [local simp] mem_hom mem_mapSup mem_map onTuples_fromCols Sum.exists_fun_iff_exists_elim

section Sum

variable {M : RankModule R} (X : M.Sub μ) (p : Matrix ι μ R) (t : Matrix κ ι R) (Y : M.Sub ν)
  (q : Matrix κ ν R)

theorem map_directSum_mul_fromCols :
    (X.directSum Y).map ((t * p).fromCols q) = (X.map p).mapSup t (Y.map q) := by
  simp [Sub.ext_iff, onTuples_mul, and_assoc]

theorem map_infKer_directSum :
    ((X.directSum Y).infKer ((t * p).fromCols q)).map (p.fromCols 0) =
      (X.map p).infComap t (Y.map q) := by
  rw [← map_smul_of_isUnit isUnit_one.neg q Y]
  simp [Sub.ext_iff, onTuples_mul, add_eq_zero_iff_neg_eq']
  grind

theorem infKer_directSum_fromBlocks :
    (X.directSum Y).infKer (fromBlocks p 0 0 q) = (X.infKer p).directSum (Y.infKer q) := by
  simp [Sub.ext_iff, ← fromRows_fromCols_eq_fromBlocks, onTuples_fromRows, Sum.elim_eq_zero_iff,
    and_and_and_comm]

end Sum

section Pi

variable {τ : J → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S S' : ∀ j, M.Sub (τ j)}

@[gcongr] theorem pi_mono (h : ∀ j, S j ≤ S' j) : pi e S ≤ pi e S' := by
  simp_all [le_def]

theorem pi_inf_pi : pi e S ⊓ pi e S' = pi e fun j => S j ⊓ S' j := by
  simp [Sub.ext_iff, forall_and]

@[simp] theorem pi_bot {M : RankModule R} : pi e (fun _ => ⊥) = (⊥ : M.Sub ι) := by
  simp [Sub.ext_iff, funext_iff, e.surjective.forall, Sigma.forall]

@[simp] theorem pi_top {M : RankModule R} : pi e (fun _ => ⊤) = (⊤ : M.Sub ι) := by
  simp [Sub.ext_iff]

theorem mem_pi_hom {t : Matrix κ ι R} :
    t ∈ (pi e S).hom B ↔ ∀ j, t.submatrix id (e ∘ .mk j) ∈ (S j).hom B := by
  classical
  refine ⟨fun h j => ?_, fun h => mem_hom.2 fun x hx => ?_⟩
  ·
    let inclusion := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
    have includes : inclusion ∈ (S j).hom (pi e S) := ((M.exists_pi e S).choose_spec j).1
    have block : t * inclusion = t.submatrix id (e ∘ .mk j) := mul_submatrix_one (.refl _) ..
    exact block ▸ M.mul_mem h includes
  · rw [onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (h j) _ (mem_pi.1 hx j)

theorem eq_pi_iff [DecidableEq ι] {P : M.Sub ι} : P = pi e S ↔ ∀ j,
    (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ (S j).hom P ∧
      selectionMatrix R (e ∘ .mk j) ∈ P.hom (S j) := by
  rw [forall_and, ← mem_pi_hom, one_mem_hom_iff_le, le_antisymm_iff, and_comm]
  simp [le_def, forall_comm (α := J)]

end Pi

section Box

variable {S S' : ι → M.Sub Unit}

@[gcongr] theorem box_mono (h : ∀ i, S i ≤ S' i) : box S ≤ box S' := pi_mono h

theorem box_sum (S : ι ⊕ κ → M.Sub Unit) : box S = (box (S ∘ .inl)).directSum (box (S ∘ .inr)) := by
  simp [Sub.ext_iff]

@[simp] theorem box_unit (S : Unit → M.Sub Unit) : box S = S () :=
  ext fun _ => mem_box.trans Unique.forall_iff

theorem mem_box_hom {t : Matrix κ ι R} :
    t ∈ (box S).hom B ↔ ∀ i, replicateCol Unit (t · i) ∈ (S i).hom B := mem_pi_hom

@[simp] theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U := box_unit _

theorem mem_pow_hom_pow (t : Matrix κ ι R) (U : M.Sub Unit) : t ∈ (U.pow ι).hom (U.pow κ) :=
  mem_hom.2 fun _ hx => mem_box.2 fun _ => Submodule.sum_smul_mem _ _ fun i _ => mem_box.1 hx i

variable {M : RankModule R}

@[simp] theorem bot_pow : (⊥ : M.Sub Unit).pow ι = ⊥ := pi_bot

@[simp] theorem top_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := pi_top

theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow κ :=
  map_le_iff_mem_hom.2 (mem_pow_hom_pow t U)

end Box

end ValuedModule.Sub
