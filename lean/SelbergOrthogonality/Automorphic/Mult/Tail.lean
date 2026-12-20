module

public import SelbergOrthogonality.Automorphic.Defs

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic

def localDet (S T : ParameterSystem) (p : ℕ) (s : ℂ) : ℂ :=
  ((S p).map fun α => ((T p).map fun β => 1 - α * conj β * (p : ℂ) ^ (-s)).prod).prod

theorem rankinFactor_eq_inv (S T : ParameterSystem) (p : ℕ) (s : ℂ) :
    rankinFactor S T p s = (localDet S T p s)⁻¹ := by
  unfold rankinFactor localDet
  rw [← Multiset.prod_map_inv]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [Multiset.prod_map_inv]

theorem differentiable_multiset_prod {ι : Type*} (m : Multiset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ m, Differentiable ℂ (f i)) :
    Differentiable ℂ fun s => (m.map fun i => f i s).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf a (Multiset.mem_cons_self a m)).mul
      (ih fun i hi => hf i (Multiset.mem_cons_of_mem hi))

end Selberg.Automorphic
