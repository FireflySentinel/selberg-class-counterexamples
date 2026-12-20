module

public import SelbergOrthogonality.Automorphic.Cusp.LeviMulti
public import SelbergOrthogonality.Automorphic.Cusp.ParForm
public import SelbergOrthogonality.Automorphic.Reduce.Strong

@[expose] public section

noncomputable section

open Finset Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

def cutsL : List ℕ → Finset ℕ
  | [] => ∅
  | [_] => ∅
  | m :: m' :: l => insert m ((cutsL (m' :: l)).image (m + ·))

def XiSet (n P : ℕ) : Set (AdelicGL n) :=
  {x | IsOrthogonal x.1 ∧ x.2 ∈ Kf n ∧ ∀ v : Place, P ≤ pr v → localComponent v x.2 = 1}

end Selberg.Automorphic.Cusp
