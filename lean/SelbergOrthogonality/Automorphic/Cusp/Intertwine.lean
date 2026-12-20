module

public import SelbergOrthogonality.Automorphic.Cusp.ConstantTerm

@[expose] public section

noncomputable section

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem rationalPoint_inv (γ : GL (Fin n) ℚ) : rationalPoint γ⁻¹ = (rationalPoint γ)⁻¹ := by
  simp only [rationalPoint, map_inv, Prod.inv_mk]

theorem rationalPoint_unip (a L : ℕ) (k : Idx n → ℤ) :
    rationalPoint (unip a (fun e => ((L * k e : ℤ) : ℚ))) =
      (unip a (lat L k), unip a (fun e => ((L * k e : ℤ) : FiniteAdeles))) := by
  have e1 : (algebraMap ℚ ℝ) ∘ (fun e => ((L * k e : ℤ) : ℚ)) = lat L k := by
    funext e
    simp [lat]
  have e2 : (algebraMap ℚ FiniteAdeles) ∘ (fun e => ((L * k e : ℤ) : ℚ)) =
      fun e => ((L * k e : ℤ) : FiniteAdeles) := by
    funext e
    simp
  rw [rationalPoint, unip_map, unip_map, e1, e2]

theorem _root_.Selberg.IsAutomorphicForm.per {φ : Fn n} (hφ : IsAutomorphicForm φ) (a : ℕ)
    (h : GL (Fin n) FiniteAdeles) : ∃ L, 0 < L ∧ Per a φ h L := by
  obtain ⟨U, hU, hinv⟩ := hφ.locallyConstant
  obtain ⟨L, hL, hLU⟩ := exists_period a U hU h
  refine ⟨L, hL, fun k y => ?_⟩
  have h1 := hφ.rational (unip a (fun e => ((L * k e : ℤ) : ℚ)))⁻¹ (unip a (lat L k) * y, h)
  rw [← h1, rationalPoint_inv, rationalPoint_unip]
  have e : ((unip a (lat L k), unip a (fun e => ((L * k e : ℤ) : FiniteAdeles))) :
      AdelicGL n)⁻¹ * (unip a (lat L k) * y, h) =
      (y, h * (h⁻¹ * unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) * h)) := by
    refine Prod.ext ?_ ?_
    · show (unip a (lat L k))⁻¹ * (unip a (lat L k) * y) = y
      group
    · show (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ * h = _
      have e2 : unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) =
          (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ := by
        rw [← unip_neg]
        congr 1
        funext e
        simp
      rw [e2]
      group
  rw [e]
  exact congrFun (hinv _ (hLU (-k))) (y, h)

theorem _root_.Selberg.IsAutomorphicForm.nice {φ : Fn n} (hφ : IsAutomorphicForm φ) (a : ℕ) :
    Nice a φ :=
  hφ.realSmooth.nice (hφ.per a)

end Selberg.Automorphic.Cusp
