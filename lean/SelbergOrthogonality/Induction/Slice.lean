module

public import SelbergOrthogonality.Induction.FlagAction

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

def tiny (x : Fin n → ℚ_[p]) : Prop := ∀ i, ‖x i‖ ≤ q p

instance tinyDec (x : Fin n → ℚ_[p]) : Decidable (tiny x) := by
  unfold tiny
  infer_instance

theorem tiny_zero : tiny (0 : Fin n → ℚ_[p]) := by
  intro i
  simpa using (q_pos p).le

theorem tiny_sub {x y : Fin n → ℚ_[p]} (hx : tiny x) (hy : tiny y) : tiny (x-y) := by
  intro i
  simp only [Pi.sub_apply,sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le (hx i) (by rw [norm_neg]; exact hy i))

def lastTiny (g : G p (n+1)) : Prop :=
  tiny (fun i : Fin n => g.val (Fin.last n) i.castSucc)

theorem last_unit {k : G p (n+1)} (hk : k ∈ K p (n+1)) (h : lastTiny k) :
    ‖k.val (Fin.last n) (Fin.last n)‖ = 1 := by
  have hc := (K p _).inv_mem hk
  have hl := (pivot_test (Fin.last n) hc n).mpr (fun j hj => by rw [inv_inv]; exact h ⟨j.val,hj⟩)
  have e : pivot (Fin.last n) k⁻¹ = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
  simpa only [e,inv_inv] using (pivot_spec (Fin.last n) hc).1

theorem last_inv {k : G p (n+1)} (hk : k ∈ K p (n+1)) (h : lastTiny k) : lastTiny k⁻¹ := by
  intro i
  have he : (k.val * (k⁻¹).val) (Fin.last n) i.castSucc = 0 := by
    rw [Units.mul_inv,Matrix.one_apply_ne (Fin.castSucc_ne_last i).symm]
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,add_eq_zero_iff_eq_neg'] at he
  have ht := congrArg norm he
  rw [norm_mul,last_unit hk h,one_mul,norm_neg] at ht
  rw [ht]
  refine norm_sum_le' _ _ (q_pos p).le fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_K_iff.mp hk).2 _ _)).trans (h j)

theorem emb_upper {b : G p n} (hb : b ∈ B p n) : emb b ∈ B p (n+1) := by
  intro i j hj
  rw [coe_emb,embM]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last i.castSucc).not_gt hj).elim
    | cast j =>
      rw [blk_cc]
      exact hb (Fin.castSucc_lt_castSucc_iff.mp hj)

def cut (a : Fin (n+1) → ℂ) (i : Fin n) := a i.castSucc

theorem emb_value (a : Fin (n+1) → ℂ) (b : G p n) : value a (emb b) = value (cut a) b := by
  simp [value,Fin.prod_univ_castSucc,embM,Padic.valuation_one,cut]

theorem UnitaryData.cut {a : Fin (n+1) → ℂ} (hu : UnitaryData p a) : UnitaryData p (cut a) := by
  obtain ⟨c,hc,h⟩ := hu
  have hp := zero_lt_one.trans (one_lt_p (p := p))
  refine ⟨c/p,div_pos hc hp,fun i => (eq_div_iff hp.ne').mpr ?_⟩
  simpa [PadicModel.cut,show n+1-i.val=n-i.val+1 by omega,pow_succ,← mul_assoc] using h i.castSucc

theorem layer_val (A : G p n) (x : Fin n → ℚ_[p]) :
    (emb A * shear x).val = Local.blk A.val 0 x 1 := by
  simp [shear_val,embM,Local.blk_mul]

theorem layer_small {A : G p n} {x : Fin n → ℚ_[p]} {b k : G p (n+1)}
    (hb : b ∈ B p (n+1)) (hk : k ∈ K p (n+1)) (ht : lastTiny k)
    (he : emb A * shear x = b*k) : tiny x := by
  have h (j : Fin (n+1)) : Local.blk A.val 0 x 1 (Fin.last n) j =
      b.val (Fin.last n) (Fin.last n) * k.val (Fin.last n) j := by
    rw [← layer_val,he,Units.val_mul,Matrix.mul_apply,Fintype.sum_eq_single (Fin.last n)]
    intro i hi
    have e : b.val (Fin.last n) i = 0 := hb ((Fin.le_last i).lt_of_ne hi)
    rw [e,zero_mul]
  have hd := congrArg norm (h (Fin.last n))
  rw [blk_ll,norm_one,norm_mul,last_unit hk ht,mul_one] at hd
  intro i
  have hl := h i.castSucc
  rw [blk_lc] at hl
  rw [hl,norm_mul,← hd,one_mul]
  exact ht i

def Slice (f : Fun p n) (F : Fun p (n+1)) : Prop :=
  ∀ (A : G p n) x, F (Local.emb A * shear x) = if tiny x then f A else 0

theorem base_slice {a : Fin (n+1) → ℂ} (hu : UnitaryData p a) :
    ∃ F ∈ cyclic (p := p) (vector a), Slice (vector (cut a)) F := by
  obtain ⟨F,hF,he⟩ := tail_vector hu
  refine ⟨F,hF,fun A x => ?_⟩
  have h := transforms_cyclic (vector_left hu.nz) hF
  by_cases hx : tiny x
  · obtain ⟨b,hb,k,hk,rfl⟩ := iw A
    have hc := (K p _).mul_mem (emb_mem_congr hk) (shear_mem (fun i => (hx i).trans (q_lt p).le))
    have ht : lastTiny (emb k * shear x) := by
      intro i
      simp only [layer_val,blk_lc]
      exact hx i
    have hi := last_inv hc ht
    unfold lastTiny tiny at hi
    rw [ite_eq_left hx,map_mul,mul_assoc,h _ (emb_upper hb),he _ hc,ite_eq_left hi,
      mul_one,emb_value,vector_iw hu.cut.nz hb hk]
  · obtain ⟨b,hb,k,hk,eg⟩ := iw (emb A * shear x)
    have hn : ¬ lastTiny k⁻¹ := by
      intro ht
      apply hx
      exact layer_small hb hk (by simpa using last_inv ((K p _).inv_mem hk) ht) eg
    unfold lastTiny tiny at hn
    rw [ite_eq_right hx,eg,h _ hb,he _ hk,ite_eq_right hn,mul_zero]

end Selberg.Induction.PadicModel
