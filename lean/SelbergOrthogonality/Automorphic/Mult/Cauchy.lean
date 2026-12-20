module

public import SelbergOrthogonality.Automorphic.Mult.Radius
public import SelbergOrthogonality.Automorphic.RS.Cauchy

@[expose] public section

noncomputable section

open Finset Filter
open scoped ComplexConjugate

namespace Selberg.Automorphic

def hsOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℂ) (D : ℕ) : ℂ :=
  ∑ l ∈ piAntidiag s D, ∏ i ∈ s, w i ^ l i

theorem hsOn_empty {ι : Type*} [DecidableEq ι] (w : ι → ℂ) (D : ℕ) :
    hsOn ∅ w D = if D = 0 then 1 else 0 := by
  unfold hsOn
  rw [piAntidiag_empty]
  split_ifs <;> simp

theorem hsOn_cons {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s) (w : ι → ℂ)
    (D : ℕ) : hsOn (cons i s hi) w D = ∑ kl ∈ antidiagonal D, w i ^ kl.1 * hsOn s w kl.2 := by
  unfold hsOn
  rw [piAntidiag_cons hi, sum_disjiUnion]
  refine sum_congr rfl fun kl _ => ?_
  rw [sum_map, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hfi : f i = 0 := by
    by_contra h
    exact hi ((mem_piAntidiag.mp hf).2 i h)
  rw [prod_cons]
  simp only [addRightEmbedding_apply, Pi.add_apply, hfi, zero_add]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have : j ≠ i := fun h => hi (h ▸ hj)
  simp [this]

theorem hasSum_hsOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℂ)
    (hw : ∀ i ∈ s, ‖w i‖ < 1) :
    HasSum (hsOn s w) (∏ i ∈ s, (1 - w i)⁻¹) ∧ Summable fun D => ‖hsOn s w D‖ := by
  induction s using Finset.cons_induction with
  | empty =>
    have h : hsOn ∅ w = fun D => if D = 0 then 1 else 0 := funext (hsOn_empty w)
    rw [h, prod_empty]
    refine ⟨hasSum_ite_eq 0 1, ?_⟩
    refine summable_of_ne_finset_zero (s := {0}) fun D hD => ?_
    simp only [mem_singleton] at hD
    simp [hD]
  | cons i s hi ih =>
    obtain ⟨hg, hgn⟩ := ih fun j hj => hw j (mem_cons_of_mem hj)
    have hwi : ‖w i‖ < 1 := hw i (mem_cons_self i s)
    have hfn : Summable fun k : ℕ => ‖w i ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hwi
    have hf := hasSum_geometric_of_norm_lt_one hwi
    have hcn := summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn
    have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
    rw [hf.tsum_eq, hg.tsum_eq] at heq
    have hfun : hsOn (cons i s hi) w = fun D => ∑ kl ∈ antidiagonal D, w i ^ kl.1 * hsOn s w kl.2 :=
      funext (hsOn_cons hi w)
    rw [hfun, prod_cons, heq]
    exact ⟨hcn.of_norm.hasSum, hcn⟩

theorem hasSum_hsum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (hw : ∀ i, ‖w i‖ < 1) :
    HasSum (RS.hsum w) (∏ i, (1 - w i)⁻¹) :=
  (hasSum_hsOn univ w fun i _ => hw i).1

theorem hsum_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (c : ℂ) (D : ℕ) :
    RS.hsum (fun i => w i * c) D = RS.hsum w D * c ^ D := by
  unfold RS.hsum
  rw [sum_mul]
  refine sum_congr rfl fun l hl => ?_
  simp_rw [mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, (mem_piAntidiag.mp hl).1]

theorem conj_aeval_rat {n : ℕ} (β : Fin n → ℂ) (P : MvPolynomial (Fin n) ℚ) :
    conj (MvPolynomial.aeval β P) = MvPolynomial.aeval (fun i => conj (β i)) P := by
  simp only [MvPolynomial.aeval_def]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

theorem prod_inv_eq_pairProd {n : ℕ} (β : Fin n → ℂ) (x : ℝ) :
    (∏ p : Fin n × Fin n, (1 - β p.1 * conj (β p.2) * (x : ℂ))⁻¹) =
      (pairProd (univ.val.map β) x)⁻¹ := by
  rw [prod_inv_distrib, Fintype.prod_prod_type]
  congr 1
  unfold pairProd
  rw [Multiset.map_map]
  simp only [Function.comp_def, Multiset.map_map]
  rfl

abbrev PartIdx (n : ℕ) := Σ D : ℕ, ↥((piAntidiag (univ : Finset (Fin n)) D).filter Antitone)

theorem hasSum_schur_sq {n : ℕ} (β : Fin n → ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hb : ∀ i, ‖β i‖ ^ 2 * x < 1) :
    HasSum (fun μ : PartIdx n =>
      ((‖MvPolynomial.aeval β (RS.schur μ.2.1)‖ ^ 2 * x ^ μ.1 : ℝ) : ℂ))
      (pairProd (univ.val.map β) x)⁻¹ := by
  set w : Fin n × Fin n → ℂ := fun p => β p.1 * conj (β p.2) * (x : ℂ) with hw
  have hw1 : ∀ p, ‖w p‖ < 1 := by
    intro p
    rw [hw, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx]
    have h1 := hb p.1
    have h2 := hb p.2
    nlinarith [sq_nonneg (‖β p.1‖ - ‖β p.2‖), norm_nonneg (β p.1), norm_nonneg (β p.2)]
  have hH := hasSum_hsum w hw1
  set g : ℕ → ℝ := fun D => ∑ μ ∈ (piAntidiag univ D).filter Antitone,
    ‖MvPolynomial.aeval β (RS.schur μ)‖ ^ 2 * x ^ D with hg
  have hgH : ∀ D, ((g D : ℝ) : ℂ) = RS.hsum w D := by
    intro D
    have hc := RS.cauchy_identity β (fun i => conj (β i)) D
    have hs := hsum_smul (fun p : Fin n × Fin n => β p.1 * conj (β p.2)) (x : ℂ) D
    rw [hw, hs, ← hc, hg]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun μ _ => ?_
    rw [← conj_aeval_rat, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hG : HasSum (fun D => ((g D : ℝ) : ℂ)) (pairProd (univ.val.map β) x)⁻¹ := by
    rw [← prod_inv_eq_pairProd]
    simpa [hgH] using hH
  have hGr := Complex.hasSum_re hG
  simp only [Complex.ofReal_re] at hGr
  have hreal : (pairProd (univ.val.map β) x)⁻¹ =
      (((pairProd (univ.val.map β) x)⁻¹.re : ℝ) : ℂ) :=
    hG.unique (Complex.hasSum_ofReal.mpr hGr)
  set F : PartIdx n → ℝ := fun μ => ‖MvPolynomial.aeval β (RS.schur μ.2.1)‖ ^ 2 * x ^ μ.1 with hF
  have hF0 : ∀ μ, 0 ≤ F μ := fun μ => mul_nonneg (sq_nonneg _) (pow_nonneg hx _)
  have hfib : ∀ D, HasSum (fun μ : ↥((piAntidiag (univ : Finset (Fin n)) D).filter Antitone) =>
      F ⟨D, μ⟩) (g D) := by
    intro D
    have := hasSum_fintype (fun μ : ↥((piAntidiag (univ : Finset (Fin n)) D).filter Antitone) =>
      F ⟨D, μ⟩)
    convert this using 1
    rw [hg, Finset.sum_coe_sort _ fun μ => ‖MvPolynomial.aeval β (RS.schur μ)‖ ^ 2 * x ^ D]
  have hsumF : Summable F := by
    refine (summable_sigma_of_nonneg hF0).mpr ⟨fun D => (hfib D).summable, ?_⟩
    have : (fun D => ∑' μ, F ⟨D, μ⟩) = g := funext fun D => (hfib D).tsum_eq
    rw [this]
    exact hGr.summable
  have hval : ∑' μ, F μ = (pairProd (univ.val.map β) x)⁻¹.re := by
    rw [hsumF.tsum_sigma']
    · have : (fun D => ∑' μ, F ⟨D, μ⟩) = g := funext fun D => (hfib D).tsum_eq
      rw [this, hGr.tsum_eq]
    · exact fun D => (hfib D).summable
  rw [hreal]
  exact Complex.hasSum_ofReal.mpr (hval ▸ hsumF.hasSum)

theorem sq_norm_le_of_schur {n : ℕ} (β : Fin n → ℂ) {p : ℕ} (hp : 1 < p)
    (hsum : ∀ s : ℝ, 1 < s → Summable fun μ : PartIdx n =>
      ‖MvPolynomial.aeval β (RS.schur μ.2.1)‖ ^ 2 * ((p : ℝ) ^ (-s)) ^ μ.1) :
    ∀ i, ‖β i‖ ^ 2 ≤ p := by
  intro i
  refine sq_norm_le_of_summable (A := univ.val.map β)
    (c := fun μ : PartIdx n => ‖MvPolynomial.aeval β (RS.schur μ.2.1)‖ ^ 2)
    (deg := fun μ => μ.1) (fun _ => sq_nonneg _) hp hsum ?_ (β i)
    (Multiset.mem_map.mpr ⟨i, mem_univ_val i, rfl⟩)
  intro x hx hA
  exact hasSum_schur_sq β hx fun j => hA (β j) (Multiset.mem_map.mpr ⟨j, mem_univ_val j, rfl⟩)

end Selberg.Automorphic
