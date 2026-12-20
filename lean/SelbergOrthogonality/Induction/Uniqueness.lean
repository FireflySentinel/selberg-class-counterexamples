module

public import SelbergOrthogonality.Induction.Hecke
public import SelbergOrthogonality.Automorphic.Cusp.LeviClaim

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Induction

variable {n : ℕ}

open Selberg.Automorphic.RS

theorem unique_satake {V W : Submodule ℂ (Fn n)} {p : ℕ} (hp : p.Prime)
    {a b : Fin n → ℂ} (ha : SatakeAt V W p a) (hb : SatakeAt V W p b) :
    univ.val.map a = univ.val.map b := by
  let v := placeOf p
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := by rw [asIdeal_pr v, pr_placeOf hp]
  obtain ⟨φ,hφ,hn,hk⟩ := ha.1 v hv
  refine eq_of_esymm (by simp) fun k hkn => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [esymm_zero',esymm_zero']
  have hkn' : k ≤ n := by simpa using hkn
  have hR : IsCosetReps v p k (adR v n k) := by
    have h := isCosetReps_adR v hkn'
    rwa [pr_placeOf hp] at h
  have h1 := ha.2 v hv φ hφ hk k hk0 hkn' _ hR
  have h2 := hb.2 v hv φ hφ hk k hk0 hkn' _ hR
  have he := W.sub_mem h2 h1
  rw [sub_sub_sub_cancel_left, ← sub_smul] at he
  apply mul_left_cancel₀ (wt_ne_zero hp.pos (k * (n - k)))
  by_contra hne
  apply hn
  have e := W.smul_mem (wt p (k * (n-k)) * (univ.val.map a).esymm k -
    wt p (k * (n-k)) * (univ.val.map b).esymm k)⁻¹ he
  change _⁻¹ • ((wt p (k * (n-k)) * (univ.val.map a).esymm k -
    wt p (k * (n-k)) * (univ.val.map b).esymm k) • φ) ∈ W at e
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at e

end Selberg.Induction
