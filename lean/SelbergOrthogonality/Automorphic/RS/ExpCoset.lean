module

public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

noncomputable section

namespace Selberg.Automorphic.RS

open QuotientGroup

section Tower

variable {G : Type*} [Group G] {H K : Subgroup G}

def towerMap (H K : Subgroup G) :
    Quotient (rightRel K) × Quotient (rightRel (H.subgroupOf K)) → Quotient (rightRel H) :=
  fun p => Quotient.mk (rightRel H) (((p.2.out : K) : G) * p.1.out)

theorem out_rel_mk {S : Subgroup G} (g : G) :
    g * (Quotient.mk (rightRel S) g).out⁻¹ ∈ S := by
  have h : rightRel S (Quotient.mk (rightRel S) g).out g :=
    Quotient.exact (Quotient.out_eq _)
  rwa [rightRel_apply] at h

theorem towerMap_injective (hHK : H ≤ K) : Function.Injective (towerMap H K) := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ h
  have h1 := rightRel_apply.mp (Quotient.exact h)
  have hc : c = c' := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    refine Quotient.sound (rightRel_apply.mpr ?_)
    have hk : ((d'.out : K) : G)⁻¹ * ((((d'.out : K) : G) * c'.out) *
        (((d.out : K) : G) * c.out)⁻¹) * ((d.out : K) : G) ∈ K :=
      K.mul_mem (K.mul_mem (K.inv_mem (d'.out).2) (hHK h1)) (d.out).2
    simpa [mul_assoc] using hk
  subst hc
  have hd : d = d' := by
    rw [← Quotient.out_eq d, ← Quotient.out_eq d']
    refine Quotient.sound (rightRel_apply.mpr ?_)
    rw [Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using h1
  rw [hd]

theorem towerMap_surjective : Function.Surjective (towerMap H K) := by
  intro x
  set y := x.out
  set c : Quotient (rightRel K) := Quotient.mk _ y
  have hyc : y * c.out⁻¹ ∈ K := out_rel_mk y
  set k : K := ⟨y * c.out⁻¹, hyc⟩
  set d : Quotient (rightRel (H.subgroupOf K)) := Quotient.mk _ k
  have hkd : k * d.out⁻¹ ∈ H.subgroupOf K := out_rel_mk k
  rw [Subgroup.mem_subgroupOf] at hkd
  refine ⟨(c, d), ?_⟩
  rw [← Quotient.out_eq x]
  refine Quotient.sound (rightRel_apply.mpr ?_)
  have e : y * (((d.out : K) : G) * c.out)⁻¹ = ((k * d.out⁻¹ : K) : G) := by
    simp [k, mul_assoc]
  rw [e]
  exact hkd

def towerEquiv (hHK : H ≤ K) :
    Quotient (rightRel K) × Quotient (rightRel (H.subgroupOf K)) ≃ Quotient (rightRel H) :=
  Equiv.ofBijective _ ⟨towerMap_injective hHK, towerMap_surjective⟩

theorem towerEquiv_out {E : Type*} {F : G → E} (hF : ∀ h ∈ H, ∀ g, F (h * g) = F g)
    (hHK : H ≤ K) (p : Quotient (rightRel K) × Quotient (rightRel (H.subgroupOf K))) :
    F (towerEquiv hHK p).out = F (((p.2.out : K) : G) * p.1.out) := by
  have h := out_rel_mk (S := H) (((p.2.out : K) : G) * p.1.out)
  have e := hF _ h (Quotient.mk (rightRel H) (((p.2.out : K) : G) * p.1.out)).out
  rw [inv_mul_cancel_right] at e
  exact e.symm

theorem summable_tower {E : Type*} [NormedAddCommGroup E] {F : G → E}
    (hF : ∀ h ∈ H, ∀ g, F (h * g) = F g) (hHK : H ≤ K)
    (hs : Summable fun c : Quotient (rightRel H) => ‖F c.out‖) :
    Summable fun p : Quotient (rightRel K) × Quotient (rightRel (H.subgroupOf K)) =>
      ‖F (((p.2.out : K) : G) * p.1.out)‖ := by
  have h := (towerEquiv hHK).summable_iff.mpr hs
  exact h.congr fun p => by simp only [Function.comp_apply, towerEquiv_out hF hHK p]

theorem hasSum_tower {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F Φ : G → E}
    (hHK : H ≤ K) (hF : ∀ h ∈ H, ∀ g, F (h * g) = F g) {a : E}
    (hΦ : HasSum (fun c : Quotient (rightRel K) => Φ c.out) a)
    (hfib : ∀ g, HasSum (fun c : Quotient (rightRel (H.subgroupOf K)) =>
      F (((c.out : K) : G) * g)) (Φ g))
    (hs : Summable fun c : Quotient (rightRel H) => ‖F c.out‖) :
    HasSum (fun c : Quotient (rightRel H) => F c.out) a := by
  have hs' := (summable_tower hF hHK hs).of_norm
  have h1 := hs'.hasSum.prod_fiberwise fun c => hfib c.out
  have ha := h1.unique hΦ
  have h2 : HasSum ((fun c : Quotient (rightRel H) => F c.out) ∘ towerEquiv hHK) a := by
    rw [← ha]
    exact hs'.hasSum.congr_fun fun p => towerEquiv_out hF hHK p
  exact (towerEquiv hHK).hasSum_iff.mp h2

theorem summable_tower_base {E : Type*} [NormedAddCommGroup E] {F Φ : G → E} (hHK : H ≤ K)
    (hF : ∀ h ∈ H, ∀ g, F (h * g) = F g)
    (hfib : ∀ g, Summable fun c : Quotient (rightRel (H.subgroupOf K)) =>
      ‖F (((c.out : K) : G) * g)‖)
    (hΦ : ∀ g, ‖Φ g‖ ≤ ∑' c : Quotient (rightRel (H.subgroupOf K)), ‖F (((c.out : K) : G) * g)‖)
    (hs : Summable fun c : Quotient (rightRel H) => ‖F c.out‖) :
    Summable fun c : Quotient (rightRel K) => ‖Φ c.out‖ := by
  have h1 := (summable_tower hF hHK hs).hasSum.prod_fiberwise fun c => (hfib c.out).hasSum
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => hΦ c.out) h1.summable

end Tower

end Selberg.Automorphic.RS
